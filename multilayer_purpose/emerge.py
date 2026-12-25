# emerge.py -- 目的のまとまりは自然に現れるか (multilayer_purpose 第2冊)
#
# 隠れた欲求の世界: 内部変数は 9 本(3 群 × 3 本)。食料・水・休息の場所は、
# それぞれ自分の群の 3 本だけを回復させる。主体は「群」を知らされない。
# 主体は Mixture of Experts: ソフトマックスのゲート(9 本の欠乏から)が
# M 個の専門家(場所への方向から移動を決める)を混ぜる。
# 進化戦略(OpenAI-ES)で生存時間を最大化し、学習後に
#   ・専門家が、ある種類の場所へ向かう行動に専門化したか
#   ・ゲートが、その種類に対応する群の欠乏に反応するようになったか
# を測る。両方がそろえば「目的のまとまり(モジュール)」が現れたと言える。
#
# Author: JRF (with Claude). License: MIT.

import numpy as np
import multiprocessing as mp
from scipy.stats import rankdata

NG = 3            # 群(目的)の数: food, water, rest
NS = 3            # 1 群あたりの内部変数の本数
NV = NG * NS      # 内部変数の本数
NA = 5            # 行動: 上下左右と留まる
MOVES = np.array([[0, 1], [0, -1], [1, 0], [-1, 0], [0, 0]])

DEFAULT = dict(
    L=11, sites_per_type=2, gain=0.35, regrow=20, T=400,
    base_decay=(0.011, 0.014, 0.009), sub_mult=(0.8, 1.0, 1.2),
    season=0, season_hi=2.0, season_lo=0.5,
    group_map=None,   # None なら変数 i は群 i // NS。置換を与えると群の割り当てを変える
    flat=False,       # True なら専門家にも欠乏を見せる(ゲートなしの平板な比較用、M=1 で使う)
)


def make_worlds(rng, E, cfg):
    """E 個の世界(場所の配置と、変数ごとの減り方)を作る。"""
    L, spt = cfg['L'], cfg['sites_per_type']
    nsite = NG * spt
    sites = np.zeros((E, nsite, 2), dtype=int)
    for e in range(E):
        cells = rng.choice(L * L, size=nsite, replace=False)
        sites[e, :, 0] = cells // L
        sites[e, :, 1] = cells % L
    stype = np.repeat(np.arange(NG), spt)
    gmap = (np.arange(NV) // NS if cfg['group_map'] is None
            else np.asarray(cfg['group_map']))
    base = np.array(cfg['base_decay'])[gmap] * np.tile(cfg['sub_mult'], NG)
    decay = base[None, :] * rng.uniform(0.85, 1.15, size=(E, NV))
    start = rng.integers(0, L, size=(E, 2))
    phase = rng.integers(0, NG, size=E)
    return dict(sites=sites, stype=stype, decay=decay, start=start,
                phase=phase, gmap=gmap)


def n_in(flat=False):
    return 2 * NG + 1 + (NV if flat else 0)


def n_params(M, flat=False):
    # ゲート: M × (NV + 1)、専門家: M × NA × n_in
    return M * (NV + 1) + M * NA * n_in(flat)


def unpack(theta, M, flat=False):
    """theta: (P, n_params) -> Wg (P,M,NV+1), We (P,M,NA,n_in)"""
    P = theta.shape[0]
    k = M * (NV + 1)
    Wg = theta[:, :k].reshape(P, M, NV + 1)
    We = theta[:, k:].reshape(P, M, NA, n_in(flat))
    return Wg, We


def softmax(x, axis=-1):
    x = x - x.max(axis=axis, keepdims=True)
    e = np.exp(x)
    return e / e.sum(axis=axis, keepdims=True)


def features(pos, sites, stype, avail, L):
    """各種類の、いちばん近い使える場所への方向 (B, NG, 2) と、その距離 (B, NG)。"""
    B = pos.shape[0]
    diff = sites - pos[:, None, :]                      # (B, S, 2)
    dist = np.abs(diff).sum(-1).astype(float)           # (B, S)
    dist = np.where(avail, dist, 1e9)
    dirs = np.zeros((B, NG, 2))
    dmin = np.zeros((B, NG))
    for k in range(NG):
        idx = np.where(stype == k)[0]
        dk = dist[:, idx]
        j = idx[np.argmin(dk, axis=1)]
        dd = diff[np.arange(B), j].astype(float)
        dm = dist[np.arange(B), j]
        ok = dm < 1e8
        dirs[:, k] = np.where(ok[:, None], dd / (np.abs(dd).sum(-1, keepdims=True) + 1.0), 0.0)
        dmin[:, k] = np.where(ok, dm, L * 2)
    return dirs, dmin


def rollout(theta, M, worlds, cfg, rng, record=False):
    """theta (P, n) の各個体を、worlds の E 個の世界で走らせる。
    戻り値: 生存時間 (P, E)。record=True なら P=1 を仮定し、状態の記録も返す。"""
    P = theta.shape[0]
    E = worlds['sites'].shape[0]
    B = P * E
    L, T = cfg['L'], cfg['T']
    Wg, We = unpack(theta, M, cfg['flat'])
    member = np.repeat(np.arange(P), E)
    world = np.tile(np.arange(E), P)
    sites = worlds['sites'][world]                      # (B, S, 2)
    stype = worlds['stype']
    decay = worlds['decay'][world]                      # (B, NV)
    gmap = worlds['gmap']
    phase = worlds['phase'][world]
    pos = worlds['start'][world].copy()
    h = np.full((B, NV), 0.8)
    timer = np.zeros((B, sites.shape[1]), dtype=int)
    alive = np.ones(B, dtype=bool)
    surv = np.zeros(B)
    Wg_b, We_b = Wg[member], We[member]
    rec = [] if record else None
    for t in range(T):
        avail = timer == 0
        dirs, dmin = features(pos, sites, stype, avail, L)
        d = 1.0 - h                                     # 欠乏
        x_g = np.concatenate([d, np.ones((B, 1))], 1)   # (B, NV+1)
        g = softmax(np.einsum('bmi,bi->bm', Wg_b, x_g))  # (B, M) ゲート
        x_e = [dirs.reshape(B, -1), np.ones((B, 1))]
        if cfg['flat']:
            x_e.append(d)
        x_e = np.concatenate(x_e, 1)
        pe = softmax(np.einsum('bmai,bi->bma', We_b, x_e))  # (B, M, NA)
        p = np.einsum('bm,bma->ba', g, pe)
        u = rng.random((B, 1))
        a = (p.cumsum(1) < u).sum(1).clip(0, NA - 1)
        if record:
            rec.append(dict(d=d.copy(), g=g.copy(), pe=pe.copy(),
                            pos=pos.copy(), sites_avail=avail.copy(),
                            dmin=dmin.copy(), alive=alive.copy()))
        pos = np.where(alive[:, None], (pos + MOVES[a]).clip(0, L - 1), pos)
        # 減り方(季節があれば、ある群だけ速く減る)
        if cfg['season']:
            act = (phase + t // cfg['season']) % NG
            mult = np.where(gmap[None, :] == act[:, None], cfg['season_hi'], cfg['season_lo'])
        else:
            mult = 1.0
        h = np.where(alive[:, None], h - decay * mult, h)
        # 場所での回復
        on = (sites == pos[:, None, :]).all(-1) & (timer == 0) & alive[:, None]  # (B,S)
        for k in range(NG):
            hit = on[:, stype == k].any(1)
            h[:, gmap == k] = np.where(hit[:, None],
                                       np.minimum(1.0, h[:, gmap == k] + cfg['gain']),
                                       h[:, gmap == k])
        timer = np.maximum(timer - 1, 0)
        timer = np.where(on, cfg['regrow'], timer)
        dead = (h <= 0).any(1) & alive
        alive &= ~dead
        surv += alive
    out = surv.reshape(P, E)
    return (out, rec) if record else out


def centered_ranks(x):
    """適応度を順位に直し、-0.5(最下位)〜+0.5(最上位)にそろえる。
    同点(満点の 300 など)には平均の順位を与える。同点の +ε と −ε の対からは、
    偽の「どちらかが良い」という信号が出ない。"""
    r = rankdata(x) - 1.0            # 0 = 最下位。同点は平均の順位
    return r / (len(x) - 1) - 0.5


def train(seed, M=4, gens=600, pop=96, E=8, sigma=0.3, lr=0.1, cfg=None,
          log_every=10, snapshots=()):
    """OpenAI-ES(対称サンプリング、順位変換、Adam)。
    snapshots に世代番号を与えると、その時点の theta を返す。"""
    cfg = {**DEFAULT, **(cfg or {})}
    rng = np.random.default_rng(seed)
    n = n_params(M, cfg['flat'])
    theta = rng.normal(0, 0.1, n)
    m_, v_ = np.zeros(n), np.zeros(n)
    hist = []
    snaps = {}
    for gen in range(gens):
        if gen in snapshots:
            snaps[gen] = theta.copy()
        worlds = make_worlds(rng, E, cfg)
        eps = rng.normal(0, 1, (pop // 2, n))
        eps = np.concatenate([eps, -eps])
        f = rollout(theta[None] + sigma * eps, M, worlds, cfg, rng).mean(1)
        w = centered_ranks(f)
        grad = (w[:, None] * eps).sum(0) / (pop * sigma)
        m_ = 0.9 * m_ + 0.1 * grad
        v_ = 0.999 * v_ + 0.001 * grad ** 2
        mh, vh = m_ / (1 - 0.9 ** (gen + 1)), v_ / (1 - 0.999 ** (gen + 1))
        theta = theta + lr * mh / (np.sqrt(vh) + 1e-8)
        if gen % log_every == 0 or gen == gens - 1:
            hist.append((gen, f.mean(), f.max()))
    snaps[gens] = theta.copy()
    return theta, hist, snaps


# ---- 解析 ----

def toward_moves(pos, target_dir):
    """各状態で、種類 k の場所に近づく行動の集合 (B, NG, NA) を 0/1 で返す。"""
    B = pos.shape[0]
    tw = np.zeros((B, NG, NA))
    for k in range(NG):
        dx = target_dir[:, k, 0]
        dy = target_dir[:, k, 1]
        tw[:, k, 0] = dy > 0
        tw[:, k, 1] = dy < 0
        tw[:, k, 2] = dx > 0
        tw[:, k, 3] = dx < 0
    return tw


USE_TH = 0.05
BEH_TH = 0.75


def analyze(theta, M, cfg=None, seed=12345, E=64):
    """学習した主体を新しい世界で走らせて、モジュール性を測る。
    戻り値の dict:
      surv      平均生存時間
      use[m]    専門家 m のゲートの平均
      behav[m,k] 専門家 m が「種類 k の場所へ近づく行動」をとる確率
                 (近づく行動がある状態だけで平均)
      gcorr[m,k] ゲート g_m と群 k の平均欠乏の相関
      modules   [(専門家, 受け持つ種類の組)]
      partition 目的の分け方。例 ((0,), (1, 2)) は「食料」と「水+休息」の二つのモジュール
      n_modules モジュールの数 / covered 受け持たれた目的の数
      galign    各モジュールのゲートと、受け持つ群の欠乏との相関
    """
    cfg = {**DEFAULT, **(cfg or {})}
    rng = np.random.default_rng(seed)
    worlds = make_worlds(rng, E, cfg)
    surv, rec = rollout(theta[None], M, worlds, cfg, rng, record=True)
    gmap = worlds['gmap']
    G, PE, D, TW = [], [], [], []
    sites = worlds['sites']
    for r in rec:
        al = r['alive']
        if not al.any():
            break
        pos = r['pos'][al]
        # 方向を作り直す(記録した位置と使える場所から)
        dirs, _ = features(pos, sites[al], worlds['stype'], r['sites_avail'][al], cfg['L'])
        TW.append(toward_moves(pos, dirs))
        G.append(r['g'][al]); PE.append(r['pe'][al]); D.append(r['d'][al])
    G = np.concatenate(G); PE = np.concatenate(PE); D = np.concatenate(D); TW = np.concatenate(TW)
    Dk = np.stack([D[:, gmap == k].mean(1) for k in range(NG)], 1)
    behav = np.zeros((M, NG))
    for k in range(NG):
        has = TW[:, k].sum(1) > 0
        behav[:, k] = (PE[has] * TW[has, k][:, None, :]).sum(-1).mean(0)
    gcorr = np.zeros((M, NG))
    for m in range(M):
        for k in range(NG):
            if G[:, m].std() < 1e-9:
                gcorr[m, k] = 0.0
            else:
                gcorr[m, k] = np.corrcoef(G[:, m], Dk[:, k])[0, 1]
    use = G.mean(0)
    cm = count_modules(use, behav)
    # ゲートの合い方: モジュール m のゲートと、受け持つ群の平均欠乏との相関
    galign = [float(np.corrcoef(G[:, m], Dk[:, list(tg)].mean(1))[0, 1])
              if G[:, m].std() > 1e-9 else 0.0 for m, tg in cm['modules']]
    return dict(surv=surv.mean(), use=use, behav=behav, gcorr=gcorr,
                galign=galign, **cm)


def count_modules(use, behav, use_th=None, beh_th=None):
    """働きによる「目的のモジュール」の数え方。
    モジュール = よく使われる専門家(ゲートの平均 ≥ use_th)で、
    近づく確率が beh_th 以上の種類の集合(受け持ち)を持つもの。
    一つの目的を複数のモジュールが受け持つときは、よく使われるほうのものとする。
    n_modules は、目的を一つ以上受け持つモジュールの数(0〜3)。"""
    use_th = USE_TH if use_th is None else use_th
    beh_th = BEH_TH if beh_th is None else beh_th
    modules = []
    for m in np.where(use >= use_th)[0]:
        tg = tuple(int(k) for k in np.where(behav[m] >= beh_th)[0])
        if tg:
            modules.append((int(m), tg))
    owner = {}
    for m, tg in sorted(modules, key=lambda x: -use[x[0]]):
        for k in tg:
            owner.setdefault(k, m)
    parts = {}
    for k, m in owner.items():
        parts.setdefault(m, []).append(k)
    partition = tuple(sorted(tuple(v) for v in parts.values()))
    return dict(modules=modules, partition=partition,
                n_modules=len(parts), covered=len(owner))


def group_eta2(theta, M, use, flat=False, use_th=None):
    """構造のモジュール性: ゲートが 9 本の欠乏を「群ごとのまとまり」として扱っているか。
    よく使われる専門家(ゲートの平均 ≥ use_th)のゲートの重み(9 本の欠乏への重み)を、
    その専門家たちの平均を引いてから見る(ゲートが専門家を選び分けるのに効くのは、
    この差だけである)。各専門家の行について、9 個の重みのばらつきのうち、
    群の平均の違いで説明できる割合 η²(相関比)を求め、使用量で重み付けして平均する。
    η² = 1 なら、同じ群の 3 本にまったく同じ重みを置いている(群を一つの単位として扱う)。
    重みがでたらめなら、期待値は (群の数 − 1)/(変数の数 − 1) = 2/8 = 0.25。
    よく使われる専門家が 1 個以下なら、ゲートは何も選び分けていないので nan を返す。"""
    use_th = USE_TH if use_th is None else use_th
    Wg, _ = unpack(theta[None], M, flat)
    W = Wg[0, :, :NV]
    u = use >= use_th
    if u.sum() < 2:
        return float('nan')
    Wu = W[u] - W[u].mean(0, keepdims=True)
    gm = np.arange(NV) // NS
    eta = []
    for w in Wu:
        tot = ((w - w.mean()) ** 2).sum()
        bm = np.array([w[gm == k].mean() for k in range(NG)])
        btw = (NS * (bm - w.mean()) ** 2).sum()
        eta.append(btw / tot if tot > 1e-12 else 0.0)
    return float(np.average(eta, weights=use[u]))


# ---- 比べるための手書きの主体 ----

def handmade_theta(M=3, beta=12.0, push=4.0):
    """「正解」のモジュール: 専門家 k は種類 k の場所へ向かい、
    ゲートは群 k の欠乏の和 × beta(LSE の勾配=ソフトマックスと同じ形)。"""
    Wg = np.zeros((M, NV + 1))
    We = np.zeros((M, NA, 2 * NG + 1))
    for k in range(min(M, NG)):
        Wg[k, k * NS:(k + 1) * NS] = beta / NS
        # 移動 0:+y 1:-y 2:+x 3:-x ; 特徴は dirs[k] = (dx, dy)
        We[k, 0, 2 * k + 1] = push
        We[k, 1, 2 * k + 1] = -push
        We[k, 2, 2 * k] = push
        We[k, 3, 2 * k] = -push
    return np.concatenate([Wg.ravel(), We.ravel()])


# ---- 並列実行 ----

_JOBS = None


def _run_job(i):
    name, seed, M, gens, cfg, snapshots = _JOBS[i]
    theta, hist, snaps = train(seed, M=M, gens=gens, cfg=cfg, snapshots=snapshots)
    an = analyze(theta, M, cfg=cfg, seed=10_000 + seed)
    return dict(name=name, seed=seed, M=M, theta=theta, hist=hist,
                snaps=snaps, an=an)


def run_jobs(jobs, procs=None):
    global _JOBS
    _JOBS = jobs
    ctx = mp.get_context('fork')
    with ctx.Pool(procs) as pool:
        return pool.map(_run_job, range(len(jobs)))

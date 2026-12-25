# homeo_grid.py -- 多層目的の実験: 内部変数を持つエージェントのグリッド世界
# (c) 2026 JRF (文責)、Claude Opus 5.5 (実装)。MIT License.
#
# 内部変数 h = (食料, 水, 安全) を持つエージェントが、グリッド上の資源をめぐって動く。
# 行動の選び方(目的のまとめ方)だけを入れ替えて、生存時間と「怒らせた」回数を比べる。
import numpy as np

NAMES = ('food', 'water', 'safety')
K = 3


class World:
    """L×L のトーラスでないグリッド。食料・水の資源セルと、安全な巣(shelter)がある。

    - 毎ステップ、食料と水は decay[i] ずつ減る。安全は巣の外にいるあいだ decay[2] ずつ減る。
    - 資源セルにいると、そのステップでその変数が gain 回復する(上限 1)。巣にいると安全が回復する。
    - 資源は使うと一定時間枯れる(regrow ステップ)。そのため、近くの資源を使い続けることはできない。
    - 巣の外では、ある確率で脅威が起き、安全が threat だけ下がる。
    - どれか一つの変数が 0 になると死ぬ。閾値 theta を割ったステップを「怒らせた」と数える。
    """

    def __init__(self, L=15, n_food=3, n_water=3, decay=(0.012, 0.018, 0.010),
                 gain=0.25, threat_p=0.02, threat=0.15, regrow=25, theta=0.3,
                 seed=0):
        self.rng = np.random.default_rng(seed)
        self.L = L
        self.decay = np.array(decay, float)
        self.gain = gain
        self.threat_p = threat_p
        self.threat = threat
        self.regrow = regrow
        self.theta = theta
        cells = [(x, y) for x in range(L) for y in range(L)]
        idx = self.rng.permutation(len(cells))
        pts = [cells[i] for i in idx[:n_food + n_water + 1]]
        self.food = pts[:n_food]
        self.water = pts[n_food:n_food + n_water]
        self.shelter = pts[-1]
        self.timer = {p: 0 for p in self.food + self.water}

    def sites(self):
        """変数ごとの資源の場所(枯れていないもの)。"""
        f = [p for p in self.food if self.timer[p] == 0]
        w = [p for p in self.water if self.timer[p] == 0]
        return [f, w, [self.shelter]]

    def tick(self):
        for p in self.timer:
            if self.timer[p] > 0:
                self.timer[p] -= 1


def dist(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def step_toward(a, b):
    if a == b:
        return a
    dx, dy = b[0] - a[0], b[1] - a[1]
    if abs(dx) >= abs(dy):
        return (a[0] + np.sign(dx), a[1])
    return (a[0], a[1] + np.sign(dy))


# ---- 目的のまとめ方(欠乏ベクトル d = 1 - h を一つの「駆動」にまとめる) ----

def drive_sum(d, ctx=None):
    return d.sum()


def drive_max(d, ctx=None):
    return d.max()


def make_pnorm(p):
    def f(d, ctx=None):
        return (np.maximum(d, 0) ** p).sum() ** (1.0 / p)
    f.__name__ = f'p={p}'
    return f


def make_lse(tau):
    """log-sum-exp(温度 tau)。tau→∞ で和(の定数倍＋定数)、tau→0 で最大値。"""
    def f(d, ctx=None):
        m = d.max()
        return m + tau * np.log(np.exp((d - m) / tau).sum())
    f.__name__ = f'LSE τ={tau}'
    return f


def make_attention(tau):
    """ソフトマックス・アテンション: 重み w = softmax(d/τ)(クエリ=欠乏、キー=各目的)を
    いまの状態で固定し、予測した欠乏の重み付き和を駆動とする。
    重みは計画のあいだ固定される(「いま何に注意を向けているか」)。"""
    def f(d, ctx):
        w = ctx['w']
        return (w * d).sum()
    f.__name__ = f'attention τ={tau}'
    f.tau = tau
    return f


RULES_NEEDS_W = 'attention'


def predict(h, pos, target, var, world):
    """target に行ってそこで一度回復したあとの内部変数を予測する。"""
    t = dist(pos, target) + 1          # 移動して、着いたステップで一度回復する
    h2 = h - world.decay * t
    if var == 2:
        # 巣に着けば安全はほぼ満ちるとみなす(着いた一歩ぶんは減らない)
        h2[2] = h[2] - world.decay[2] * (t - 1) + 1.0
    else:
        h2[var] += world.gain
    return np.clip(h2, 0, 1)


def candidates(h, pos, world, depth=2):
    """長さ depth までの目標の列(資源の種類ごとに最寄りの一つ)と、その後の予測状態。"""
    out = []

    def rec(h, pos, seq, first):
        if len(seq) == depth:
            out.append((first, h))
            return
        for var, sites in enumerate(world.sites()):
            if not sites:
                continue
            tgt = min(sites, key=lambda s: dist(pos, s))
            h2 = predict(h, pos, tgt, var, world)
            rec(h2, tgt, seq + [var], first if first is not None else (var, tgt))
    rec(h, pos, [], None)
    return out


def pareto_front(hs):
    """予測状態の集合から、どの層(変数)も悪くしないで改善できないもの(パレート最適)を返す。"""
    idx = []
    for i, a in enumerate(hs):
        dominated = False
        for j, b in enumerate(hs):
            if j != i and np.all(b >= a) and np.any(b > a):
                dominated = True
                break
        if not dominated:
            idx.append(i)
    return idx


def choose(rule, h, pos, world, depth=2):
    cands = candidates(h, pos, world, depth)
    if not cands:
        return None
    d_now = 1 - h
    ctx = None
    if getattr(rule, 'tau', None) is not None:
        z = d_now / rule.tau
        w = np.exp(z - z.max())
        ctx = {'w': w / w.sum()}
    if rule == 'unanimity':
        # 多重効用: まずパレート最適な候補に絞る(どの層も怒らせない)。
        # 残りの比較できない候補のあいだは、いちばん欠乏している層が最もよくなるもので決める。
        hs = [c[1] for c in cands]
        front = pareto_front(hs)
        k = int(np.argmax(d_now))
        best = max(front, key=lambda i: (hs[i].min(), hs[i][k]))
        return cands[best][0]
    scores = [rule(1 - hh, ctx) for _, hh in cands]
    return cands[int(np.argmin(scores))][0]


def run(rule, T=3000, seed=0, depth=2, world_kw=None, record=False):
    world = World(seed=seed, **(world_kw or {}))
    rng = np.random.default_rng(seed + 10_000)
    pos = (world.L // 2, world.L // 2)
    h = np.full(K, 0.8)
    angered = np.zeros(K, int)
    switches = 0
    last_var = None
    trace = []
    for t in range(T):
        plan = choose(rule, h, pos, world, depth)
        if plan is None:
            var, tgt = 2, world.shelter
        else:
            var, tgt = plan
        if last_var is not None and var != last_var:
            switches += 1
        last_var = var
        pos = step_toward(pos, tgt)
        # 時間の経過
        h = h - world.decay * np.array([1, 1, 0 if pos == world.shelter else 1])
        if pos != world.shelter and rng.random() < world.threat_p:
            h[2] -= world.threat
        # 回復
        if pos in world.timer and world.timer[pos] == 0:
            v = 0 if pos in world.food else 1
            h[v] = min(1.0, h[v] + world.gain)
            world.timer[pos] = world.regrow
        if pos == world.shelter:
            h[2] = min(1.0, h[2] + 0.2)
        world.tick()
        angered += (h < world.theta)
        if record:
            trace.append((pos, h.copy(), var))
        if np.any(h <= 0):
            return dict(survival=t + 1, angered=angered, switches=switches, trace=trace,
                        cost=angered.sum() + K * (T - t - 1))
    return dict(survival=T, angered=angered, switches=switches, trace=trace,
                cost=angered.sum())


def sweep(rules, seeds, T=2000, decay_scale=1.0, procs=None):
    """rules(名前→まとめ方)を、同じ seeds の世界で走らせ、生存時間とコストの表を返す。
    コスト = 閾値を割った(怒らせた)層の数の延べ ＋ 死んだあとの残りステップ × K。"""
    import multiprocessing as mp
    import os
    kw = dict(decay=tuple(decay_scale * np.array([0.012, 0.018, 0.010])))
    jobs = [(name, i, s, T, kw) for name in rules for i, s in enumerate(seeds)]
    global _RULES
    _RULES = rules
    # まとめ方は関数の閉包なので、fork で子に引き継ぐ(Python 3.14 の既定は forkserver)
    with mp.get_context('fork').Pool(procs or max(1, (os.cpu_count() or 2) - 1)) as pool:
        out = pool.map(_job, jobs)
    surv = {n: np.zeros(len(seeds)) for n in rules}
    cost = {n: np.zeros(len(seeds)) for n in rules}
    for (name, i, sv, co) in out:
        surv[name][i] = sv
        cost[name][i] = co
    return surv, cost


_RULES = None


def _job(a):
    name, i, s, T, kw = a
    r = run(_RULES[name], seed=s, T=T, world_kw=kw)
    return name, i, r['survival'], r['cost']


def default_rules():
    return {
        'sum (p=1)': drive_sum,
        'p=2': make_pnorm(2),
        'p=4': make_pnorm(4),
        'max (p=∞)': drive_max,
        'LSE τ=0.1': make_lse(0.1),
        'attention τ=0.1': make_attention(0.1),
        'unanimity': 'unanimity',
    }


if __name__ == '__main__':
    import sys
    seeds = range(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
    for name, rule in default_rules().items():
        res = [run(rule, seed=s) for s in seeds]
        surv = np.array([r['survival'] for r in res])
        ang = np.array([r['angered'].sum() for r in res])
        print(f'{name:18s} survival mean {surv.mean():7.1f} median {np.median(surv):6.0f} '
              f'full {np.mean(surv == 3000):.2f}  angered/step {np.mean(ang / surv):.3f}')

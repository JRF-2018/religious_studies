# regimes.py -- 社会の舵取りは、いくつのまとまりに分かれるか (god_theory 第4冊)
#
# 社会には三つの蓄えがある: 秩序(応報・法)、備え(公共事業)、活力(自由)。
# どれも少しずつ減り、ときどき大きく削られ、どれかが尽きると社会は終わる。
# 舵取りは、M 個の「構え」を持つ。構えは、力の配り方 (k, p, f)、k + p + f = 1 である。
# ゲート(ソフトマックス)が、蓄えの足りなさを見て、どの構えをとるかを選ぶ。
# 構え m をとった期には、蓄え i が GAIN * a_mi^γ だけ増える(期待値で計算する)。
# 進化戦略で、社会の続く長さを最大にする。構えの中身も、数も、教えない。
#
# Author: JRF (with Claude). License: MIT.
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS'): os.environ.setdefault(_v, '1')
import multiprocessing as mp
import numpy as np
from scipy.stats import rankdata

NEED = 3
CFG = dict(T=300, base=0.012, shock_p=0.04, shock=0.25)
GAIN = {2.0: 0.12, 1.0: 0.10, 0.5: 0.06}      # 善の形 γ ごとの増え方。どの形でも、楽すぎず難しすぎないように置いた

def softmax(x):
    e = np.exp(x - x.max(-1, keepdims=True)); return e / e.sum(-1, keepdims=True)

def unpack(th, M):
    P = len(th); k = M * (NEED + 1)
    return th[:, :k].reshape(P, M, NEED + 1), softmax(th[:, k:].reshape(P, M, NEED))

def rollout(th, M, w, gam, rng, E, record=False):
    """th (P, n)。w は三つの必要の重さ(減り方と、削られ方に掛かる)。戻り値は、続いた長さの割合 (P,)。"""
    c = CFG; P = len(th); G, A = unpack(th, M); Ag = A ** gam; w = np.asarray(w); Gt = G[:, :, :NEED].transpose(0, 2, 1)
    EA = GAIN[gam] * Ag; h = np.full((P, E, NEED), 0.7); alive = np.ones((P, E), bool); surv = np.zeros((P, E)); use = np.zeros((P, M)); cnt = np.zeros(P)
    for _ in range(c['T']):
        g = softmax((1 - h) @ Gt + G[:, None, :, NEED])
        if record: use += (g * alive[..., None]).sum(1); cnt += alive.sum(1)
        hit = (rng.random((E, NEED)) < c['shock_p']) * rng.uniform(0.5, 1.5, (E, NEED)) * c['shock']    # 同じ世界を、全個体に
        h = np.minimum(1.0, h + g @ EA - w * (c['base'] + hit))
        alive &= h.min(-1) > 0; surv += alive
        if not alive.any(): break
    s = surv.mean(1) / c['T']
    return (s, use / cnt[:, None], A) if record else s

def train(seed, M, w, gam, gens=400, pop=64, E=24, sigma=0.3, lr=0.1):
    rng = np.random.default_rng(seed); n = M * (2 * NEED + 1); th = rng.normal(0, 0.1, n); m = np.zeros(n); v = np.zeros(n)
    for t in range(1, gens + 1):
        e = rng.normal(size=(pop // 2, n)); e = np.concatenate([e, -e])
        f = rollout(th + sigma * e, M, w, gam, rng, E)
        gr = ((rankdata(f) - 1) / (pop - 1) - 0.5) @ e / (pop * sigma)
        m = 0.9 * m + 0.1 * gr; v = 0.999 * v + 0.001 * gr ** 2
        th = th + lr * (m / (1 - 0.9 ** t)) / (np.sqrt(v / (1 - 0.999 ** t)) + 1e-8)
    return th

def count(use, A, th_use=0.05, th_dist=0.5):
    """よく使われる構え(5% 以上)を、中身の近いもの(配り方の差の合計が 0.5 未満)は同じとみなして数える。"""
    keep = []
    for m in np.argsort(-use):
        if use[m] >= th_use and all(np.abs(A[m] - A[j]).sum() >= th_dist for j in keep): keep.append(m)
    return len(keep), keep

def job(a):
    seed, M, w, gam = a
    th = train(seed, M, w, gam); s, use, A = rollout(th[None], M, w, gam, np.random.default_rng(10_000), 2000, record=True)
    n, keep = count(use[0], A[0])
    return dict(seed=seed, M=M, w=tuple(w), gam=gam, surv=float(s[0]), n=n, use=use[0], A=A[0], keep=keep, theta=th)

def run(jobs, procs=None):
    with mp.get_context('fork').Pool(procs or max(1, (os.cpu_count() or 2) - 4)) as p: return p.map(job, jobs, chunksize=1)

#!/usr/bin/env python3
"""Sanity check of the chain bound CH on REAL semigroups:
compute the band array lambda of a numerical semigroup, evaluate F_q(n;lambda)
and compare with CH(q,n,Jmax(p)).
"""
import sys, random
sys.path.insert(0, '../scripts')
from fractions import Fraction as F
from math import comb
from seminv import semigroup_data
from chain_cap import CH_closed, Slack, Bfun, Phi

def band_array(D):
    """Return (q, n, beta dict, lam dict) for a semigroup datum D."""
    q, n, m, rho = D['q'], D['n'], D['m'], D['rho']
    P = D['P']; c = D['c']
    B = [g for g in P if g < c and g != m]
    assert len(B) == n - 1, (B, n)
    ap = D['ap']
    X = sorted(ap)
    Xq = [x for x in X if q * m - rho <= x < (q + 1) * m - rho]
    Pelems = set(P)
    # minimal number of elements of B summing to x  (unbounded knapsack over B)
    # levels
    def level(x):
        for j in range(0, q + 2):
            if j * m - rho <= x < (j + 1) * m - rho:
                return j
        return None
    # BFS over sums of B up to max needed
    maxx = max(X)
    INF = 10 ** 9
    dist = {0: 0}
    frontier = [0]
    while frontier:
        newf = []
        for s in frontier:
            for b in B:
                t = s + b
                if t <= maxx and dist.get(t, INF) > dist[s] + 1:
                    dist[t] = dist[s] + 1
                    newf.append(t)
        frontier = newf
    beta = {}
    for x in X:
        if x == 0: continue
        j = level(x)
        if j is None or j > q: continue
        if j == q and x in Pelems: continue      # X_q \ P only
        if x in set(B): continue                 # primitives not counted (r>=2)
        r = dist.get(x, INF)
        if r >= 2 and r <= q:
            beta[(j, r)] = beta.get((j, r), 0) + 1
    lam = {}
    for r in range(2, q + 1):
        Br = comb(n + r - 2, r)
        for w in range(1, q + 2 - r):
            h = sum(beta.get((j, r), 0) for j in range(r, min(q, r + w - 1) + 1))
            lam[(r, w)] = F(h, Br)
    return q, n, beta, lam

def Fval(q, n, lam):
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    tot = F(const)
    for r in range(2, q + 1):
        W = q + 1 - r
        Br = comb(n + r - 2, r)
        tot += q * Br * lam.get((r, W), 0)
        if W - 1 >= 1:
            tot -= (q + n - 1) * Br * lam.get((r, W - 1), 0)
    return tot

def check_feasible(q, n, lam, J):
    """check lam in C(q,n,J) exactly."""
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            v = lam.get((r, w), 0)
            assert 0 <= v <= 1
            if w + 1 <= q + 1 - r:
                assert v <= lam.get((r, w + 1), 0), ('w-mono', r, w)
            if r >= 3:
                assert v <= lam.get((r - 1, w), 0), ('r-mono', r, w)
            Pw = n - 1 if w < J else n
            cap = F(comb(Pw + r - 2, r), comb(n + r - 2, r))
            assert v <= cap, ('cap', r, w, v, cap)

if __name__ == "__main__":
    random.seed(17)
    ok = 0; bad = 0; ntested = 0; worst = None
    for trial in range(300):
        m = random.randint(4, 12)
        k = random.randint(1, 4)
        gens = [m] + sorted(random.sample(range(m + 1, 4 * m + 2), k))
        try:
            D = semigroup_data(gens)
        except Exception:
            continue
        if D['q'] < 5 or D['n'] < 3: continue
        q, n, beta, lam = band_array(D)
        prof = D['prof']
        if prof[-1] != 0:      # need p_{q-1}=0 for the cap setting
            continue
        Jp = max(j for j in range(1, q) if prof[j - 1] > 0)
        if Jp < 2: continue
        check_feasible(q, n, lam, Jp)
        fv = Fval(q, n, lam)
        ch = CH_closed(q, n, Jp)
        ntested += 1
        if fv <= ch:
            ok += 1
        else:
            bad += 1
            if bad < 5: print('BOUND VIOLATED', gens, q, n, Jp, fv, ch)
        gap = ch - fv
        if worst is None or gap < worst: worst = gap
    print('real-semigroup tests:', ntested, 'F<=CH ok:', ok, 'bad:', bad, 'min(CH-F)=', worst)

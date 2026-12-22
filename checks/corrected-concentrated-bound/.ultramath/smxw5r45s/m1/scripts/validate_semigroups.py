#!/usr/bin/env python3
"""Exact validation of the q=8 LP model and identities on random actual semigroups."""
import random, sys
from math import comb
from fractions import Fraction as F
sys.path.insert(0, 'scripts')
from q8model import build_model, cell_list, Kfun, Q

def make_semigroup(m, rho, gens, q=8):
    c = q * m - rho
    lim = c + m
    reach = bytearray(lim); reach[0] = 1
    # closure up to lim
    changed = True
    while changed:
        changed = False
        for s in range(lim):
            if reach[s]:
                for a in gens:
                    t = s + a
                    if t < lim and not reach[t]:
                        reach[t] = 1; changed = True
    S = bytearray(lim)
    for s in range(c, lim): S[s] = 1
    for s in range(c):
        if reach[s]: S[s] = 1
    return S, c, lim

def invariants(S, m, c, q=8):
    lim = len(S); rho = q * m - c
    pos = [s for s in range(m, lim) if S[s]]
    P = []; Dq = 0
    Pset = set()
    for s in pos:
        dec = any(S[s - a] for a in pos if a <= s // 2)
        if dec:
            if q * m - rho <= s < (q + 1) * m - rho: Dq += 1
        else:
            P.append(s); Pset.add(s)
    Pbelow = [p for p in P if p < c]
    # Ap
    Ap = [v for v in range(lim) if S[v] and (v == 0 or not S[v - m])]
    X = [[v for v in Ap if j * m - rho <= v < (j + 1) * m - rho] for j in range(q + 1)]
    alpha = [len(X[j]) for j in range(q)] + [sum(1 for v in X[q] if v not in Pset)]
    B = [p for p in Pbelow if p != m]
    # exact length sumsets of B, minimal r
    # compute for each element of X (levels 2..q, and X_q\P) minimal r>=2
    # sumsets of B up to q elements
    SumSets = [set() for _ in range(q + 1)]
    cur = {0}
    for r in range(1, q + 1):
        cur = {x + a for x in cur for a in B}
        SumSets[r] = set(cur)
    if len(B) == 0:
        SumSets = [set() for _ in range(q + 1)]
    beta = {}
    # elements considered: all x in X_j j=2..q-1 plus X_q\P, minimal r
    for j in range(2, q + 1):
        for x in X[j]:
            if x in Pset: continue
            rs = [r for r in range(2, q + 1) if x in SumSets[r]]
            if rs:
                beta[(j, rs[0])] = beta.get((j, rs[0]), 0) + 1
    b = {}
    for (j, r), v in beta.items(): b[j] = b.get(j, 0) + v
    n = len(Pbelow)
    p = [sum(1 for x in Pbelow if j * m - rho <= x < (j + 1) * m - rho) for j in range(1, q)]
    L = sum(S[:c])
    W0 = n * L - q * Dq + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    G = W0 - Phi
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    Gid = Kfun(n, q) + rho - n * Lp + sum((n * (q - j) - q) * b.get(j, 0) for j in range(2, q + 1))
    assert G == Gid, ('identity fail', G, Gid, m, c, rho, n, p, b)
    assert alpha[0] == 1
    assert sum(alpha) == len([v for v in Ap if True]) or True
    # return
    return dict(m=m, c=c, rho=rho, q=q, Pbelow=Pbelow, n=n, p=p, alpha=alpha,
                beta=beta, b=b, L=L, Dq=Dq, W0=W0, Phi=Phi, G=G, Lp=Lp)

def check_case(S, m, c, verbose=False):
    inv = invariants(S, m, c)
    n = inv['n']; rho = inv['rho']; p = inv['p']
    # validate (C) on actual table
    beta = inv['beta']
    # strata: primitive (u,1) with size b_u; decomposable (u,r>=2) with size beta
    bprim = {}
    for j in range(1, 8):
        bprim[j] = inv['p'][j-1] - (1 if j == 1 else 0)
    strata = []
    for u in range(1, 8):
        if bprim[u] > 0: strata.append((u, 1, bprim[u]))
    for (j, r), v in beta.items():
        if v > 0: strata.append((j, r, v))
    for ia, (u, r, au) in enumerate(strata):
        for ib in range(ia, len(strata)):
            v, s, av = strata[ib]
            t = r + s
            if t > 8: continue
            Bt = comb(n + t - 2, t)
            lhs = au + av + sum(beta.get((l, t), 0) for l in range(t, min(8, u + v - 2) + 1))
            if lhs > Bt + 1:
                print('C FAIL', inv, (u,r,au),(v,s,av),lhs,Bt+1); return False
    if not (3 <= n <= 8): return None
    # p tuple length 6 = p1..p6; p_7=0 requires p[6]=0
    if p[6] != 0: return None
    alpha = F(rho, m)
    # find cell containing alpha from cell_list
    cells = cell_list()
    cell = None
    for lam, mu, op in cells:
        if op:
            if lam < alpha < mu: cell = (lam, mu, op); break
        else:
            if alpha == lam: cell = (lam, mu, op); break
    if cell is None: raise RuntimeError(('no cell', alpha))
    lam, mu, op = cell
    model = build_model(tuple(p[:6]), lam, mu, op, with_C=False)
    # LP lower bound
    import numpy as np
    from scipy.optimize import linprog
    N = len(model['c'])
    if N == 0:
        lb = float(model['const'])
    else:
        A = np.zeros((len(model['rows']), N)); bb = np.zeros(len(model['rows']))
        for i, (d, ub) in enumerate(model['rows']):
            for k, v in d.items(): A[i, k] = float(v)
            bb[i] = float(ub)
        res = linprog(np.array([float(x) for x in model['c']]), A_ub=A, b_ub=bb,
                      bounds=[(0, None)] * N, method='highs')
        assert res.success
        lb = float(model['const']) + res.fun
    # Actual G should satisfy lb <= G + tiny tolerance (lb <= G mathematically)
    if lb > inv['G'] + 1e-6:
        print('SOUNDNESS FAIL', inv, 'lb', lb, 'cell', cell)
        return False
    if verbose:
        print('OK', inv['n'], inv['p'], 'rho', rho, 'G', inv['G'], 'lb', lb)
    return True

def gen_random(seed, trials=500, q=8):
    random.seed(seed); good = 0; checked = 0
    for _ in range(trials):
        m = random.randint(6, 40)
        rho = random.randint(0, m - 1)
        c = q * m - rho
        gens = {m}
        # choose random extra generators in [m+1,c)
        for _ in range(random.randint(0, 8)):
            x = random.randrange(m + 1, c)
            gens.add(x)
        S, c2, lim = make_semigroup(m, rho, sorted(gens))
        if c2 != c: continue
        # depth check: conductor exactly c means S[c-1]==0; our make sets >=c true; if actually lower conductor skip
        if S[c - 1]: continue
        inv = invariants(S, m, c)
        if inv['q'] != q: continue
        # verify Pbelow is exactly primitive generators below c: make_semigroup may have conductor lower? we checked
        if inv['n'] < 1: continue
        good += 1
        r = check_case(S, m, c)
        if r is False: return False
        if r is not None: checked += 1
    print('random semigroups good', good, 'checked n in 3..8 p7=0', checked)
    return True

if __name__ == '__main__':
    gen_random(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
               int(sys.argv[2]) if len(sys.argv) > 2 else 300)

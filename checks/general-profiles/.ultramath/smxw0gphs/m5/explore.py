#!/usr/bin/env python3
"""Exact exploration of numerical semigroups via Kunz coordinates.

All arithmetic is exact integer arithmetic.
"""
from itertools import product, combinations
from math import comb

def kunz_ok(m, k):
    # k is list length m, k[0]=0; k[i] = (w_i - i)//m
    for i in range(1, m):
        ki = k[i]
        for j in range(1, m):
            r = (i + j) % m
            extra = 1 if i + j >= m else 0
            if ki + k[j] < k[r] + extra:
                return False
    return True

def apery_from_kunz(m, k):
    return [i + m * k[i] for i in range(m)]

def semigroup_from_apery(m, X, limit=None):
    c = max(X) - m + 1
    if limit is None:
        limit = c + 3 * m
    # membership: x in S iff x >= w_{x mod m}
    S = set()
    for x in range(limit):
        if x >= X[x % m]:
            S.add(x)
    return S, c

def invariants_from_kunz(m, k):
    X = apery_from_kunz(m, k)
    c = max(X) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    S, _ = semigroup_from_apery(m, X, c + 2 * m)
    # minimal generators below c+m
    P = []
    D = []
    for x in sorted(S):
        if x == 0 or x >= c + m:
            continue
        # decomposable in S^*?
        dec = False
        for a in sorted(S):
            if a <= 0 or a >= x:
                continue
            if x - a in S:
                dec = True
                break
        if dec:
            D.append(x)
        else:
            P.append(x)
    def level(x):
        # j such that jm-rho <= x < (j+1)m-rho
        # since c=qm-rho
        return (x + rho) // m
    p = [sum(1 for x in P if level(x) == j) for j in range(1, q)]
    n = sum(p)
    L = [x for x in sorted(S) if x < c]
    X_by_level = [0] * (q + 1)
    for x in X:
        j = level(x)
        if 0 <= j <= q:
            X_by_level[j] += 1
    # alpha: alpha_0 = X_by_level[0], alpha_j=|X_j| for j<=q-1, alpha_q=|X_q \ P|
    alpha = [0] * (q + 1)
    alpha[0] = X_by_level[0]
    for j in range(1, q):
        alpha[j] = X_by_level[j]
    alpha[q] = X_by_level[q] - sum(1 for x in P if level(x) == q)
    dq = len([x for x in D if level(x) == q])
    W0 = n * len(L) - q * dq + rho
    e = len(P)
    W = e * len(L) - c
    return dict(m=m, k=list(k), X=X, c=c, q=q, rho=rho, S=sorted(S),
                P=P, D=D, profile=tuple(p), n=n, L=L, alpha=alpha,
                dq=dq, W0=W0, W=W, e=e, pq=sum(1 for x in P if level(x) == q))

def phi(q, n):
    if n < 3:
        # comb(n,3)=0 for n<3 as polynomial? math.comb requires n>=k
        pass
    total = 0
    if n >= 3:
        total += comb(n, 3)
    for r in range(4, q):
        if n + r - 2 >= r:
            total += comb(n + r - 2, r)
        # for n=0? comb(r-2,r)=0 convention if n>=0 and r-2<r -> 0
        elif n == 0:
            pass
    return -total

def gen_kunz(m, maxk, rng=None):
    """Generate all Kunz vectors with entries <= maxk (satisfying Kunz)."""
    # recursive with pruning using already fixed entries
    k = [0] * m
    out = []
    def rec(i):
        if i == m:
            out.append(tuple(k))
            return
        for v in range(maxk + 1):
            k[i] = v
            ok = True
            # check constraints involving i and earlier j
            for j in range(1, i):
                s = i + j
                r = s % m
                extra = 1 if s >= m else 0
                if k[i] + k[j] < k[r] + extra:  # r could be > i if no wrap? if s<m then r=i+j>i unknown; skip unknown
                    if r <= i:
                        ok = False; break
                if r <= i and k[i] + k[j] < k[r] + extra:
                    ok = False; break
            if not ok:
                continue
            # check constraints with j>i where r<=i known too? k_j unknown so cannot; but r=i+j mod m could be <=i if wrap, k_j unknown appears LHS, no constraint yet except if k_j minimal 0? not safe.
            rec(i + 1)
    # Simpler enumerate product with pruning via full check at leaf, feasible small.
    # Use recursion with constraints between assigned indices only.
    def rec2(i):
        if i == m:
            if kunz_ok(m, k):
                out.append(tuple(k))
            return
        for v in range(maxk + 1):
            k[i] = v
            ok = True
            for a in range(1, i + 1):
                for b in range(1, i + 1):
                    s = a + b
                    r = s % m
                    if r <= i:
                        extra = 1 if s >= m else 0
                        if k[a] + k[b] < k[r] + extra:
                            ok = False; break
                if not ok: break
            if ok:
                rec2(i + 1)
    rec2(1)
    return out

if __name__ == '__main__':
    import sys
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    qtarget = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    maxk = qtarget  # k_i <= q roughly
    ks = gen_kunz(m, maxk)
    print('m', m, 'maxk', maxk, 'kunz vectors', len(ks))
    cnt = 0
    byq = {}
    worst = None
    for k in ks:
        inv = invariants_from_kunz(m, k)
        if inv['q'] != qtarget:
            continue
        cnt += 1
        key = inv['profile']
        gap = inv['W0'] - phi(inv['q'], inv['n'])
        if worst is None or gap < worst[0]:
            worst = (gap, inv)
        byq[key] = min(byq.get(key, 10**9), gap)
    print('count q=', qtarget, cnt, 'profiles', len(byq))
    for prof in sorted(byq)[:40]:
        print(prof, byq[prof])
    if worst:
        print('WORST gap', worst[0])
        inv = worst[1]
        for key in ['m','c','q','rho','profile','n','L','alpha','dq','P','X','W0','W']:
            print(key, inv[key])

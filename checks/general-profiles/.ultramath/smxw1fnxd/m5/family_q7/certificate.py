#!/usr/bin/env python3
"""Exact verification of the q=7 general-profile family with p_6=0:
   D=7^(n-3), E={0,1,7,...,7^(n-3)}, e0=6D+1, m=7e0, rho=6e0,
   c=7m-rho=43e0, a=m+e0, B=a+E, S=<{m} u B> u [c,inf).
   It has q=7, profile (1,n-1,0,0,0,0), W0-rho-Phi_7(n) = -n(n-1),
   W0-Phi_7(n) = rho - n(n-1) > 0.
All arithmetic is exact integer arithmetic; no floats.
"""
from math import comb

def Phi(q,n):
    return -comb(n,3) - sum(comb(n+r-2,r) for r in range(4,q))

def verify(n, verbose=True):
    D = 7**(n-3)
    E = [0] + [7**i for i in range(n-2)]
    assert len(E)==n-1 and max(E)==D
    e0 = 6*D+1
    m = 7*e0
    rho = m - e0
    assert rho == 6*e0
    c = 7*m - rho
    assert c == 43*e0
    a = m + e0
    B = [a+e for e in E]
    # membership in S below c+m by exact reachability using generators m and B
    lim = c + m
    reach = bytearray(lim)
    reach[0] = 1
    gens = [m] + B
    for x in range(lim):
        if reach[x]:
            for g in gens:
                if x+g < lim:
                    reach[x+g] = 1
    def inS(x):
        if x < 0: return False
        if x >= c: return True
        return bool(reach[x])
    # conductor check
    assert not inS(c-1) and all(inS(x) for x in range(c, lim)), "conductor"
    # Apéry set = minimal element of S in each residue mod m (max <= c+m-1)
    X = []
    for r in range(m):
        w = None
        for x in range(r, c+m, m):
            if inS(x):
                w = x; break
        assert w is not None
        X.append(w)
    assert len(set(X))==m and min(X)==0 and max(X)<c+m
    # minimal generators P from Apéry: P={m} u {w in X\{0}: w not in Xp+Xp}
    Xp = [w for w in X if w!=0]
    sums = set()
    for x in Xp:
        for y in Xp:
            sums.add(x+y)
    P = sorted([m] + [w for w in Xp if w not in sums])
    Pset = set(P)
    L = [x for x in range(c) if inS(x)]
    nL = len(L)
    q = 7
    # profile and levels
    level = lambda s: (s + rho)//m
    p = [0]*(q+1)
    for g in P:
        if g < c:
            p[level(g)] += 1
    pq = sum(1 for g in P if g >= c)
    nc = sum(1 for g in P if g < c)
    # alpha
    alpha = [0]*(q+1)
    alpha[0] = 1
    for i,w in enumerate(X):
        if i==0: continue
        j = level(w)
        if j <= q-1:
            alpha[j] += 1
        else:
            if w not in Pset:
                alpha[q] += 1
    dq = sum(alpha)
    W0 = nc*nL - q*dq + rho
    W = len(P)*nL - c
    # checks
    assert nc == n, (nc,n)
    assert p[1:q] == [1, n-1, 0, 0, 0, 0], p
    assert pq == m - (1 + sum(comb(n+r-2,r) for r in range(1,7))), (pq, m)
    assert dq == m - pq and dq == sum(alpha)
    assert nL == sum((q-j)*alpha[j] for j in range(q))
    assert W == W0 + pq*(nL - q)
    defect = W0 - rho - Phi(7,n)
    margin = W0 - Phi(7,n)
    assert defect == -n*(n-1), (defect, -n*(n-1))
    assert margin == rho - n*(n-1)
    if verbose:
        print(f"n={n} D={D} e0={e0} m={m} c={c} q={q} rho={rho} p={p[1:7]} n={nc} |L|={nL} d_q={dq} p_q={pq}")
        print(f"   W0={W0} W={W} Phi_7(n)={Phi(7,n)} W0-rho-Phi_7(n)={defect} W0-Phi_7(n)={margin}")
    return dict(n=nc,m=m,c=c,rho=rho,p=p[1:7],nL=nL,dq=dq,W0=W0,W=W,defect=defect,margin=margin)

if __name__=="__main__":
    for n in [3,4,5]:
        verify(n)
    print("ALL EXACT ASSERTIONS PASSED for n=3,4,5 (direct membership)")

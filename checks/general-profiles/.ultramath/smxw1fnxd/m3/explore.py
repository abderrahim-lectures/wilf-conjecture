#!/usr/bin/env python3
"""Exact numerical semigroup invariants for depth/profile experiments.
All arithmetic integer / Fraction. No floats in checks.
"""
from math import comb, gcd
from fractions import Fraction
import heapq

def apery(gens, m):
    INF = 10**18
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r+g) % m
            nd = d+g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq,(nd,nr))
    return dist

def minimal_generators_from_apery(X, m):
    Xs = sorted(set(x for x in X if x>0))
    maxX = max(Xs)
    sums = set()
    for y in Xs:
        for z in Xs:
            if y+z > maxX: break
            sums.add(y+z)
    P = [x for x in Xs if x not in sums]
    return sorted(P)

def analyze(gens):
    gens = sorted(set(gens))
    m = min(gens)
    assert m>0 and gcd(*gens)==1, (gens, gcd(*gens))
    X = apery(gens, m)
    Fro = max(X) - m
    c = Fro + 1
    q = (c + m - 1)//m
    rho = q*m - c
    P = [m] + minimal_generators_from_apery(X, m)
    # S∩[0,c): s=0 or s>=X[s%m]
    Sset = {0} | {s for s in range(1,c) if s >= X[s%m]}
    Lsize = len(Sset)
    P_L = [p for p in P if p < c]
    n = len(P_L)
    def level(x):
        return (x + rho)//m
    Xlevels = {}
    for x in X:
        j = level(x)
        Xlevels.setdefault(j,[]).append(x)
    alpha = [0]*(q+1)
    alpha[0] = len(Xlevels.get(0,[]))
    for j in range(1,q):
        alpha[j] = len(Xlevels.get(j,[]))
    Pset = set(P)
    alpha[q] = sum(1 for x in Xlevels.get(q,[]) if x not in Pset)
    Plevels = {}
    for p in P_L:
        j = level(p)
        Plevels.setdefault(j,[]).append(p)
    pvec = [0]*(q)  # p_1..p_{q-1}
    for j in range(1,q):
        pvec[j-1] = len(Plevels.get(j,[]))
    B = [x for x in P_L if x != m]
    rsets = {0:{0}}
    for r in range(1,q+1):
        prev = rsets[r-1]
        rsets[r] = {a+b for a in prev for b in B}
    beta = [[0]*(q+1) for _ in range(q+1)]  # beta[j][r]
    cand = []
    for j in range(1,q):
        for x in Xlevels.get(j,[]):
            cand.append((j,x))
    for x in Xlevels.get(q,[]):
        if x not in Pset:
            cand.append((q,x))
    for (j,x) in cand:
        minr = None
        for r in range(2,q+1):
            if x in rsets[r]:
                minr = r
                break
        if minr is not None:
            beta[j][minr] += 1
    b = [0]*(q+1)
    for j in range(2,q+1):
        b[j] = sum(beta[j][2:])
    # direct d_q via S membership up to end of I_q
    maxI = (q+1)*m - rho - 1
    Sbool = [False]*(maxI+1)
    Sbool[0] = True
    for s in range(1,maxI+1):
        for g in P:
            if s>=g and Sbool[s-g]:
                Sbool[s]=True; break
    I_q_start = q*m - rho
    d_q_direct = 0
    for x in range(I_q_start, (q+1)*m - rho):
        if x<=maxI and Sbool[x]:
            for g in P:
                if g < x and x-g <= maxI and Sbool[x-g]:
                    d_q_direct += 1; break
    Fq = comb(n,3) + sum(comb(n+r-2,r) for r in range(4,q))
    Phi = -Fq
    d_q_formula = n + sum(b[2:q+1])
    W0 = n*Lsize - q*d_q_direct + rho
    Lp = sum((j-1)*pvec[j-1] for j in range(1,q))
    # consistency assertions
    assert d_q_direct == d_q_formula, (d_q_direct,d_q_formula,beta,b,n)
    assert d_q_direct <= m
    return dict(m=m,c=c,q=q,rho=rho,P=P,P_L=P_L,n=n,Lsize=Lsize,
                pvec=pvec,alpha=alpha,beta=beta,b=b,d_q=d_q_direct,d_q_formula=d_q_formula,
                W0=W0,Phi=Phi,F=W0-Phi,W0_minus_rho_minus_Phi=W0-rho-Phi,
                Lp=Lp,Delta=None,X=X,Sbool=Sbool)

def delta_components(res):
    q=res['q']; n=res['n']; b=res['b']; rho=res['rho']; Lp=res['Lp']
    K = n*(n-1)*(q-1) - res['Phi']
    S = sum((n*(q-j)-q)*b[j] for j in range(2,q+1))
    return K,S,rho,n*Lp

def truncate_depth(gens):
    res = analyze(gens)
    m,c,q,rho,P = res['m'],res['c'],res['q'],res['rho'],res['P']
    cT = c - m
    gensT = [p for p in P if p < cT]
    gensT += list(range(cT, cT+m))
    gensT = sorted(set(gensT))
    return analyze(gensT)

if __name__=='__main__':
    tests = [
        [3,8],
        [19,26,27],
        [4677,5681,5682,5737,5747],
    ]
    for g in tests:
        r=analyze(g)
        print(g, 'm,c,q,rho,n,L',r['m'],r['c'],r['q'],r['rho'],r['n'],r['Lsize'],
              'profile',r['pvec'],'d',r['d_q'],r['d_q_formula'],'W0',r['W0'],'Phi',r['Phi'],'slack',r['F'])

def analyze_c(P_below, c):
    P_below = sorted(set(P_below))
    m = min(P_below)
    gens = sorted(set(P_below) | set(range(c, c+m)))
    return analyze(gens)

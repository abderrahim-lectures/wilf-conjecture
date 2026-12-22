#!/usr/bin/env python3
"""Exact invariants of a numerical semigroup given generators, or Apéry vector.

All arithmetic integer/exact.  Provides Phi_q(n), alpha_j, beta_{j,r}, p_j,
W0, G_q = W0 - Phi_q(n), C, truncation defect R_q.
"""
from math import comb
import heapq

def Phi(q, n):
    return n*n - comb(n+q-2, q-1)

def apery_from_gens(gens, m, c=None):
    dist = [None]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if dist[r] != d: continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    if c is not None:
        for i in range(m):
            # least s >= c with s ≡ i mod m
            k = -(-(c - i)//m)
            cand = i + k*m
            if dist[i] is None or cand < dist[i]:
                dist[i] = cand
    return dist

def invariants_from_apery(w):
    m = len(w)
    assert w[0] == 0
    c = max(w) - m + 1
    q = -(-c // m)
    rho = q*m - c
    lim = c + m
    def ins(s):
        return s >= 0 and s >= w[s % m]
    P = []
    for s in range(1, lim):
        if not ins(s): continue
        dec = False
        for a in range(m, s//2 + 1):
            if ins(a) and ins(s-a):
                dec = True; break
        if not dec:
            P.append(s)
    Pset = set(P)
    Lcnt = sum(1 for s in range(c) if ins(s))
    n = sum(1 for p in P if p < c)
    lvl = lambda s: (s + rho)//m
    pj = [0]*(q+2)
    for p in P:
        if p < c:
            pj[lvl(p)] += 1
    al = [0]*(q+1)
    for x in w:
        j = lvl(x)
        if j <= q-1: al[j] += 1
    alpha_q = sum(1 for x in w if lvl(x)==q and x not in Pset)
    al[q] = alpha_q
    B = [p for p in P if p < c and p != m]
    target = set(x for x in w if x not in Pset and x != 0)
    minlen = {}
    cur = {0}; seen = {0}; r = 0
    while cur and r < q:
        r += 1
        nxt = set()
        for s in cur:
            for b in B:
                t = s + b
                if t < lim and t not in seen:
                    nxt.add(t)
        for t in nxt:
            if t in target and t not in minlen:
                minlen[t] = r
        seen |= nxt
        cur = nxt
    beta = {}
    for x in target:
        j = lvl(x)
        # minimal length could be larger than q? level >= length? for element in I_j, length <= j? Actually each B element level>=1 so length <= j <= q
        if x in minlen:
            beta[(j, minlen[x])] = beta.get((j, minlen[x]), 0) + 1
        else:
            raise RuntimeError(f"no B rep for {x}")
    b = [0]*(q+2)
    for (j, r), v in beta.items():
        b[j] += v
    D = sum(b[2:q+1])
    J = sum(j*b[j] for j in range(2, q+1))
    Lp = sum((j-1)*pj[j] for j in range(1, q))
    # Eliahou d_q := sum_{i=0}^{q-1} alpha_i + alpha_q
    dq = sum(al[:q]) + alpha_q
    W0 = n*Lcnt - q*dq + rho
    G = W0 - Phi(q, n)
    K = n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n
    Gid = K + rho - n*Lp + (n-1)*q*D - n*J
    assert G == Gid, (G, Gid, "identity fail")
    C = sum(al[:q])
    assert C == n + D - alpha_q, (C, n + D - alpha_q)
    pq_top = sum(1 for p in P if p >= c)
    assert m == C + alpha_q + pq_top, (m, C, alpha_q, pq_top)
    Rq = (n-1)*C + comb(n+q-3, q-1) - q*alpha_q
    return dict(m=m, c=c, q=q, rho=rho, n=n, P=P, pj=pj, al=al, alpha_q=alpha_q,
                beta=beta, b=b, D=D, J=J, Lp=Lp, L=Lcnt, dq=dq, W0=W0, G=G,
                C=C, Rq=Rq, w=list(w), pq_top=pq_top)

def kunz_to_apery(x):
    m = len(x)
    return [0] + [i + m*x[i] for i in range(1, m)]

def gen_kunz(m, qmax):
    x = [0]*m
    out = []
    def rec(i):
        if i == m:
            out.append(tuple(x)); return
        for v in range(1, qmax+1):
            ok = True
            for a in range(1, i//2 + 1):
                b = i - a
                if x[a] + x[b] < v: ok=False; break
            if ok:
                for a in range(1, i+1):
                    if a + i > m:
                        if x[a] + v + 1 < x[a+i-m]: ok=False; break
            if not ok: continue
            x[i] = v
            rec(i+1)
        x[i] = 0
    rec(1)
    return out

def truncate_apery(w):
    m = len(w)
    c = max(w) - m + 1
    cT = c - m
    def insS(s):
        return s >= 0 and s >= w[s % m]
    wT = [0]*m
    for i in range(m):
        s = i
        found = None
        while s < cT:
            if insS(s):
                found = s; break
            s += m
        if found is None:
            if i >= cT:
                found = i
            else:
                k = -(-(cT - i)//m)
                found = i + k*m
        wT[i] = found
    return wT

if __name__ == '__main__':
    gens = [4677,5681,5682,5737,5747]
    w = apery_from_gens(gens, 4677, 52794)
    z = invariants_from_apery(w)
    print("counterexample:", {k:v for k,v in z.items() if k not in ('P','beta','w','pj','b','al')})
    print("al", z['al'])
    print("beta", sorted(z['beta'].items()))
    print("W0-rho", z['W0']-z['rho'], "Phi12(5)", Phi(12,5))
    wT = truncate_apery(z['w'])
    zT = invariants_from_apery(wT)
    print("T:", {k:v for k,v in zT.items() if k not in ('P','beta','w','pj','b','al')})
    print("T G", zT['G'], "R12", z['Rq'], "G12", z['G'], "check", zT['G']+z['Rq']-z['G'])

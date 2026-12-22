#!/usr/bin/env python3
"""Exact Kunz enumeration: find general-profile strong-only failures
W0 >= Phi_q(n) > W0 - rho, and record minimal rho. Exact integers only."""
import sys
from math import comb

def gen_kunz(m, qmax):
    x = [0]*m
    def rec(i):
        if i == m:
            yield tuple(x); return
        for v in range(1, qmax+1):
            x[i] = v
            ok = True
            for a in range(1, i//2+1):
                if x[a] + x[i-a] < v:
                    ok = False; break
            if ok:
                for a in range(1, i+1):
                    if a + i >= m and x[a] + x[i] + 1 < x[a+i-m]:
                        ok = False; break
            if ok:
                yield from rec(i+1)
        x[i] = 0
    yield from rec(1)

def invariants(x, m):
    w = [0] + [i + m*x[i] for i in range(1, m)]
    c = max(w) - m + 1
    q = -(-c // m); rho = q*m - c
    lim = c + m
    inS = bytearray(lim)
    for s in range(lim):
        inS[s] = 1 if s >= w[s % m] else 0
    # P and Dq
    P = []; Dq = 0
    lo, hi = q*m - rho, (q+1)*m - rho
    for s in range(m, lim):
        if not inS[s]: continue
        dec = False
        for a in range(m, s//2+1):
            if inS[a] and inS[s-a]:
                dec = True; break
        if dec:
            if lo <= s < hi: Dq += 1
        else:
            P.append(s)
    L = sum(inS[:c])
    n = sum(1 for p in P if p < c)
    W0 = n*L - q*Dq + rho
    pq = sum(1 for p in P if lo <= p < hi)
    W = len(P)*L - c
    return dict(m=m,c=c,q=q,rho=rho,n=n,L=L,W0=W0,pq=pq,W=W,phi=comb_phi(q,n))

def comb_phi(q,n):
    return n*n - comb(n+q-2, q-1)

if __name__ == '__main__':
    mmax = int(sys.argv[1]) if len(sys.argv)>1 else 7
    qmax = int(sys.argv[2]) if len(sys.argv)>2 else 8
    total = 0; failures = []; minrho = None
    for m in range(2, mmax+1):
        cnt = 0
        for x in gen_kunz(m, qmax):
            cnt += 1; total += 1
            w = [0] + [i + m*x[i] for i in range(1, m)]
            c = max(w) - m + 1
            q = -(-c // m); rho = q*m - c
            lim = c + m
            inS = bytearray(lim)
            for s in range(lim):
                inS[s] = 1 if s >= w[s % m] else 0
            # P, Dq
            P = []; Dq = 0
            lo, hi = q*m - rho, (q+1)*m - rho
            for s in range(m, lim):
                if not inS[s]: continue
                dec = False
                for a in range(m, s//2+1):
                    if inS[a] and inS[s-a]:
                        dec = True; break
                if dec:
                    if lo <= s < hi: Dq += 1
                else:
                    P.append(s)
            L = sum(inS[:c])
            n = sum(1 for p in P if p < c)
            W0 = n*L - q*Dq + rho
            if q < 4 or n < 1: continue
            phi = n*n - comb(n+q-2, q-1)
            # strong-only failure: W0 >= phi > W0 - rho  (i.e. S_q<0<=G_q)
            if W0 >= phi and W0 - rho < phi:
                pq = sum(1 for p in P if lo <= p < hi)
                W = len(P)*L - c
                rec = (rho, m, tuple(x), q, n, W0, phi, L, Dq, pq, W)
                failures.append(rec)
                if minrho is None or rho < minrho:
                    minrho = rho
                    print("NEW MIN", rec, flush=True)
        print(f"m={m} count={cnt} total={total} failures={len(failures)} minrho={minrho}", flush=True)
    print("TOTAL", total, "FAILURES", len(failures), "MINRHO", minrho)
    # print all failures with min rho
    if minrho is not None:
        print("examples at minrho:")
        for r in failures:
            if r[0] == minrho: print(r)

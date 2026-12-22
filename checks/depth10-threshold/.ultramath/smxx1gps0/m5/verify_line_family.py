#!/usr/bin/env python3
"""Exact verification of the beta-line family B(beta) and its Farey optimization H(q,n).
Pure integer / Fraction arithmetic.
"""
from fractions import Fraction as F
from math import comb
import sys

def gbeta_value(q, n, beta):
    """Value of W0-rho for Family B(beta): j(r)=1+floor((1+beta)*r)."""
    assert isinstance(beta, F) and 0 <= beta < 1
    C0 = n*(n-1)*(q-2)
    obj = C0
    R = 1
    for r in range(2, q+1):
        x = (1 + beta) * r
        j = 1 + x.numerator // x.denominator
        if j <= q:
            R = r
            obj += (n*(q-j)-q)*comb(n+r-2, r)
    return obj, R

def Phi(q,n): return n*n - comb(n+q-2,q-1)
def Bq(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def famA(q,n): return Phi(q,n)-n*(n-1)

def breakpoints(q):
    pts = {F(0), F(1)}
    for r in range(2, q+1):
        for t in range(0, r+1):
            pts.add(F(t, r))
    return sorted(pts)

def H_exact(q, n):
    """Min of G_beta over beta in [0,1): test every open Farey interval midpoint."""
    pts = breakpoints(q)
    best = None; bestint = None; bestval_at_left = None
    for i in range(len(pts)-1):
        a, b = pts[i], pts[i+1]
        x = (a+b)/2
        v, R = gbeta_value(q, n, x)
        if best is None or v < best:
            best = v; bestint = (a,b); Rbest=R
    return best, bestint, Rbest

def check_beta_construction(q, n, beta):
    """Fast exact structural check of the explicit Family B(beta) construction."""
    b = n-1
    p, Dbeta = beta.numerator, beta.denominator
    K = 2*q + 1
    Base = q + 1
    es = [K * (Base**i) for i in range(b)]
    comps_max_sum_r = q
    Emax = q * es[-1]
    # need m/D > 2q + Emax; choose m = D * (2q + Emax + 10)
    m = Dbeta * (2*q + Emax + 10)
    rho = m - 2
    c = q*m - rho
    a = [m + 2 + (p*(m//Dbeta)) + e for e in es]
    ok = True
    # basic interval/profile checks
    ok &= all(m+2 <= x < 2*m+2 for x in a)
    ok &= all(x < c for x in a) and len(set(a)) == b
    ok &= all(x > m for x in a)
    # extraction/level formula: j(r)=1+floor((1+beta)r)
    # and b_j counts C(n+r-2,r)
    bj = {j: 0 for j in range(2, q+1)}
    for r in range(2, q+1):
        xbeta = (1+beta)*r
        j = 1 + xbeta.numerator // xbeta.denominator
        if j <= q:
            bj[j] += comb(n+r-2, r)
    val = n*(n-1)*(q-2) + sum((n*(q-j)-q)*bj[j] for j in range(2, q+1))
    ok &= (val == gbeta_value(q, n, beta)[0])
    return ok, dict(m=m, c=c, rho=rho, es=es, a=a, bj=bj), val

def direct_invariants(m, rho, q, B):
    c = q*m - rho
    gens = [m] + list(B)
    N = 2*c
    S = bytearray(N+1); S[0] = 1
    for g in gens:
        for x in range(g, N+1):
            if S[x-g]: S[x] = 1
    S[c:N+1] = b'\x01'*(N+1-c)
    assert S[c-1] == 0
    X = []
    for res in range(m):
        x = res
        while not S[x]: x += m
        X.append(x)
    assert max(X) == c + m - 1
    P = []
    for x in range(1, c+m):
        if S[x]:
            dec = False
            for g in gens:
                if x-g > 0 and S[x-g]:
                    dec = True; break
            if not dec: P.append(x)
    L = sum(S[:c])
    prof = [0]*(q-1)
    for x in P:
        if x < c:
            j = (x + rho)//m
            if 1 <= j <= q-1: prof[j-1] += 1
    n = sum(prof)
    pq = sum(1 for x in P if c <= x < c+m)
    dq = m - pq
    W0 = n*L - q*dq + rho
    return dict(m=m, rho=rho, c=c, L=L, n=n, prof=prof, pq=pq, dq=dq, W0=W0, W0r=W0-rho, maxX=max(X))

def main():
    print("Exact verification of Family B(beta) and H(q,n)")
    # 1. structural checks for many rational beta
    betas = [F(0), F(1,2), F(1,3), F(2,3), F(1,5), F(2,13), F(5,32),
             F(19,120), F(3,11), F(99,100)]
    cnt = 0
    for q in range(10, 15):
        for n in range(2, min(q+3, 7)):
            for beta in betas:
                ok, info, val = check_beta_construction(q, n, beta)
                if not ok:
                    print("FAIL", q, n, beta); sys.exit(1)
                assert val >= Bq(q,n) - n*(n-1)
                cnt += 1
    print(f"Family B(beta) structural checks passed: {cnt} triples.")
    # 2. H(q,n) tables and lower-bound checks
    print("\nH(q,n) = min_beta G_beta(q,n) (exact, Farey breakpoints):")
    for q in range(10, 23):
        row = []
        for n in range(2, min(q+2, 11)):
            v, interval, R = H_exact(q, n)
            A = famA(q, n)
            assert v <= A
            assert v >= Bq(q,n) - n*(n-1)
            row.append(f"n{n}:{v}")
        print(f"q={q}: " + " ".join(row))
    # 2b. n=2: H(q,2)=2-q checked for q<=100
    for q in range(4, 101):
        v, iv, R = H_exact(q, 2)
        assert v == 2 - q, (q, v)
    print("n=2 identity H(q,2)=2-q verified for q=4..100.")
    # 3. q=22 exception verification
    print("\nq=22 line-family exceptions (beta=5/32 in interval (2/13,3/19)):")
    beta = F(5,32)
    for n in (3,4,5):
        v, R = gbeta_value(22, n, beta)
        A = famA(22, n)
        assert v < A
        ok, info, val = check_beta_construction(22, n, beta)
        assert ok and val == v
        print(f"  n={n}: beta=5/32 -> G={v} < FamilyA={A} (R={R})")
    # 4. direct from-definitions check of a nonzero-beta witness q=10,n=3,beta=1/2
    ok, info, val = check_beta_construction(10, 3, F(1,2))
    m = info['m']; rho = info['rho']; a = info['a']
    r = direct_invariants(m, rho, 10, a)
    assert r['prof'] == [1,2,0,0,0,0,0,0,0] and r['n'] == 3 and r['W0r'] == val == gbeta_value(10,3,F(1,2))[0]
    print(f"\nDirect from-definitions check (beta=1/2): q=10,n=3,m={m},rho={rho},a={a} -> W0-rho={r['W0r']} profile={r['prof']}")
    print("ALL LINE-FAMILY CHECKS PASSED")

if __name__ == "__main__":
    main()

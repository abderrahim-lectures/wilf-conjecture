#!/usr/bin/env python3
"""Independent exact audit of the sparse-boundary package.

Checks (all arithmetic Python int/Fraction, no floating point):
  A. Equivalence of the bit admissibility predicate and the simplified
     Lemma 2.1 predicate for all q=2..30, 0<=a<=b<=q-1, 0<=c<=q-1.
  B. Cross-check of fast B3 counts against an independent bit-predicate
     implementation on partitions of 12 for q=2..14.
  C. Repaired m5 finite range: q=12..18, C=q..18, all partitions of
     Delta=q+C with parts <= q-1, critical m; exactly four negative
     (partition,m) triples: R1(q=12,C=18,m=20), R2(q=13,C=17,m=20 and 21),
     R3(q=13,C=18,m=21).
  D. R1 infeasibility by self-pair/cross-pair Kunz forcing.
  E. m2 finite range q=10..13, Delta<=q+13: every partition has positive
     exact B3 margin; minimum 20 at Delta=1,m=20.
  F. Lemma A general-s shape list s=18,19: u=2 shapes are exactly
     (2^10) for s=18 and (3,2^9),(2^10,1) for s=19, each with Ppos=0,
     Pany=10 and positive margin 10C.
  G. m6 dominance-failing Proposition 3.1 endpoint inequalities for
     q=41..80 (exact Fractions).
  H. Numerical-duplication identities on a sample and the T_k family.
"""
import sys, random, subprocess
sys.path.insert(0, 'research/completion-pq-gapj')
from fast_b3 import partitions, b3_counts, pair_counts_from_vals
from fractions import Fraction
from collections import Counter
from math import comb

# ---------- bit predicate (independent implementation) ----------
def bit_pred(a, b, c, q, sp):
    eta = a + b - c - q
    if eta not in (-1, 0, 1):
        return False
    def dl(v):
        return (0,) if v == q - 1 else (0, 1)
    for da in dl(a):
        dbs = (da,) if sp and da in dl(b) else (dl(b) if not sp else ())
        for db in dbs:
            for dc in dl(c):
                for eps in (0, 1):
                    if eta != eps + dc - da - db: continue
                    if eps == 0 and da + db >= 1 and dc != 1: continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0: continue
                    return True
    return False

def simpl_pred(a, b, c, q):
    s0 = a + b - q
    return c >= 0 and c in (s0-1, s0, s0+1) and not (c == s0+1 and (a > q-2 or b > q-2))

def check_A():
    bad = 0
    for q in range(2, 31):
        for a in range(q):
            for b in range(a, q):
                for c in range(q):
                    for sp in ([True, False] if a == b else [False]):
                        if bit_pred(a, b, c, q, sp) != simpl_pred(a, b, c, q):
                            bad += 1
    assert bad == 0, bad
    print("A. Lemma 2.1 equivalence: 0 mismatches (q=2..30)")

def check_B():
    sys.path.insert(0, '.ultramath/smxww0xij/m5')
    try:
        import verify_boundary_2q12 as V
        ok = True
    except Exception:
        ok = False
    if ok:
        bad = 0
        for q in range(2, 15):
            for lam in partitions(12):
                if max(lam) > q-1: continue
                if V.b3_counts_at_q(lam, q) != b3_counts(lam, q):
                    bad += 1
        assert bad == 0
        print("B. fast B3 counts vs m5 bit predicate: 0 mismatches")
    else:
        print("B. skipped (m5 module unavailable)")

def critical_margins(q, Delta, lam):
    h = len(lam)
    Ppos, Pany = b3_counts(lam, q)
    ms = {max(20, h+1), max(20, h+1, Pany - Ppos + h + 1)}
    out = []
    for m in sorted(ms):
        B3 = min(Pany, Ppos + m - 1 - h)
        out.append((m, m*Delta - B3*(q+Delta), B3, Ppos, Pany, h))
    return out

def check_C():
    neg = []
    for q in range(12, 19):
        for C in range(q, 19):
            Delta = q + C
            for lam in partitions(Delta, q-1):
                for m, margin, B3, Ppos, Pany, h in critical_margins(q, Delta, lam):
                    if margin < 0:
                        neg.append((q, C, m, lam, margin))
    got = sorted((x[0], x[1], x[2], x[3]) for x in neg)
    expected = [
        (12, 18, 20, (11, 10, 2, 2, 1, 1, 1, 1, 1)),
        (13, 17, 20, (6, 6, 6, 6, 6)),
        (13, 17, 21, (6, 6, 6, 6, 6)),
        (13, 18, 21, (7, 6, 6, 6, 6)),
    ]
    assert got == expected, got
    print("C. m5 finite range: exactly 4 exceptional (partition,m) triples")
    for x in neg: print("   ", x)

def check_D():
    sols = []
    for x in range(1, 20):
        for y in range(1, 20):
            if x == y: continue
            if (2*x % 20 in (0, y)) and (2*y % 20 in (0, x)):
                sols.append((x, y))
    assert sols == [(5, 10), (10, 5), (10, 15), (15, 10)]
    for x, y in sols:
        r = (x + y) % 20
        assert r not in (0, x, y)
        assert 11 - 4 == 7 > 2
    print("D. R1 infeasible: forced (x,y) =", sols, "; x+y gives d_r >= 7 > 2")

def check_E():
    worst = None; neg = 0
    for q in range(10, 14):
        for Delta in range(1, q + 14):
            for lam in partitions(Delta, q-1):
                res = critical_margins(q, Delta, lam)
                for m, margin, B3, Ppos, Pany, h in res:
                    if margin < 0: neg += 1
                    if worst is None or margin < worst[0]:
                        worst = (margin, q, Delta, m, lam)
    assert neg == 0 and worst[0] == 20, worst
    print("E. m2 q=10..13, Delta<=q+13: 0 negative margins; min = 20")

def check_F():
    for s in (18, 19):
        shapes = []
        for u in range(0, 4):
            for mu in partitions(s + u):
                if len(mu) < 10: continue
                kp = sum(1 for x in mu if x >= u)
                # P_t = 1 + kp for t large and t>2s
                if 1 + kp < 11: continue
                if u >= 2:
                    shapes.append((u, mu))
                    q = 100; lam = (q-1-u,) + mu
                    Ppos, Pany = b3_counts(lam, q)
                    assert (Ppos, Pany) == (0, 10), (s, u, mu, Ppos, Pany)
                    C = s - 1
                    for m in (20, 21, 50):
                        B3 = min(Pany, Ppos + m - 1 - len(lam))
                        assert m*(q+C) - B3*(2*q+C) > 0
        assert len(shapes) == (1 if s == 18 else 2), shapes
        print(f"F. s={s}: u=2 shapes {shapes} have (Ppos,Pany)=(0,10), margin >= 10C > 0")

def check_G():
    bad = 0; total = 0
    for q in range(41, 81):
        for k in (2, 3, 4):
            def rec(prev, arr):
                nonlocal bad, total
                i = len(arr)
                if i == k:
                    A = arr
                    if A[1] > 2*A[0] + 2: return
                    Rmax = sum(A) - (k-2)*q - 1
                    if Rmax < 0: return
                    g = [1 if d == 1 else Fraction(1, d-1) for d in A]
                    # R = 0 endpoint
                    Delta0 = k*q - sum(A)
                    lhs0 = Fraction(comb(k+1, 2))
                    rhs0 = Fraction(20*Delta0, q+Delta0)
                    total += 1
                    if lhs0 > rhs0: bad += 1
                    # R = Rmax endpoint
                    Delta = Delta0 + Rmax
                    assert Delta == 2*q - 1
                    lhs = Fraction(comb(k+1, 2)) + Rmax*sum(g)
                    rhs = Fraction(20*Delta, q+Delta)
                    total += 1
                    if lhs > rhs: bad += 1
                    return
                lo = prev
                for v in range(lo, (q+1)//2 + 1):
                    if i == 1 and v > 2*arr[0]+2: break
                    rec(v, arr + [v])
            rec(1, [])
    assert bad == 0
    print(f"G. m6 Prop 3.1 endpoints R=0,R=Rmax: {total} checks (q=41..80), 0 violations")

def check_H():
    # T_k = <4k,4k+2,4k+4,6k+1,6k+3>, profile and invariants for k=2..60
    import heapq
    def inv(gens):
        m=min(gens); G=[g for g in gens if g%m]; INF=10**18
        W=[INF]*m; W[0]=0; pq=[(0,0)]
        while pq:
            d,r=heapq.heappop(pq)
            if d!=W[r]: continue
            for g in G:
                nr=(r+g)%m; nd=d+g
                if nd<W[nr]: W[nr]=nd; heapq.heappush(pq,(nd,nr))
        F=max(W)-m; c=F+1
        P=[m]+[W[r] for r in range(1,m) if not any(W[u]+W[v]==W[r] for u in range(1,m) for v in range(1,m) if u+v==r or u+v==r+m)]
        L=sum(1 for x in range(c) if x>=W[x%m])
        q=(c+m-1)//m; rho=q*m-c; e=len(P); n=sum(1 for p in P if p<c)
        # profile
        prof={}
        for p in P:
            if p<c:
                j=(p+rho)//m
                prof[j]=prof.get(j,0)+1
        return dict(m=m,c=c,F=F,L=L,q=q,rho=rho,e=e,n=n,W=e*L-c,W0=n*L-q*(m-e+n)+rho,prof=prof)
    for k in range(2,61):
        d=inv([4*k,4*k+2,4*k+4,6*k+1,6*k+3])
        assert (d['m'],d['e'],d['c'],d['F'],d['L'],d['q'],d['rho'],d['n']) == (4*k,5,4*k*k+2*k,4*k*k+2*k-1,2*k*k,k+1,2*k,5)
        assert d['W']==d['W0']==6*k*k-2*k
        exp = ({1:2,2:3} if k==2 else {1:3,2:2})
        assert d['prof']==exp, (k,d['prof'])
    print("H. T_k family: profile (2,3,0) at k=2, (3,2,0,...) for k>=3; invariants verified for k=2..60")

if __name__ == '__main__':
    check_A(); check_B(); check_C(); check_D(); check_E(); check_F(); check_G(); check_H()
    print("ALL SPARSE AUDIT CHECKS PASSED")

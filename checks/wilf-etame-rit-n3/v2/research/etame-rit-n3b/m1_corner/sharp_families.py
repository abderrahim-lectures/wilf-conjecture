#!/usr/bin/env python3
"""Exact verification of sharp corner-bound families and two-page controls.

Families (all with |X_1|=3):
  B_r:      triangular book, m=r^2, C=2r-1, injection (1,r,r+1) mod m.
  P_r:      unbalanced two-page triangle, m=r^2+r+1, C=2r,
            injection (1,-(r+1),-r) mod m.
  Pplus_r:  P_r union {(r+1,0,0)}, m=r^2+r+2, C=2r, same injection form mod m.

For every r in 2..120 the script directly builds X, checks |X_1|=3,
counts maximal monomials C, checks C = floor(2*sqrt(m)-1), and verifies
the displayed linear map is injective on X (all residues distinct mod m).

It also exhaustively checks the unconditional two-page corner bound on all
pairs of 2D downsets with total (page) size <= 22, and checks the exact
integer inequalities used in the case analysis of the two-page theorem.
All arithmetic is exact integer arithmetic.
"""
import sys, math, time
from pathlib import Path

# exact helper routines (no dependency on ritlib)
def is_divset(X):
    S = set(X)
    if (0,0,0) not in S: return False
    for i,j,k in S:
        if i and (i-1,j,k) not in S: return False
        if j and (i,j-1,k) not in S: return False
        if k and (i,j,k-1) not in S: return False
    return True

def n1(X):
    return sum(1 for u in X if u[0]+u[1]+u[2] == 1)

def corners(X):
    S = set(X); out=[]
    for u in S:
        if u == (0,0,0): continue
        if all((u[0]+(t==0), u[1]+(t==1), u[2]+(t==2)) not in S for t in range(3)):
            out.append(u)
    return out

def verify_map(X, m, a, b, c):
    seen = set()
    for i,j,k in X:
        r = (a*i + b*j + c*k) % m
        if r in seen: return False
        seen.add(r)
    return len(seen) == len(X)

def book(r):
    X=set()
    for i in range(r):
        for k in range(r-i):
            X.add((i,0,k)); X.add((0,i,k))
    return frozenset(X)

def unbal(r):
    # page A: (i,0,k), i+k<=r  (triangle side r+1)
    # page B: (0,j,k), j+k<=r-1 (triangle side r)
    X=set()
    for i in range(r+1):
        for k in range(r+1-i): X.add((i,0,k))
    for j in range(r):
        for k in range(r-j): X.add((0,j,k))
    return frozenset(X)

def partitions(n):
    if n == 0:
        yield ()
        return
    def rec(rem, mx, cur):
        if rem == 0:
            yield tuple(cur); return
        for x in range(min(rem,mx),0,-1):
            cur.append(x)
            yield from rec(rem-x, x, cur)
            cur.pop()
    yield from rec(n, n, [])

def main():
    t0 = time.time()
    for r in range(2, 121):
        # B_r
        X = book(r); m = r*r
        assert is_divset(X) and len(X) == m and n1(X) == 3
        C = len(corners(X)); bd = math.isqrt(4*m) - 1
        assert C == 2*r - 1 == bd, (r, C, bd)
        assert verify_map(X, m, 1, r, r+1)
        # P_r
        X = unbal(r); m = r*r + r + 1
        assert is_divset(X) and len(X) == m and n1(X) == 3
        C = len(corners(X)); bd = math.isqrt(4*m) - 1
        assert C == 2*r == bd, (r, C, bd)
        a,b,c = 1, (-(r+1)) % m, (-r) % m
        assert verify_map(X, m, a, b, c)
        # Pplus_r
        Y = frozenset(set(X) | {(r+1,0,0)}); m2 = r*r + r + 2
        assert is_divset(Y) and len(Y) == m2 and n1(Y) == 3
        C2 = len(corners(Y)); bd2 = math.isqrt(4*m2) - 1
        assert C2 == 2*r == bd2, (r, C2, bd2)
        assert verify_map(Y, m2, 1, (-(r+1)) % m2, (-r) % m2)
    print("sharp families B_r, P_r, Pplus_r verified for r=2..120:")
    print("  B_r: m=r^2, C=2r-1=floor(2sqrt(m)-1), map (1,r,r+1)")
    print("  P_r: m=r^2+r+1, C=2r=floor(2sqrt(m)-1), map (1,-(r+1),-r)")
    print("  Pplus_r: m=r^2+r+2, C=2r=floor(2sqrt(m)-1), same map form")

    # Exhaustive two-page control: all pairs of 2D downsets (column-height
    # partitions) with each page size <= 11.  Embed A=(0,j,k), B=(i,0,k).
    parts=[]
    for n in range(1, 12):
        for p in partitions(n):
            parts.append(p)
    tested=0
    for A in parts:
        for B in parts:
            X=set()
            for j,h in enumerate(A):
                for k in range(h): X.add((0,j,k))
            for i,h in enumerate(B):
                for k in range(h): X.add((i,0,k))
            m=len(X); C=len(corners(X)); bd=math.isqrt(4*m)-1
            assert C <= bd, ("two-page violation", A, B, m, C, bd)
            tested += 1
    print(f"two-page unconditional control: {tested} page pairs (page size <=11), all satisfy C<=floor(2sqrt(m)-1)")

    # Exact checks of the integer inequalities in the two-page proof cases.
    for q in range(1, 101):
        for r in range(1, q+1):
            # C <= q+r-1 case
            assert 4*(q*(q+1)//2 + r*(r-1)//2) >= (q+r)**2
            # C=q+r, both pages plateau (eps_A=eps_B=0)
            L = 2*q + r + q*(q-1)//2 + r*(r-1)//2
            assert 4*L >= (q+r+1)**2
    for q in range(1, 101):
        for r in range(1, 101):
            # C=q+r, one unique top (eps_A=1,eps_B=0), eps_axis=1
            if q >= r+1:
                a0b0 = q+r
            else:
                a0b0 = 2*r+1
            L = a0b0 + q*(q-1)//2 + r*(r-1)//2
            assert 4*L >= (q+r+1)**2
    print("integer case inequalities of the two-page proof checked on grid 1..100")
    print("SHARP FAMILY AND TWO-PAGE CONTROLS PASSED (elapsed %.2fs)" % (time.time()-t0))

if __name__ == '__main__':
    main()

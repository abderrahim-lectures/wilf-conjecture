#!/usr/bin/env python3
"""Exact verification of two-level rational Kunz points on bad faces.

All arithmetic uses fractions.Fraction / Python ints.  No floats enter any
certificate assertion.
"""
from fractions import Fraction as F
import itertools, sys

def tight_and_check(x, m):
    """Return (violations, tight_equalities) for Kunz inequalities.
    tight entries are (i, j, k, carry) with 1<=i<=j<=m-1,
    k in 1..m-1, carry in {0,1}, and x_i+x_j+carry = x_k.
    """
    viol = []
    eq = []
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                v = x[i-1] + x[j-1] - x[s-1]
                k, carry = s, 0
            elif s > m:
                v = x[i-1] + x[j-1] + 1 - x[s-m-1]
                k, carry = s - m, 1
            else:
                continue
            if v < 0:
                viol.append((i, j, k, carry, v))
            elif v == 0:
                eq.append((i, j, k, carry))
    return viol, eq

def invariants(x, m):
    """Exact (e, t, c, g, |L|, W) from the face defined by all tight inequalities."""
    viol, eq = tight_and_check(x, m)
    assert not viol, viol
    rhs = {k for i, j, k, c in eq}
    add = {i for i, j, k, c in eq} | {j for i, j, k, c in eq}
    e = m - len(rhs)              # e-1 = #variables not on any RHS  => e=m-|rhs|
    t = (m - 1) - len(add)        # t = #variables not on any LHS
    w = [m*x[i-1] + i for i in range(1, m)]
    M = max(w)
    c = M - m + 1                 # conductor = max Ap(Ap(S,m)) - m + 1
    g = sum(x)
    L = c - g
    W = e*L - c
    return dict(e=e, t=t, c=c, g=g, L=L, W=W, maxw=M, tight=eq)

def check_special(m, xlist, f_expect, e_expect, t_expect, W_expect, c_expect):
    x = [F(a) for a in xlist]
    assert all(v >= 1 for v in x)
    inv = invariants(x, m)
    assert inv['e'] == e_expect, (m, inv['e'], e_expect)
    assert inv['t'] == t_expect, (m, inv['t'], t_expect)
    assert inv['W'] == W_expect, (m, inv['W'], W_expect)
    assert inv['c'] == c_expect, (m, inv['c'], c_expect)
    # f maximal weight and (4.1) w_i <= w_f
    w = [m*x[i-1] + i for i in range(1, m)]
    assert w[f_expect-1] == max(w), (m, w, f_expect)
    assert all(wi <= w[f_expect-1] for wi in w)
    # f must be a maximal element of the poset (not an addend in a tight eq)
    add = {i for i,j,k,c in inv['tight']} | {j for i,j,k,c in inv['tight']}
    assert f_expect not in add, (m, f_expect, add)
    # bad-face criteria: e <= t and 2e < m
    assert inv['e'] <= inv['t'] and 2*inv['e'] < m, (m, inv['e'], inv['t'])
    # violation of Wilf: e*(c-g) < c
    assert inv['W'] < 0
    return inv

def verify_family(r):
    """Two-level family at m=4r, r>=3, A_r={1,3,...,2r-1} U {2r}."""
    m = 4*r
    A = set(range(1, 2*r, 2)) | {2*r}
    B = set(range(1, m)) - A
    assert len(A) == r+1 and len(B) == 3*r-2
    h = 6*r
    x = [F(h-i, m) if i in A else F(2*h-i, m) for i in range(1, m)]
    assert all(v >= 1 for v in x)
    viol, eq = tight_and_check(x, m)
    assert not viol
    # predicted equality set: i,j in A and (i+j) mod m in B
    pred = []
    for a in sorted(A):
        for b in sorted(A):
            if a > b: continue
            s = a + b
            if s < m:
                k, carry = s, 0
            elif s > m:
                k, carry = s-m, 1
            else:
                continue
            if k in B:
                pred.append((a, b, k, carry))
    assert set(eq) == set(pred), (r, len(eq), len(pred))
    inv = invariants(x, m)
    assert inv['e'] == r+2 and inv['t'] == 3*r-2
    assert inv['c'] == 8*r+1
    assert inv['g'] == F(17*r-8, 2)
    assert inv['W'] == -F(r*r + 8*r - 18, 2)
    assert inv['W'] < 0
    assert inv['e'] <= inv['t'] and 2*inv['e'] < m
    # f=2 is in B, maximal weight 2h=12r and a maximal poset element
    w = [m*x[i-1] + i for i in range(1, m)]
    assert w[1] == 2*h == max(w)
    add = {i for i,j,k,c in eq} | {j for i,j,k,c in eq}
    assert add == A and 2 not in add
    assert all(wi <= w[1] for wi in w)
    # integer point x_int = 1 on A, 2 on B lies on the same face F_r
    x_int = [F(1) if i in A else F(2) for i in range(1, m)]
    inv_int = invariants(x_int, m)
    assert set(inv_int['tight']) == set(eq)
    assert inv_int['e'] == r+2 and inv_int['t'] == 3*r-2
    assert inv_int['W'] == r*r - 3*r + 6 and inv_int['W'] > 0
    return inv, x, inv_int

def two_level_enumeration(m):
    """Exact count of two-level (weights h,2h) bad rational points for all A.
    Uses integer arithmetic (2m W as an integer numerator)."""
    full = (1 << (m-1)) - 1
    bad = neg = 0
    best = None
    for mask in range(1, full):           # proper nonempty A
        A = [i+1 for i in range(m-1) if (mask >> i) & 1]
        L = A[-1]
        a = len(A)
        rhs = 0
        used = 0
        for i in A:
            bi = 1 << (i-1)
            for j in A:
                k = (i+j) % m
                if k == 0:
                    continue
                if not ((mask >> (k-1)) & 1):       # k in B
                    rhs |= 1 << (k-1)
                    used |= bi | (1 << (j-1))
        s = rhs.bit_count()
        e = m - s
        t = (m - 1) - used.bit_count()
        if e <= t and 2*e < m:
            bad += 1
            h = m + L
            c = m + 2*L + 1
            Gnum = 2*(2*m - 2 - a)*h - m*(m-1)       # = 2m g
            N = 2*m*(e-1)*c - e*Gnum                 # = 2m W
            if N < 0:
                neg += 1
                if best is None or N < best[0]:
                    best = (N, A, e, t)
    return bad, neg, best

def main():
    print("== Exact checks for the infinite two-level family (m=4r, r>=3) ==")
    for r in range(3, 61):
        inv, x, inv_int = verify_family(r)
    print("  r=3..60: all passed; e=r+2, t=3r-2, c=8r+1, W=-(r^2+8r-18)/2 < 0;"
          " same face has integer point (1 on A, 2 on B) with W=r^2-3r+6 > 0")
    r = 3
    inv, x, inv_int = verify_family(r)
    print("  r=3 (m=12): x =", [str(v) for v in x])
    print("  invariants:", {k: str(inv[k]) for k in ('e','t','c','g','L','W','maxw')})
    r = 4
    inv, x, inv_int = verify_family(r)
    print("  r=4 (m=16): x =", [str(v) for v in x])
    print("  invariants:", {k: str(inv[k]) for k in ('e','t','c','g','L','W','maxw')})

    print("== Special isolated examples m=9 and m=11 ==")
    x9 = [F(3), F(4,3), F(11,9), F(8,3), F(1), F(22,9), F(7,3), F(20,9)]
    inv9 = check_special(9, x9, f_expect=1, e_expect=4, t_expect=5, W_expect=F(-44,9), c_expect=20)
    print("  m=9: W=-44/9, e=4, t=5, f=1, 2e=8<9")
    x11 = [F(3), F(15,11), F(14,11), F(30,11), F(12,11), F(1), F(27,11), F(26,11), F(25,11), F(24,11)]
    inv11 = check_special(11, x11, f_expect=1, e_expect=5, t_expect=6, W_expect=F(-29,11), c_expect=24)
    print("  m=11: W=-29/11, e=5, t=6, f=1, 2e=10<11")

    print("== Same face F (r=3, m=12): rational point vs integer semigroup ==")
    # rational point is x from family r=3 (same tight equalities as below)
    inv_r, xr, inv_r_int = verify_family(3)
    x_int = [F(v) for v in [1,2,1,2,1,1,2,2,2,2,2]]
    inv_i = invariants(x_int, 12)
    assert set(inv_i['tight']) == set(inv_r['tight'])
    assert inv_i['W'] == 6 and inv_r['W'] == F(-15,2)
    print("  rational W =", inv_r['W'], "; same-face integer point W =", inv_i['W'])
    print("  integer point x =", [str(v) for v in x_int])

    print("== Exact two-level subset enumeration, m=5..18 ==")
    for m in range(5, 19):
        bad, neg, best = two_level_enumeration(m)
        print(f"  m={m:2d}: bad={bad:5d} negative={neg:5d} best={best}")

    print("ALL EXACT CHECKS PASSED")

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Exact verification of the extended sparse range inside |L| <= 2q+12
(Task 3, boundary |L|=2q+12).

Proves/checks:
  (A) q=12,26,27: exhaustive partition check of Delta=q+12 with parts<=q-1
      and m>=20 using the B3 admissibility bound and the necessary Eliahou
      condition e=m-D < m/3 (i.e. D > 2m/3 for a counterexample).
  (B) q>=28: symbolic uniform check of the 19 shapes with P_t>=11;
      all shape margins m(q+12)-B3(2q+12)>0 except (q-2,2^3,1^8) at
      m=21,q>=121, where D=11, e=10 >= 21/3=7 and Eliahou 2020 Theorem 1
      (sources/eliahou-2020-graph.txt line 56) gives W>=0.
All arithmetic is exact integers. No floating point.
"""
from functools import lru_cache
from collections import Counter
import sys

@lru_cache(None)
def partitions(n, maxpart=None):
    if n == 0:
        return ((),)
    if maxpart is None or maxpart > n:
        maxpart = n
    out = []
    for x in range(maxpart, 0, -1):
        for rest in partitions(n - x, min(x, n - x)):
            out.append((x,) + rest)
    return tuple(out)

def is_qm1(pair):
    return pair == (1, -1)

def feasible_for_q(a, b, c, q, selfpair):
    """Exact admissibility predicate (results/near-miss-topheavy.md eq. (2.5)).

    a,b,c are affine pairs (A,B) representing A*q+B.  eta=a+b-c-q must lie
    in {-1,0,1}; delta_x=0 if x=q-1; order constraints as in the record.
    """
    eta = (a[0] + b[0] - c[0] - 1) * q + (a[1] + b[1] - c[1])
    if eta not in (-1, 0, 1):
        return False
    def deltas(v):
        return (0,) if is_qm1(v) else (0, 1)
    for da in deltas(a):
        dbs = (da,) if selfpair and da in deltas(b) else (() if selfpair else deltas(b))
        if selfpair and da not in deltas(b):
            continue
        for db in dbs:
            for dc in deltas(c):
                for eps in (0, 1):
                    if eta != eps + dc - da - db:
                        continue
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def feasible_all_q_ge(a, b, c, selfpair, Q0):
    """Return True iff feasible_for_q(a,b,c,q,selfpair) holds for ALL q>=Q0.
    Finite disjunction over delta/eps; each equation is affine in q."""
    eta = (a[0] + b[0] - c[0] - 1, a[1] + b[1] - c[1])
    def deltas(v):
        return (0,) if is_qm1(v) else (0, 1)
    # Collect forbidden isolated roots: we require no root >= Q0 where the
    # predicate FAILS?  We check universal truth by requiring some assignment
    # that works identically for all q>=Q0 (A=0 and B=rhs).
    for da in deltas(a):
        dbs = (da,) if selfpair and da in deltas(b) else (() if selfpair else deltas(b))
        if selfpair and da not in deltas(b):
            continue
        for db in dbs:
            for dc in deltas(c):
                for eps in (0, 1):
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    rhs = eps + dc - da - db
                    if eta[0] == 0 and eta[1] == rhs:
                        return True
    return False

def aff(x, q):
    return (1, -1) if x == q - 1 else (0, x)

def counts_exact(lam, q):
    t = q - 1; h = len(lam); cnt = Counter(lam); vals = sorted(cnt)
    Ppos = Pany = P = 0
    for i, a in enumerate(vals):
        na = cnt[a]
        pairs = [(a, a, True, na)]
        if na >= 2:
            pairs.append((a, a, False, na * (na - 1) // 2))
        for b in vals[i + 1:]:
            pairs.append((a, b, False, na * cnt[b]))
        for a1, b1, sp, mult in pairs:
            if a1 + b1 >= t:
                P += mult
            A = aff(a1, q); B = aff(b1, q)
            pos = any(feasible_for_q(A, B, aff(c, q), q, sp) for c in vals)
            zero = feasible_for_q(A, B, (0, 0), q, sp)
            if pos:
                Ppos += mult
            if pos or zero:
                Pany += mult
    return h, P, Ppos, Pany

def check_finite_q(q):
    Delta = q + 12; t = q - 1
    parts = partitions(Delta, t)
    bad = []
    for lam in parts:
        h = len(lam)
        P = sum(1 for i in range(h) for j in range(i, h) if lam[i] + lam[j] >= t)
        mmax = (P * (q + Delta) - 1) // Delta
        if mmax < 20:
            continue
        h2, P2, Ppos, Pany = counts_exact(lam, q)
        assert h2 == h and P2 == P
        for m in range(20, mmax + 1):
            if h > m - 2:
                continue
            B3 = min(Pany, Ppos + m - 1 - h)
            # A counterexample must have D <= B3, D > 2m/3 (Eliahou) and
            # m*Delta < D*(q+Delta); both must hold for the upper bound B3.
            if 3 * B3 > 2 * m and m * Delta < B3 * (q + Delta):
                bad.append((lam, h, P, Ppos, Pany, m, B3))
    return len(parts), bad

def check_uniform_q_ge_28():
    """Enumerate the 19 shapes (u=1: mu partition of 14 into k>=10 parts;
    u=0: mu partition of 13 into k>=10 parts) and check uniform Ppos/Pany
    for all q>=28."""
    Q0 = 28
    shapes = []
    for u, sm in [(1, 14), (0, 13)]:
        for mu in partitions(sm):
            k = len(mu)
            if k < 10:
                continue
            lead = (1, -2 + u)  # u=1: q-2; u=0: q-1
            lam = [lead] + [(0, x) for x in mu]
            h = len(lam)
            cnt = Counter(lam); vals = sorted(cnt)
            Ppos = Pany = P = 0
            for i, a in enumerate(vals):
                na = cnt[a]
                pairs = [(a, a, True, na)]
                if na >= 2:
                    pairs.append((a, a, False, na * (na - 1) // 2))
                for b in vals[i + 1:]:
                    pairs.append((a, b, False, na * cnt[b]))
                for a1, b1, sp, mult in pairs:
                    # P_t count uniformly for q>=28: a1(q)+b1(q) >= q-1.
                    A = a1[0] + b1[0] - 1
                    B = a1[1] + b1[1] + 1  # sum - (q-1)
                    v28 = A * Q0 + B
                    if A >= 0 and v28 >= 0:
                        P += mult
                    else:
                        # must be never qualifying on q>=28
                        assert A <= 0 and v28 < 0, (a1, b1, A, B)
                    pos = any(feasible_all_q_ge(a1, b1, c, sp, Q0) for c in vals)
                    zero = feasible_all_q_ge(a1, b1, (0, 0), sp, Q0)
                    if pos:
                        Ppos += mult
                    if pos or zero:
                        Pany += mult
            shapes.append((u, tuple(mu), h, P, Ppos, Pany))
    return shapes

def main():
    for q in (12, 26, 27):
        nparts, bad = check_finite_q(q)
        print('q=%d: partitions(Delta=%d, maxpart=%d)=%d, survivors=%d' % (
            q, q + 12, q - 1, nparts, len(bad)))
        for x in bad:
            print('  SURVIVOR', x)
        assert not bad
    shapes = check_uniform_q_ge_28()
    print('q>=28: extremal shapes with P_t>=11:', len(shapes))
    ans = []
    for (u, mu, h, P, Ppos, Pany) in shapes:
        assert P >= 11
        # B3(q,q+12,m)=min(Pany, Ppos+m-1-h)
        # Check all m>=20: either margin >0 for all q>=28, or identify bad.
        for m in range(20, 100):
            B3 = min(Pany, Ppos + m - 1 - h)
            # margin = m(q+12) - B3(2q+12) = (m-2B3)q + 12(m-B3)
            A = m - 2 * B3; B = 12 * (m - B3)
            # For m>=22 maybe B3 saturated; check all m up to 99 (>= h+... saturation)
            if A >= 0:
                ok = (A * 28 + B > 0)
            else:
                ok = False
            if not ok:
                ans.append((u, mu, h, P, Ppos, Pany, m, B3, A, B))
    print('non-positive-margin (shape,m) entries for q>=28:', len(ans))
    for x in ans:
        print('  BADMARGIN', x)
    # The only bad margin must be the single shape (u=1,(2,2,2,1^8),m=21)
    assert len(ans) == 1, ans
    u, mu, h, P, Ppos, Pany, m, B3, A, B = ans[0]
    assert u == 1 and mu == (2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1) and m == 21 and B3 == 11
    # For this shape: A=-1, B=120, margin=120-q.
    assert A == -1 and B == 120
    # q>=121: W<0 forces D=11 -> e=m-D=10 >= 21/3 -> Eliahou Theorem 1.
    assert 3 * 10 >= 21
    print('single residual shape: (q-2,2^3,1^8), m=21, q>=121; D=11 -> e=10 >= 21/3')
    print('Eliahou 2020 Theorem 1 (|P|>=m/3 => Wilf) excludes it; q<=120 margin >=0.')
    print('EXACT VERIFICATION PASSED: |L|<=2q+12, q>=12 => W>=0')

if __name__ == '__main__':
    main()

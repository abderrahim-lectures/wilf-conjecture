#!/usr/bin/env python3
"""Exact Kneser divisor / level-sumset closure criterion (KDC).

Let l_r = q - d_r be the level function of a Kunz vector (r=1..m-1),
l_0=0, and L_a = {r in Z/mZ : l_r <= a} the cumulative level sets.
For a,b >= 1 with a+b+1 <= q-1 (resp. a multiset a_1..a_k with
sum a_t + k - 1 <= q-1) one has L_a + L_b subseteq L_{a+b+1} (resp.
L_{a_1}+...+L_{a_k} subseteq L_r), with r* = m-1-rho not in L_r.
By Kneser (finite abelian group Z/mZ), for the stabilizer H of the sumset
of order d | m, one has H subseteq the sumset subseteq L_r, hence
d < m and (m/d) does not divide r*, and
  |L_r| >= d (sum_t ceil(|L_{a_t}|/d) - (k-1)).
If no admissible divisor d (d|m, d<m, (m/d) not dividing r*) satisfies
this for a tuple (a_t) with r = sum a_t + k - 1 <= q-1, the signature is
not realisable.  This is Theorem 2.1 of results/realisability-additive.md
(re-proved in REPORT.md).

In the q=9, p_q=1 hit notation, n_j = mult(9-j) for 1<=j<=8 and
|L_a| = 1 + sum_{j=1}^a n_j for 0<=a<=8 (l_0=0).  All arithmetic is exact
Python integer arithmetic.
"""
import collections


def divisors(m):
    ds = []
    d = 1
    while d * d <= m:
        if m % d == 0:
            ds.append(d)
            if d * d != m:
                ds.append(m // d)
        d += 1
    return sorted(ds)


def level_sizes_from_lam(lam, q=9):
    """S[a] = |L_a| = 1 + #{r: 0<l_r<=a}, a=0..q-1."""
    cnt = collections.Counter(lam)
    S = [0] * q
    S[0] = 1
    cur = 1
    for a in range(1, q):
        cur += cnt.get(q - a, 0)
        S[a] = cur
    return S


def level_sizes_from_levels(levels, q=9):
    """Exact S[a] from a full level assignment levels[r] (r=1..m-1)."""
    cnt = collections.Counter(levels)
    S = [0] * q
    S[0] = 1
    cur = 1
    for a in range(1, q):
        cur += cnt.get(a, 0)
        S[a] = cur
    return S


def all_tuples(q=9):
    """All nondecreasing tuples of integers >=1 with k>=2 and
    r = sum(a_t) + k - 1 <= q-1."""
    out = []

    def gen(rem, kk, mn, cur):
        if kk == 1:
            if rem >= mn:
                yield cur + [rem]
            return
        for a in range(mn, rem // kk + 1):
            yield from gen(rem - a, kk - 1, a, cur + [a])

    for k in range(2, q):
        # sum a_t = n <= q - k
        for n in range(k, (q - 1) - k + 2):
            for tup in gen(n, k, 1, []):
                out.append((tuple(tup), n + k - 1))
    return out


_ALL_TUPLES = {q: all_tuples(q) for q in (2, 3, 4, 5, 6, 7, 8, 9)}


def kdc_witness(S, q, m, rho, tuples=None):
    """Return a violating (tuple, r, S_r, bounds) or None.

    S[a]=|L_a| for a=0..q-1.  Allowed divisors d|m, d<m, (m/d) not | r*.
    """
    if tuples is None:
        tuples = _ALL_TUPLES[q]
    rstar = m - 1 - rho
    ds = [d for d in divisors(m) if d < m and rstar % (m // d) != 0]
    if not ds:
        return None
    for tup, r in tuples:
        sr = S[r]
        allfail = True
        bounds = []
        for d in ds:
            bound = d * (sum((S[a] + d - 1) // d for a in tup) - (len(tup) - 1))
            bounds.append((d, bound))
            if bound <= sr:
                allfail = False
                break
        if allfail:
            return (tup, r, sr, bounds)
    return None


def kdc_kill(S, q, m, rho):
    return kdc_witness(S, q, m, rho) is not None

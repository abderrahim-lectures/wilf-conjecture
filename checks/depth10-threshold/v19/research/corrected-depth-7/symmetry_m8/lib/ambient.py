#!/usr/bin/env python3
"""Exact ambient combinatorial helpers for the m8 symmetry/canonicalization package.

Everything here uses Python integers / fractions.Fraction only.
No floating point is used anywhere.
"""
from fractions import Fraction as F
from math import comb, factorial
from collections import defaultdict
import itertools

# ---------------------------------------------------------------- profiles
def comps_weak(total, length):
    """Weak compositions of total into length nonnegative parts."""
    if length == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for tail in comps_weak(total - v, length - 1):
            yield (v,) + tail

def comps_p1(total, length):
    """Compositions of total into length parts with first part >= 1."""
    if length == 1:
        yield (total,)
        return
    for p1 in range(1, total + 1):
        for tail in comps_weak(total - p1, length - 1):
            yield (p1,) + tail

def residual_universe(q, Jmin_fn):
    """Residual profile universe at depth q as padded tuples of length q-2."""
    out = set()
    for n in range(3, q - 1):
        J = Jmin_fn(q, n)
        if not J or J <= 2:
            continue
        L = J - 1
        pad = q - 2 - L
        for c in comps_p1(n, L):
            if c[0] == n:          # concentrated profile excluded
                continue
            out.add(tuple(c) + (0,) * pad)
    return out

def profile_core(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)

def conjugate_profile(p, n, L):
    """Ferrers/path conjugation between weak compositions of n-1 into L parts
    (alpha = (p_1-1,p_2,...,p_L)) and weak compositions of L-1 into n parts.
    Returns the conjugate profile p* of length n and sum L."""
    alpha = (p[0] - 1,) + tuple(p[1:L])
    assert len(alpha) == L and sum(alpha) == n - 1
    beta = [0] * n
    S = 0
    for i in range(L - 1):
        S += alpha[i]
        assert 0 <= S <= n - 1
        beta[S] += 1
    assert sum(beta) == L - 1
    return (beta[0] + 1,) + tuple(beta[1:])

def partitions_at_most(k, maxparts):
    """Number of integer partitions of k with at most maxparts parts."""
    if k == 0:
        return 1
    # dp[sum][parts_used<=maxparts]
    dp = [[0] * (maxparts + 1) for _ in range(k + 1)]
    dp[0][0] = 1
    # generating product over part sizes, largest part / parts count
    # use standard recurrence P(n,k)=P(n-1,k-1)+P(n-k,k)
    P = [[0] * (k + 1) for _ in range(k + 1)]
    for nn in range(k + 1):
        for kk in range(k + 1):
            if kk == 0:
                P[nn][kk] = 1 if nn == 0 else 0
            elif kk > nn:
                P[nn][kk] = P[nn][nn]
            else:
                P[nn][kk] = P[nn][kk - 1] + P[nn - kk][kk]
    return P[k][min(maxparts, k)]

# ---------------------------------------------------------------- stabilizers
def stabilizer_stats(profs):
    """Exact setwise coordinate-permutation stabilizer of a finite profile slice.

    Returns kernel order (permutations of coordinates with identical full column
    vectors, acting pointwise trivially on the set), effective order (valid
    permutations of distinct-column classes up to kernel), full order
    kernel*effective, and the list of non-identity effective permutations on
    coordinates (1-based dicts).
    """
    profs = list(profs)
    if not profs:
        return dict(L=0, m=0, kernel=1, eff=1, full=1, zero_cols=0,
                    eff_perms=[], nontriv_eff=0)
    L = len(profs[0])
    assert all(len(p) == L for p in profs)
    ps = sorted(profs)
    cols = [tuple(p[i] for p in ps) for i in range(L)]
    exact = defaultdict(list)
    for i, c in enumerate(cols):
        exact[c].append(i)
    kernel = 1
    for idxs in exact.values():
        kernel *= factorial(len(idxs))
    bysig = defaultdict(list)
    for c, idxs in exact.items():
        bysig[tuple(sorted(c))].append((c, idxs))
    sig_classes = list(bysig.values())

    def class_perms(group):
        ng = len(group)
        res = []
        for perm in itertools.permutations(range(ng)):
            if all(len(group[r][1]) == len(group[perm[r]][1]) for r in range(ng)):
                res.append(perm)
        return res

    choices = [class_perms(g) for g in sig_classes]
    valid = 0
    nontriv = []
    pset = set(profs)
    for combo in itertools.product(*choices):
        mp = {}
        for g, perm in zip(sig_classes, combo):
            for r, dst in enumerate(perm):
                for o, nw in zip(g[r][1], g[dst][1]):
                    mp[o] = nw
        newset = set()
        for p in profs:
            qv = [0] * L
            for o, nw in mp.items():
                qv[nw] = p[o]
            newset.add(tuple(qv))
        if newset == pset:
            valid += 1
            if any(mp[i] != i for i in range(L)):
                nontriv.append({str(i + 1): mp[i] + 1 for i in range(L) if mp[i] != i})
    return dict(L=L, m=len(profs), kernel=kernel, eff=valid,
                full=kernel * valid,
                zero_cols=sum(1 for c in cols if all(v == 0 for v in c)),
                eff_perms=nontriv, nontriv_eff=len(nontriv))

# ---------------------------------------------------------------- Farey cells
def bps(q):
    """Farey breakpoints with denominators <= q-1 (the cell-model order)."""
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))

def cell_list(q):
    B = bps(q)
    out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def cell_reflect(c):
    """alpha -> 1 - alpha on a cell (lam,mu,is_open)."""
    lam, mu, op = c
    return (1 - mu, 1 - lam, op)

def path_automorphism_facts(types):
    """For a path given by its ordered vertex type sequence, return
    (is_path_sequence_length, type_reversal_preserved)."""
    # ordered cells form a path; check reversal preserves type ordering
    k = len(types)
    preserved = all(types[i] == types[k - 1 - i] for i in range(k))
    return preserved

# ---------------------------------------------------------------- misc
def frac_pair(x):
    if isinstance(x, F):
        return [x.numerator, x.denominator]
    return [int(x), 1]

def Kfun(q, n):
    """Constant used by verify_certs for the depth-28 model."""
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n

def c_const(q, n, Lp):
    """Constant of the type-window model n(n-1)(q-1) - n Lp."""
    return F(n * (n - 1) * (q - 1) - n * Lp)

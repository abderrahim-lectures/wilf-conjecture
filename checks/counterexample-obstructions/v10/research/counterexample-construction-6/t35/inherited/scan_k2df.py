#!/usr/bin/env python3
"""
Independent exact analytic closure of the k=2 dominance-failing branch
(oriented at the sparse layer Delta = 2q + t, q >= 41) using the
order-3 coset covering bound instead of the order-3 cycle DP.

All arithmetic is exact Python int / fractions.Fraction.  No floating point.

Run:  python3 scan_k2df.py t [t ...]
"""
import sys, math
from fractions import Fraction
from collections import Counter

# ---------------------------------------------------------------------------
# exact admissibility criterion (value level) and its audit against the raw
# delta-bit definition
# ---------------------------------------------------------------------------
def admissible(q, a, b, c):
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    # eta = +1 cannot occur when a source has deficit q-1
    if c == s0 + 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def admissible_raw(q, a, b, c, selfpair=False):
    """Direct existential delta-bit definition of source-pair admissibility."""
    for da in (0, 1):
        if a == q - 1 and da != 0:
            continue
        for db in (0, 1):
            if selfpair and db != da:
                continue
            if b == q - 1 and db != 0:
                continue
            for dc in (0, 1):
                if c == q - 1 and dc != 0:
                    continue
                for eps in (0, 1):
                    if a + b - c - q != eps + dc - da - db:
                        continue
                    # region feasibility constraints used in the m7 derivation
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def audit_admissibility(qlist=(2, 3, 5, 8, 13, 21, 41)):
    cnt = 0
    for q in qlist:
        for a in range(0, q):
            for b in range(a, q):
                for c in range(0, q):
                    x = admissible(q, a, b, c)
                    y = admissible_raw(q, a, b, c)
                    assert x == y, (q, a, b, c, x, y)
                    cnt += 1
    return cnt

# ---------------------------------------------------------------------------
# exact pair counts for a positive deficit multiset lam = [q-A1,q-A2]+rest
# ---------------------------------------------------------------------------
def pair_counts(lam, q):
    """Return (h, Pany, Ppos, Zpos)."""
    h = len(lam)
    mult = Counter(lam)
    supp = sorted(mult)
    supp_set = set(supp)
    Pany = 0
    Ppos = 0
    occ_by_target = {c: 0 for c in supp}
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            s0 = a + b - q
            any_ok = False
            pos_ok = False
            for d in (-1, 0, 1):
                c = s0 + d
                if c < 0 or c > q - 1:
                    continue
                if d == 1 and (a == q - 1 or b == q - 1):
                    continue
                if c == 0:
                    any_ok = True
                elif c in supp_set:
                    any_ok = True
                    pos_ok = True
                    occ_by_target[c] += occ
            if any_ok:
                Pany += occ
            if pos_ok:
                Ppos += occ
    Zpos = sum(min(mult[c], occ_by_target[c]) for c in supp)
    return h, Pany, Ppos, Zpos

# ---------------------------------------------------------------------------
# exact minimum over integer m >= max(20,h+1) of the refined B4 bound
#   f(m) = m*Delta - min(pa, pp+m-1-h, m-1-h+min(pm,zpm)) * (q+Delta)
# ---------------------------------------------------------------------------
def min_f_refined(q, t, h, pa, pp, zp):
    """Exact minimum over integer m >= max(20,h+1) of the refined B4 bound
       f(m) = m*Delta - min(pa, pp+m-1-h, (m-1-h)+zp) * (q+Delta).
       (The fourth bound (m-1-h)+pos_mult is >= the zp bound.)"""
    Delta = 2 * q + t
    m0 = max(20, h + 1)
    cmin = min(pp, zp)
    # B4 = min(pa, (m-1-h) + min(pp,zp)) increases with slope 1 until it
    # reaches pa at m* = pa - cmin + h + 1.  f has slope -q below m*
    # (when the linear term is active) and slope +Delta above m*.
    mstar = pa - cmin + h + 1
    cands = {m0}
    for m in (mstar - 1, mstar, mstar + 1):
        if m >= m0:
            cands.add(m)
    best = None
    bestm = None
    for m in sorted(cands):
        B4 = min(pa, pp + m - 1 - h, (m - 1 - h) + zp)
        val = m * Delta - B4 * (q + Delta)
        if best is None or val < best:
            best, bestm = val, m
    mtail = max(m0, mstar, 1)
    B4tail = min(pa, pp + mtail - 1 - h, (mtail - 1 - h) + zp)
    assert B4tail == pa, (q, t, h, pa, pp, zp, mtail, B4tail)
    for m in range(m0, min(mtail + 50, m0 + 400) + 1):
        B4 = min(pa, pp + m - 1 - h, (m - 1 - h) + zp)
        val = m * Delta - B4 * (q + Delta)
        assert val >= best, (q, t, h, pa, pp, zp, m, val, best)
    return best, bestm

# ---------------------------------------------------------------------------
# partition counting helpers (exact)
# ---------------------------------------------------------------------------
def p_le(n, maxp, memo={}):
    if n == 0:
        return 1
    if n < 0 or maxp <= 0:
        return 0
    key = (n, min(maxp, n))
    if key in memo:
        return memo[key]
    # recurrence p(n, <=k) = p(n, <=k-1) + p(n-k, <=k)
    val = p_le(n, maxp - 1) + p_le(n - maxp, maxp)
    memo[key] = val
    return val

def count_parts_ge(n, maxp, T):
    """number of partitions of n with parts <= maxp and max part >= T"""
    if n == 0:
        return 0  # empty partition has max part 0
    maxp = min(maxp, n)
    if T <= 1:
        return p_le(n, maxp)
    if T > maxp:
        return 0
    return p_le(n, maxp) - p_le(n, min(maxp, T - 1))

def partitions(n, maxp, min_first=1):
    """non-increasing partitions of n with parts <= maxp; optional lower bound
       on the largest part (min_first)."""
    if n == 0:
        if min_first <= 1:
            yield []
        return
    if maxp > n:
        maxp = n
    lo = min_first
    for first in range(maxp, lo - 1, -1):
        for rest in partitions(n - first, first, 1):
            yield [first] + rest

# ---------------------------------------------------------------------------
# analytic helpers
# ---------------------------------------------------------------------------
def A1kill_of(t):
    """smallest A1 >= 2 with floor(9 + 2(t+5)/(A1-1)) <= 13 exactly"""
    for A1 in range(2, 10000):
        if (9 * (A1 - 1) + 2 * (t + 5)) // (A1 - 1) <= 13:
            return A1
    raise AssertionError

def check_k1(t, qmax=2000):
    # dominance fails: A1 >= Amin = floor((q-3)/4)+1
    for q in range(41, qmax):
        Delta = 2 * q + t
        Amin = (q - 3) // 4 + 1
        lhs = 1 + Fraction(Delta - q + Amin, Amin - 1)
        rhs = Fraction(20 * Delta, q + Delta)
        assert lhs <= rhs, (t, q)
    q0 = Fraction(qmax)
    # tail q >= qmax: D <= 1 + (5q+4t+1)/(q-7) <= 40/3 <= 20 Delta/(q+Delta)
    assert 1 + Fraction(5 * q0 + 4 * t + 1, q0 - 7) <= Fraction(40, 3), t
    assert Fraction(20 * (2 * q0 + t), 3 * q0 + t) >= Fraction(40, 3), t
    # dominance holds: Delta >= q
    assert 2 * 41 + t >= 41
    return True

def ub_prune(t, A1, A2, R):
    """rigorous upper bound on P_any for k=2 dominance-failing"""
    if A1 == 1:
        if A2 == 1:
            return 3 + 2 * R
        return 3 + R + R // (A2 - 1)
    if A1 == A2:
        return 3 + 2 * (R // (A1 - 1))
    return 3 + R // (A1 - 1) + R // (A2 - 1)

# ---------------------------------------------------------------------------
# main k=2 dominance-failing scan
# ---------------------------------------------------------------------------
def scan_k2df(t, verbose=True):
    """Returns a dict of exact counts and the (hopefully empty) survivor list.

    Strategy:
      * A1 >= A1kill(t): P_any <= 13  =>  W >= q + 7t > 0 for all m >= 20.
      * A1 < A1kill(t), q >= q_closure: every possible (A1,A2,rest) shape
        satisfies the order-3 closure hypotheses at q, hence by the coset
        covering bound D <= 2m/3 - 1 and W >= mt/3 + 3q + t + rho > 0.
      * 41 <= q < q_closure: enumerate only closure-failing shapes;
        those with ub < 14 are killed by P_any <= 13; the rest are checked
        by the exact refined B4 bound min over m >= max(20,h+1).
    """
    A1kill = A1kill_of(t)
    A1max = A1kill - 1
    assert all((9 * (A1 - 1) + 2 * (t + 5)) // (A1 - 1) <= 13
               for A1 in range(A1kill, 5000)), t
    # tail A1 -> infinity: 9 + 0 < 13 (strict)
    assert 9 + Fraction(2 * (t + 5), 4999) < 13

    Amax_max = 2 * A1max + 2
    Rmax = t + A1max + Amax_max
    q_closure = max(41, A1max + Amax_max + Rmax + 2, 2 * A1max + Rmax + 2)
    # check that at q_closure every shape with A1 <= A1max, A2 <= 2A1+2,
    # M <= R has both closure inequalities
    assert q_closure - A1max - Amax_max - 1 > Rmax
    assert q_closure - 2 * A1max - 1 > Rmax

    stats = dict(t=t, A1kill=A1kill, A1max=A1max, Rmax=Rmax,
                 q_closure=q_closure,
                 total_shapes=0, ub_pruned=0, closure_holding=0,
                 checked=0, killed=0, maxpa=0, minf=None, survivors=[])
    # enumerate q < q_closure
    for q in range(41, q_closure):
        Delta = 2 * q + t
        qAmax = (q + 1) // 2
        maxrest = (q - 2) // 2
        for A1 in range(1, A1kill):
            for A2 in range(A1, min(2 * A1 + 2, qAmax) + 1):
                R = t + A1 + A2
                n_all = p_le(R, maxrest)
                if n_all == 0:
                    continue
                Tfail = min(q - A1 - A2 - 1, q - 2 * A1 - 1)
                n_fail = count_parts_ge(R, maxrest, max(1, Tfail))
                stats['total_shapes'] += n_all
                stats['closure_holding'] += n_all - n_fail
                if n_fail == 0:
                    continue
                ub = ub_prune(t, A1, A2, R)
                if ub < 14:
                    stats['ub_pruned'] += n_fail
                    continue
                # enumerate the closure-failing partitions exactly
                got = 0
                for rest in partitions(R, maxrest, max(1, Tfail)):
                    got += 1
                    lam = [q - A1, q - A2] + rest
                    h, pa, pp, zp = pair_counts(lam, q)
                    stats['checked'] += 1
                    stats['maxpa'] = max(stats['maxpa'], pa)
                    if pa > ub:
                        raise AssertionError(("ub violated", t, q, A1, A2, rest, pa, ub))
                    M = rest[0] if rest else 0
                    closure = (q - A1 - A2 - 1 > M and q - 2 * A1 - 1 > M)
                    if closure:
                        # should not happen (we enumerated closure-failing)
                        raise AssertionError(("closure in fail set", t, q, A1, A2, rest))
                    mn, marg = min_f_refined(q, t, h, pa, pp, zp)
                    if stats['minf'] is None or mn < stats['minf']:
                        stats['minf'] = mn
                    if mn < 0:
                        stats['survivors'].append((q, A1, A2, tuple(rest),
                                                   h, pa, pp, zp, mn, marg))
                    else:
                        stats['killed'] += 1
                assert got == n_fail, (t, q, A1, A2, got, n_fail)
    if verbose:
        print(f"t={t}: A1kill={A1kill} q_closure={q_closure} "
              f"total_k2df_shapes={stats['total_shapes']} "
              f"closure_holding={stats['closure_holding']} "
              f"closure_failing={stats['total_shapes']-stats['closure_holding']} "
              f"ub_pruned={stats['ub_pruned']} checked={stats['checked']} "
              f"B4_killed={stats['killed']} survivors={len(stats['survivors'])} "
              f"maxpa_checked={stats['maxpa']} min_B4_bound={stats['minf']}")
    return stats

def main():
    cnt = audit_admissibility()
    print(f"admissibility criterion audited against raw delta-bit definition: {cnt} triples OK")
    ts = [int(x) for x in sys.argv[1:]] or [27, 28, 29]
    for t in ts:
        check_k1(t)
        st = scan_k2df(t)
        if st['survivors']:
            for s in st['survivors'][:20]:
                print("SURVIVOR", s)

if __name__ == '__main__':
    main()

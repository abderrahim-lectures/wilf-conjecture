#!/usr/bin/env python3
"""Exact analytic branch verification for sparse layers Delta = 2q + t, q >= 41.

Generalizes Section 2 of .ultramath/smxxj5jxq/m7/verify.py to t >= 18,
including the new small-q k=4 and k=5 branches and dominance-holding k>=3.
All arithmetic is Python int / fractions.Fraction.
"""
import os, sys, math, time
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'baseline'))
from classify_t8 import partitions, pair_counts

def A1kill_of(t):
    for A1 in range(2, 10000):
        if math.floor(9 + Fraction(2 * (t + 5), A1 - 1)) <= 13:
            return A1
    raise AssertionError

def min_f_over_m(q, t, h, pa, pp):
    """Exact minimum over integer m >= max(20,h+1) of
       f(m) = m*Delta - min(pa, pp+m-1-h)*(q+Delta), Delta=2q+t.
       f is piecewise linear in m with slope -q for m < mb=pa-pp+h+1
       and slope +Delta > 0 for m > mb, so the minimum is at m0 or near mb.
       Returns (min_value, argmin_m, B3_at_argmin)."""
    Delta = 2 * q + t
    m0 = max(20, h + 1)
    mb = pa - pp + h + 1
    cand = {m0}
    for m in (mb - 1, mb, mb + 1):
        if m >= m0:
            cand.add(m)
    best = None
    for m in sorted(cand):
        B3 = min(pa, pp + m - 1 - h)
        val = m * Delta - B3 * (q + Delta)
        if best is None or val < best[0]:
            best = (val, m, B3)
    return best

# ---------------------------------------------------------------------------
# k = 1 branches
# ---------------------------------------------------------------------------
def check_k1(t, qmax=2000):
    # dominance fails: A1 >= Amin = floor((q-3)/4)+1
    for q in range(41, qmax):
        Delta = 2 * q + t
        Amin = (q - 3) // 4 + 1
        assert 1 + Fraction(Delta - q + Amin, Amin - 1) <= Fraction(20 * Delta, q + Delta), (t, q)
    q0 = Fraction(qmax)
    assert 1 + Fraction(5 * q0 + 4 * t + 1, q0 - 7) <= Fraction(40, 3), t
    assert Fraction(20 * (2 * q0 + t), 3 * q0 + t) >= Fraction(40, 3), t
    # dominance holds: Delta >= q
    assert 2 * 41 + t >= 41
    # margin D <= m/2 - 1 < m Delta/(q+Delta): m/2 <= m Delta/(q+Delta) iff Delta>=q
    return True

# ---------------------------------------------------------------------------
# k >= 2 dominance holds
# ---------------------------------------------------------------------------
def b3_bound_ok(t, A1, A2, mu):
    """Exact q-independent check that lambda=(q-A1,q-A2)+mu is killed by B3
       for all q >= 41 and all m >= max(20,h+1).  Also checks pair counts are
       constant at q=41,42,50,100,1000."""
    q = 41
    lam = [q - A1, q - A2] + list(mu)
    h, pa, pp = pair_counts(lam, q)
    for qq in (42, 50, 100, 1000):
        if pair_counts([qq - A1, qq - A2] + list(mu), qq) != (h, pa, pp):
            return False, ('qconst', qq, h, pa, pp)
    # check f>0 for all integer m >= max(20,h+1); f linear in q.
    for m in range(max(20, h + 1), 300):
        B3 = min(pa, pp + m - 1 - h)
        a = 2 * m - 3 * B3       # coefficient of q in f(m,q)
        b = t * (m - B3)         # constant in f(m,q)
        if a < 0:
            return False, (h, pa, pp, m, 'neg slope')
        if a * 41 + b <= 0:
            return False, (h, pa, pp, m, a * 41 + b)
    assert pp + 299 - h >= pa, (pp, h, pa)
    a = 2 * 300 - 3 * pa
    b = t * (300 - pa)
    if not (a > 0 and a * 41 + b > 0):
        return False, ('tail', h, pa, pp)
    return True, (h, pa, pp)

def dh_k2_exceptions(t):
    exceptions = []
    failures = []
    # A1 = 1, A2 >= 5 (A2 <= (q+1)/2; q=41 gives A2<=21; larger A2 only at larger q)
    for A2 in range(5, 400):
        tb = (1 + A2 + t) // (A2 - 1)
        if tb < 4:
            continue
        R = t + 1 + A2
        for mu in partitions(R):
            # k=2 validity at q=41 requires max part <= 19; for larger q
            # the q-range where a part is valid is handled by qconst check
            if len([x for x in mu if x >= A2 - 1]) < 4:
                continue
            ok, info = b3_bound_ok(t, 1, A2, mu)
            if ok:
                exceptions.append((1, A2, mu, info))
            else:
                failures.append((1, A2, mu, info))
    dh_exc = []
    for A1 in range(2, 400):
        A2 = 2 * A1 + 3
        tb = (A1 + A2 + t) // (A2 - 1)
        if tb <= 3:
            continue
        # (prior t<=26 sanity bound tb<=5 removed for t>=27: tb=6 occurs at t=27,A1=2)
        for A2p in range(A2, A1 + t + 5):
            tbp = (A1 + A2p + t) // (A2p - 1)
            if tbp <= 3:
                break
            R = A1 + A2p + t
            for mu in partitions(R):
                if len([x for x in mu if x >= A2p - 1]) < 4:
                    continue
                ok, info = b3_bound_ok(t, A1, A2p, mu)
                if ok:
                    dh_exc.append((A1, A2p, mu, info))
                else:
                    failures.append((A1, A2p, mu, info))
    return exceptions, dh_exc, failures

def check_dh_k345(t):
    """For k=3,4,5 dominance-holding, verify |T| <= 3 for all q >= 41
       analytically via the derived q-bounds (valid for t <= 25, 38, 49)."""
    # k=3: |T|>=4 => q <= 2t-11; require 2t-11 < 41
    assert 2 * t - 11 < 41, t
    # k=4: |T|>=4 => q <= t+2; require t+2 < 41
    assert t + 2 < 41, t
    # k=5: |T|>=4 => 1.25 q <= t+1.25 => q <= (4t+5)/5; require <41
    assert Fraction(4 * t + 5, 5) < 41, t
    return True

# ---------------------------------------------------------------------------
# k = 2 dominance failing, A1 >= A1kill
# ---------------------------------------------------------------------------
def check_k2_df_analytic(t):
    A1kill = A1kill_of(t)
    for A1 in range(A1kill, 5000):
        assert math.floor(9 + Fraction(2 * (t + 5), A1 - 1)) <= 13, (t, A1)
    # tail A1 >= 5000: bound -> 9 + 2(t+5)/(A1-1) <= 9 + 2(t+5)/4999 < 10
    assert 9 + Fraction(2 * (t + 5), 4999) < 13
    return A1kill

# ---------------------------------------------------------------------------
# k = 3 exact enumeration
# ---------------------------------------------------------------------------
def check_k3(t):
    maxp = 0
    for A1 in range(2, 500):
        RA = Fraction(3 * A1) + t + Fraction(5, 2) - Fraction(41, 2)
        RB = A1 + t + 1
        R = min(RA, RB)
        if R < 0:
            continue
        maxp = max(maxp, 6 + 3 * math.floor(R / (A1 - 1)))
    cnt = 0
    maxpa = 0
    if maxp > 13:
        # exact enumeration range: q <= 2t+11, A1 <= (t+4)//2
        for q in range(41, 2 * t + 12):
            for A1 in range(2, (t + 4) // 2 + 2):
                RA = Fraction(3 * A1) + t + Fraction(5, 2) - Fraction(q, 2)
                RB = A1 + t + 1
                Rmax = min(RA, RB)
                if Rmax < 0:
                    continue
                if 6 + 3 * math.floor(Rmax / (A1 - 1)) <= 13:
                    continue
                for A2 in range(A1, 2 * A1 + 3):
                    for A3 in range(A2, (q + 1) // 2 + 1):
                        R = A1 + A2 + A3 - q + t
                        if R < 0:
                            continue
                        if 6 + 3 * math.floor(R / (A1 - 1)) <= 13:
                            continue
                        maxrest = (q - 2) // 2
                        for rest in partitions(R, maxrest):
                            lam = [q - A1, q - A2, q - A3] + list(rest)
                            h, pa, pp = pair_counts(lam, q)
                            cnt += 1
                            if pa > maxpa:
                                maxpa = pa
                            assert pa <= 13, (t, q, A1, A2, A3, tuple(rest), pa)
    else:
        assert maxp <= 13
    return maxp, cnt, maxpa

# ---------------------------------------------------------------------------
# k = 4 exact small-q boundary
# ---------------------------------------------------------------------------
def check_k4(t, collect_survivors=False):
    """For q >= 2t+6 no cross pair -> P_any <= 10 -> killed.
       For 41 <= q <= 2t+5 enumerate all dominance-failing (A2<=2A1+2)
       tuples with A1-1 <= R (otherwise no cross pair) and all rest partitions."""
    ncase = 0
    survivors = []
    maxpa = 0
    for q in range(41, 2 * t + 6):
        Amax = (q + 1) // 2
        maxrest = (q - 2) // 2
        for A1 in range(1, Amax + 1):
            for A2 in range(A1, min(2 * A1 + 2, Amax) + 1):
                for A3 in range(A2, Amax + 1):
                    for A4 in range(A3, Amax + 1):
                        R = -2 * q + t + A1 + A2 + A3 + A4
                        if R < 0 or R > t + 2:
                            continue
                        if A1 - 1 > R:
                            continue  # no cross pair, P_any <= 10 <= 13
                        ncase += 1
                        for mu in partitions(R, maxrest):
                            lam = [q - A1, q - A2, q - A3, q - A4] + list(mu)
                            h, pa, pp = pair_counts(lam, q)
                            if pa > maxpa:
                                maxpa = pa
                            if pa <= 13:
                                continue
                            mn, marg, B3 = min_f_over_m(q, t, h, pa, pp)
                            if mn < 0:
                                survivors.append((q, (A1, A2, A3, A4), tuple(mu), (h, pa, pp), (mn, marg, B3)))
                            elif collect_survivors:
                                pass
    return ncase, maxpa, survivors

# ---------------------------------------------------------------------------
# k = 5 exact small-q branch
# ---------------------------------------------------------------------------
def check_k5(t):
    from itertools import combinations_with_replacement
    ncase = 0
    survivors = []
    maxpa = 0
    for q in range(41, 2 * t + 6):
        Amax = (q + 1) // 2
        maxrest = (q - 2) // 2
        for A in combinations_with_replacement(range(1, Amax + 1), 5):
            A1, A2 = A[0], A[1]
            if A2 > 2 * A1 + 2:
                continue  # dominance holds -> |T|<=3, killed analytically
            R = 2 * q + t - 5 * q + sum(A)
            if R < 0 or R > t + 2:
                continue
            for mu in partitions(R, maxrest):
                ncase += 1
                lam = [q - a for a in A] + list(mu)
                h, pa, pp = pair_counts(lam, q)
                if pa > maxpa:
                    maxpa = pa
                if pa <= 13:
                    continue
                mn, marg, B3 = min_f_over_m(q, t, h, pa, pp)
                if mn < 0:
                    survivors.append((q, A, tuple(mu), (h, pa, pp), (mn, marg, B3)))
    return ncase, maxpa, survivors

# ---------------------------------------------------------------------------
# k >= 6 impossible
# ---------------------------------------------------------------------------
def check_kge6(t):
    # 6(q-1)/2 = 3(q-1) <= 2q+t  =>  q <= t+3
    assert t + 3 < 41, t
    return True

def all_branches(t, verbose=True):
    t0 = time.time()
    check_k1(t)
    A1kill = check_k2_df_analytic(t)
    exc1, exc2, dh_fail = dh_k2_exceptions(t)
    check_dh_k345(t)
    maxp3, cnt3, maxpa3 = check_k3(t)
    cnt4, maxpa4, surv4 = check_k4(t)
    cnt5, maxpa5, surv5 = check_k5(t)
    check_kge6(t)
    if verbose:
        print(f"t={t}: A1kill={A1kill}, dh exceptions A1=1:{len(exc1)} A1>=2:{len(exc2)} failures:{len(dh_fail)}")
        if dh_fail:
            print("  dh failures sample:", dh_fail[:10])
        print(f"  k3: maxp={maxp3} exact={cnt3} maxPany={maxpa3}")
        print(f"  k4: boundary_cases={cnt4} maxPany={maxpa4} survivors={len(surv4)}")
        print(f"  k5: cases={cnt5} maxPany={maxpa5} survivors={len(surv5)}")
        if surv4:
            print("  k4 survivors:", surv4[:10])
        if surv5:
            print("  k5 survivors:", surv5[:10])
        print(f"  time={time.time()-t0:.1f}s")
    return dict(A1kill=A1kill, exc1=exc1, exc2=exc2, dh_fail=dh_fail, k3=(maxp3, cnt3, maxpa3),
                k4=(cnt4, maxpa4, surv4), k5=(cnt5, maxpa5, surv5))

if __name__ == '__main__':
    for t in map(int, sys.argv[1:]):
        all_branches(t)

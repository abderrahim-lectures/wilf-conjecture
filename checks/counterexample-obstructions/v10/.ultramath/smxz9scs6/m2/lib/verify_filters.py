#!/usr/bin/env python3
"""Exact validation of the new q=9 p_q=1 pre-SAT filters.

Checks:
 1. region_caps_split counts against direct enumeration of all unordered
    pairs and target regions for 3<=m<=24, all rho.
 2. Target-region classification of LL/LH/HH/carry cases against the direct
    definition t=(r+s) mod m for 3<=m<=18, all rho, all pairs.
 3. kappa case split (pairbound) against the direct definition for
    3<=m<=40, all rho, all pairs.
 4. Exhaustive enumeration of *all* valid q=9 level vectors for m=4,5,6
    and all rho (brute force over 1..9 with carry-form Kunz inequalities,
    domains and l_{r*}=9).  For every p_q=1 vector:
      - kdc.kdc_kill is False;
      - kdc.level_sizes_from_lam equals level_sizes_from_levels;
      - the actual H-level allocation h satisfies allocation_ok and
        Pcaps(h) >= alpha_q (so sat_alloc.get_allocations contains h);
      - actual counts of potential level-9 pairs targeting L/H are <=
        the region_pair_bounds(n,h,caps);
      - actual total potential pairs <= pairbound.compute_bounds(n,m)[rho];
 5. Single-selector allocation encoding accepts actual semigroups: for
    a deterministic sample of actual m<=6 p_q=1 vectors, build the
    allocation-refined CNF and solve with cadical195; must be SAT.
All arithmetic exact integers.
"""
import sys, os, json, itertools, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairbound as pb
import kdc
import regionbound as rb
import sat_alloc as sa
import sat_realise as sr
from pysat.solvers import Solver


def check_caps():
    for m in range(3, 25):
        for rho in range(0, m - 1):
            rstar = m - 1 - rho
            c = rb.region_caps_split(m, rho)
            # direct count by region for LL, LH, HH pairs
            LL_lo = LL_mid = LL_diag = LL_wrap = 0
            for r in range(1, rstar + 1):
                for s in range(r, rstar + 1):
                    sm = r + s
                    if sm <= rstar: LL_lo += 1
                    elif sm < m: LL_mid += 1
                    elif sm == m: LL_diag += 1
                    else: LL_wrap += 1
            assert (c['LL_lo'], c['LL_hi_mid'], c['LL_diag'], c['LL_hi_wrap']) == (LL_lo, LL_mid, LL_diag, LL_wrap)
            LH_mid = LH_diag = LH_wrap = 0
            T = 2 * rho + 2 - m
            HH10_H = HH10_L = HH10_0 = HH_high = 0
            for r in range(1, m):
                for s in range(r, m):
                    epsr = 1 if r > rstar else 0
                    epss = 1 if s > rstar else 0
                    if epsr != epss:  # LH
                        sm = r + s
                        if sm < m: LH_mid += 1
                        elif sm == m: LH_diag += 1
                        else: LH_wrap += 1
                    elif epsr and epss:  # HH
                        a = r - rstar; b = s - rstar
                        # class by carry rules directly
                        if a + b <= rho + 1:
                            if a + b < T: HH10_H += 1
                            elif a + b == T: HH10_0 += 1
                            else: HH10_L += 1
                        else:
                            HH_high += 1
            assert (c['LH_mid'], c['LH_diag'], c['LH_wrap']) == (LH_mid, LH_diag, LH_wrap)
            assert (c['HH10_H'], c['HH10_L'], c['HH10_0'], c['HH_high']) == (HH10_H, HH10_L, HH10_0, HH_high)
            assert c['HH10_H'] + c['HH10_L'] + c['HH10_0'] == c['HH_low']
            A_lo, A_hi, B_lo, B_hi = pb.region_caps(rstar, rho)
            assert c['LL_lo'] == A_lo and c['LL_hi'] == A_hi
            assert c['HH_low'] == B_lo and c['HH_high'] == B_hi
    print("PASS C1: region_caps_split exact for 3<=m<=24, all rho")


def check_target_regions():
    # Directly verify the target-region statements for every pair and m<=18
    for m in range(3, 19):
        for rho in range(0, m - 1):
            rstar = m - 1 - rho
            eps = [0] * m
            for r in range(1, m):
                eps[r] = 1 if r > rstar else 0
            for r in range(1, m):
                for s in range(r, m):
                    t = (r + s) % m
                    if t == 0:
                        continue
                    kap = sr.kappa(r, s, eps)
                    er, es, et = eps[r], eps[s], eps[t]
                    if er == 0 and es == 0:  # LL
                        if r + s <= rstar:
                            assert kap == 0 and t <= rstar
                        else:
                            assert kap == 1
                            if r + s < m:
                                assert t > rstar  # H
                            elif r + s > m:
                                assert t <= rstar  # L
                            else:
                                assert t == 0
                    elif er != es:  # LH
                        assert kap == 0
                        if r + s < m:
                            assert t > rstar
                        elif r + s > m:
                            assert t <= rstar
                        else:
                            assert t == 0
                    else:  # HH
                        a = r - rstar; b = s - rstar
                        if a + b <= rho + 1:
                            assert kap == -1
                            T = 2 * rho + 2 - m
                            if a + b < T: assert t > rstar
                            elif a + b > T: assert t <= rstar
                        else:
                            assert kap == 0 and t > rstar
    print("PASS C2: target-region classification exact for 3<=m<=18, all rho,pairs")


def check_kappa():
    for m in range(3, 41):
        for rho in range(0, m - 1):
            rstar = m - 1 - rho
            eps = [0] * m
            for r in range(1, m):
                eps[r] = 1 if r > rstar else 0
            for r in range(1, m):
                for s in range(r, m):
                    t = (r + s) % m
                    if t == 0: continue
                    d = (1 if r + s >= m else 0) + eps[t] - eps[r] - eps[s]
                    assert sr.kappa(r, s, eps) == d
                    if eps[r] == 0 and eps[s] == 0:
                        exp = 1 if r + s > rstar else 0
                    elif eps[r] != eps[s]:
                        exp = 0
                    else:
                        a = r - rstar; b = s - rstar
                        exp = -1 if a + b <= rho + 1 else 0
                    assert d == exp, (m, rho, r, s, d, exp)
    print("PASS C3: kappa case split exact for 3<=m<=40, all rho,pairs")


def enumerate_actual_m6():
    """Return list of (m,rho,lev tuple) valid q=9 level vectors m=4..6."""
    out = []
    q = 9
    for m in (4, 5, 6):
        for rho in range(0, m - 1):
            rstar = m - 1 - rho
            eps = [0] * m
            for r in range(1, m):
                eps[r] = 1 if r > rstar else 0
            # brute force levels 1..9 for r=1..m-1 with domains
            dom = []
            for r in range(1, m):
                vals = list(range(1 + eps[r], q + 1))
                if r == rstar:
                    vals = [q]
                dom.append(vals)
            for vals in itertools.product(*dom):
                L = [0] + list(vals)
                ok = True
                for i in range(1, m):
                    if not ok: break
                    for j in range(i, m):
                        t = (i + j) % m
                        if t == 0: continue
                        kap = eps[t] + (1 if i + j >= m else 0) - eps[i] - eps[j]
                        if L[t] > L[i] + L[j] + kap:
                            ok = False; break
                if ok:
                    out.append((m, rho, tuple(vals)))
    return out


def prim_by_level(m, q, rho, lv):
    rstar = m - 1 - rho
    eps = [0] * m
    for r in range(1, m):
        eps[r] = 1 if r > rstar else 0
    L = [0] + list(lv)
    prim = Counter()
    for t in range(1, m):
        dec = False
        for r in range(1, m):
            for s in range(r, m):
                if (r + s) % m != t: continue
                if L[t] == L[r] + L[s] + sr.kappa(r, s, eps):
                    dec = True; break
            if dec: break
        if not dec:
            prim[L[t]] += 1
    return prim


def check_actual():
    vecs = enumerate_actual_m6()
    print(f"enumerated valid q=9 level vectors m=4..6: {len(vecs)}")
    cnt_pq1 = 0
    positive = []
    for (m, rho, lv) in vecs:
        q = 9
        prim = prim_by_level(m, q, rho, lv)
        # level counts
        lm = Counter(lv)
        # kdc no false kill
        Slev = kdc.level_sizes_from_levels(lv, q)
        lam = Counter(q - x for x in lv if q - x > 0)
        Slam = kdc.level_sizes_from_lam(dict(lam), q)
        assert Slev == Slam
        assert not kdc.kdc_kill(Slev, q, m, rho), ('kdc false kill', m, rho, lv)
        if prim.get(q, 0) != 1:
            continue
        cnt_pq1 += 1
        # formal hit parameters computed from this actual vector
        n9 = lm[q]; aq = n9 - 1
        h_actual = Counter(lv[r - 1] for r in range(m - 1 - rho + 1, m))
        n_dict = {u: lm.get(u, 0) for u in range(1, 10)}
        # p_q=1 and n=1+sum prim below q? n in hit = sum p_j j<q
        n_hit = 1 + sum(v for j, v in prim.items() if j < q)
        # actual level counts must satisfy m=h+aq+2
        hlen = m - 1 - n9
        assert m == hlen + aq + 2, (m, rho, lv, lm, prim)
        caps = rb.region_caps_split(m, rho)
        # allocation_ok and get_allocations contain actual h
        hd = {u: h_actual.get(u, 0) for u in range(1, 10)}
        assert rb.allocation_ok(n_dict, hd, caps, n9), ('allocation_ok false kill', m, rho, lv)
        allocs = sa.get_allocations(n_dict, m, rho, aq, caps=caps)
        assert hd in allocs, ('actual allocation missing', m, rho, lv, hd)
        # actual region pair counts bounded by region_pair_bounds
        rstar = m - 1 - rho
        eps = [0] * m
        for r in range(1, m):
            eps[r] = 1 if r > rstar else 0
        PL = PH = 0; Ptot = 0
        for r in range(1, m):
            for s in range(r, m):
                t = (r + s) % m
                if t == 0: continue
                if lv[r - 1] + lv[s - 1] + sr.kappa(r, s, eps) == q:
                    Ptot += 1
                    if t <= rstar: PL += 1
                    else: PH += 1
        ubL, ubH = rb.region_pair_bounds(n_dict, hd, caps, n9)
        assert PL <= ubL and PH <= ubH, ('region bound fail', m, rho, lv, PL, PH, ubL, ubH)
        # old pair bound holds
        bnd = pb.compute_bounds(n_dict, m, capped=True)
        assert Ptot <= bnd[rho], ('old bound fail', m, rho, lv, Ptot, bnd[rho])
        if len(positive) < 30:
            positive.append((m, rho, lv, n_dict, hd, aq, n_hit, lm))
    print(f"PASS C4: actual q=9 p_q=1 vectors m<=6: {cnt_pq1} checked; KDC/allocation/region/pair bounds all valid")
    # Single-selector encoding acceptance on positive controls
    tested = 0
    for (m, rho, lv, n_dict, hd, aq, n_hit, lm) in positive:
        slack = 100  # use unstrengthened exact CNF with allocation selectors
        allocs = sa.get_allocations(n_dict, m, rho, aq)
        assert allocs
        # Build exact CNF restricted to actual hit n_hit and solve with cadical
        res, info = sa.solve_call_single(m, 9, rho, lm, n_hit, 1, aq, slack, allocs,
                                         solver_name='cadical195', slack_max=0)
        assert res == 'sat_model', ('single-selector rejects actual semigroup', m, rho, lv, res)
        tested += 1
    print(f"PASS C5: single-selector allocation CNF accepts {tested} actual q=9 p_q=1 semigroups")


def main():
    t0 = time.time()
    check_caps()
    check_target_regions()
    check_kappa()
    check_actual()
    print(f"ALL FILTER VALIDATIONS PASSED ({time.time()-t0:.1f}s)")


if __name__ == '__main__':
    main()

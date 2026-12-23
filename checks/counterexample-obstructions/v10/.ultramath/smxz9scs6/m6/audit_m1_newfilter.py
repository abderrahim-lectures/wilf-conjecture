#!/usr/bin/env python3
"""Independent soundness audit of m1's new Delta=43 primitive-pair capacity
+ reflection filter on ALL actual q=9 p_q=1 Kunz vectors m=4..8 and on the
nine saved actual Delta=41 semigroups.

All arithmetic is exact Python integer arithmetic. No floating point.
"""
import os, sys, time, itertools, json
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M1 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm1', 'scripts')
sys.path.insert(0, M1)
sys.path.insert(0, HERE)
import audit_actual_filters as AAF
import primcap_lib as m1pc
import primcap_split_lib as m1pcs
import refl_lib as m1refl


def prod(x, y):
    return x * y if x > 0 and y > 0 else 0


def rep(x):
    return x * (x + 1) // 2 if x > 0 else 0


def pair_feasible_cnt(cnt, T, fixed):
    total = sum(cnt.values())
    if fixed:
        if total % 2 != 1:
            return False
        choices = [v for v, c in cnt.items() if c > 0 and 2 * v >= T]
    else:
        if total % 2 != 0:
            return False
        choices = [None]
    for fv in choices:
        arr = []
        ok = True
        for v in sorted(cnt):
            c = cnt[v] - (1 if fv is not None and v == fv else 0)
            if c < 0:
                ok = False; break
            arr.extend([v] * c)
        if not ok:
            continue
        arr.sort()
        k = len(arr) // 2
        if all(arr[i] + arr[2 * k - 1 - i] >= T for i in range(k)):
            return True
    return False


def analyze_actual(lev, m, rho):
    rstar, eps = AAF.rho_eps(m, rho)
    # primitives by level and decomposition counts by level/region
    prim = Counter()
    dec_by_level = Counter()
    dec_by_level_region = Counter()  # (level, 'L'/'H')
    for t in range(1, m):
        dec = False
        for r in range(1, m):
            for s in range(r, m):
                if (r + s) % m != t:
                    continue
                if lev[t] == lev[r] + lev[s] + AAF.kappa(r, s, eps, m):
                    dec = True
                    break
            if dec:
                break
        if dec:
            dec_by_level[lev[t]] += 1
            dec_by_level_region[(lev[t], 'L' if t <= rstar else 'H')] += 1
        else:
            prim[lev[t]] += 1
    return prim, dec_by_level, dec_by_level_region


def actual_pair_counts(lev, m, rho):
    rstar, eps = AAF.rho_eps(m, rho)
    P = Counter(); PL = Counter(); PH = Counter()
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            w = lev[r] + lev[s] + AAF.kappa(r, s, eps, m)
            P[w] += 1
            if t <= rstar:
                PL[w] += 1
            else:
                PH[w] += 1
    return P, PL, PH


def capacity_bounds_ind(n, h, m, rho):
    """Independent per-level/region potential-pair upper bounds."""
    caps = AAF.caps_ind(m, rho)
    rstar = m - 1 - rho
    # raw counts by level sum (unordered pairs with repetition)
    rawLL = [0] * 19
    rawLH = [0] * 19
    rawHH = [0] * 19
    l = {u: n[u] - h.get(u, 0) for u in range(1, 10)}
    hh = {u: h.get(u, 0) for u in range(1, 10)}
    for u in range(1, 10):
        rawLL[2 * u] += rep(l[u])
        rawHH[2 * u] += rep(hh[u])
        for v in range(u + 1, 10):
            rawLL[u + v] += prod(l[u], l[v])
            rawHH[u + v] += prod(hh[u], hh[v])
        for w in range(1, 10):
            rawLH[u + w] += prod(l[u], hh[w])
    LL0_L = caps['LL_lo']
    LL1_L = caps['LL_hi_wrap']
    LL1_H = caps['LL_hi_mid']
    LH_L = caps['LH_wrap']
    LH_H = caps['LH_mid']
    HH1_L = caps['HH10_L']
    HH1_H = caps['HH10_H']
    HH0_H = caps['HH_high']
    P = [0] * 10; PL = [0] * 10; PH = [0] * 10
    for w in range(1, 10):
        s1 = w - 1; s3 = w + 1
        P[w] = (min(rawLL[w], LL0_L)
                + (min(rawLL[s1], LL1_L + LL1_H) if s1 >= 1 else 0)
                + min(rawLH[w], LH_L + LH_H)
                + (min(rawHH[s3], HH1_L + HH1_H) if s3 <= 18 else 0)
                + min(rawHH[w], HH0_H))
        PL[w] = (min(rawLL[w], LL0_L)
                 + (min(rawLL[s1], LL1_L) if s1 >= 1 else 0)
                 + min(rawLH[w], LH_L)
                 + (min(rawHH[s3], HH1_L) if s3 <= 18 else 0))
        PH[w] = ((min(rawLL[s1], LL1_H) if s1 >= 1 else 0)
                 + min(rawLH[w], LH_H)
                 + (min(rawHH[s3], HH1_H) if s3 <= 18 else 0)
                 + min(rawHH[w], HH0_H))
    return P, PL, PH


def check_vector(m, rho, lev, verbose_cross=False):
    rstar, eps = AAF.rho_eps(m, rho)
    prim, dec_by_level, dec_reg = analyze_actual(lev, m, rho)
    if prim.get(9, 0) != 1:
        return None
    lm = Counter(lev[1:])
    n = {u: lm.get(u, 0) for u in range(1, 10)}
    n9 = n[9]; aq = n9 - 1
    h = {u: 0 for u in range(1, 10)}
    for r in range(rstar + 1, m):
        h[lev[r]] += 1
    h[1] = 0
    n_hit = 1 + sum(v for j, v in prim.items() if j < 9)
    rem = n_hit - n[1] - 1
    # exact primitive totals
    p_low = [0] + [prim.get(v, 0) for v in range(1, 10)]
    assert sum(p_low[1:10]) == n_hit
    # check rem >= sum_{v=2..8} p_v
    sum_p2_8 = sum(p_low[v] for v in range(2, 9))
    assert rem >= sum_p2_8, (m, rho, lev, prim, rem, sum_p2_8)
    P, PL, PH = capacity_bounds_ind(n, h, m, rho)
    Pact, PLact, PHact = actual_pair_counts(lev, m, rho)
    for w in range(1, 10):
        assert Pact[w] <= P[w], (m, rho, 'P', w, Pact[w], P[w])
        assert PLact[w] <= PL[w], (m, rho, 'PL', w, PLact[w], PL[w])
        assert PHact[w] <= PH[w], (m, rho, 'PH', w, PHact[w], PH[w])
    # primitive lower bounds and total budget
    need = 0
    for v in range(2, 9):
        lv = n[v] - h[v]; hv = h[v]
        cov = min(P[v], min(lv, PL[v]) + min(hv, PH[v]))
        # every actual decomposable residue at level v is counted by cov
        assert dec_by_level[v] <= cov, (m, rho, 'cov', v, dec_by_level[v], cov)
        if n[v] > cov:
            need += n[v] - cov
    assert need <= rem, (m, rho, lev, need, rem, n, h)
    # level 9 R1/total
    l9 = n9 - h[9]
    ok9 = ((PL[9] >= l9 - 1 and PH[9] >= h[9] and P[9] >= aq)
           or (h[9] >= 1 and PL[9] >= l9 and PH[9] >= h[9] - 1 and P[9] >= aq))
    assert ok9, (m, rho, 'R1', PL[9], PH[9], P[9], l9, h[9], aq)
    # reflection pairing
    Hcnt = {u: h[u] for u in range(1, 10)}
    assert sum(Hcnt.values()) == rho
    assert pair_feasible_cnt(Hcnt, 10, fixed=(rho % 2 == 1))
    Lcnt = {u: n[u] - h[u] for u in range(1, 10)}
    assert Lcnt[9] >= 1
    Lcnt[9] -= 1
    assert sum(Lcnt.values()) == rstar - 1
    assert pair_feasible_cnt(Lcnt, 9, fixed=(rstar % 2 == 0))
    # direct reflection duality inequality on actual vector
    for r in range(1, m):
        if r == rstar:
            continue
        rp = (rstar - r) % m
        if rp == 0:
            continue
        need_min = 9 if (r <= rstar and rp <= rstar) else 10
        assert lev[r] + lev[rp] >= need_min, (m, rho, r, rp, lev[r], lev[rp], need_min)
    # cross-check m1 Python implementations on a deterministic sample
    if verbose_cross:
        gcs = m1pcs.geom_caps_split(m, rho)
        gc = m1pc.geom_caps(m, rho)
        n_sub = {u: n[u] for u in range(1, 10)}
        Pm1 = m1pc.pair_caps_by_target(n_sub, h, m, rho, gc)
        PLm1, PHm1 = m1pcs.pair_caps_split_by_target(n_sub, h, m, rho, gcs)
        assert Pm1[1:] == P[1:]
        assert PLm1[1:] == PL[1:]
        assert PHm1[1:] == PH[1:]
        ok1 = m1pcs.primcap_split_ok_for_h(n_sub, h, m, rho, gc, gcs, aq, rem)
        assert ok1, (m, rho, 'm1 primcap false kill actual h')
        assert m1refl.reflection_ok_counts(n_sub, h, m, rho), (m, rho, 'm1 refl false kill')
    return dict(m=m, rho=rho, n=n, h=h, n_hit=n_hit, rem=rem)


def enumerate_and_audit(mmax=8):
    total = 0
    by_m = {}
    t0 = time.time()
    for m in range(4, mmax + 1):
        pairs_by_r = [[] for _ in range(m)]
        for r in range(1, m):
            cur = []
            for i in range(1, r + 1):
                for j in range(i, r + 1):
                    t = (i + j) % m
                    if t == 0 or t > r:
                        continue
                    cur.append((i, j, t, 1 if i + j >= m else 0))
            pairs_by_r[r] = cur
        x = [0] * m
        cnt_pq1 = 0
        cross_done = 0
        def rec(r):
            nonlocal cnt_pq1, cross_done
            if r == m:
                if max(x[1:]) != 9:
                    return
                a = AAF.analyze_vec(m, x)
                if a is None or a['prim'].get(9, 0) != 1:
                    return
                cnt_pq1 += 1
                do_cross = (cross_done < 150)
                res = check_vector(m, a['rho'], a['lev'], verbose_cross=do_cross)
                if do_cross:
                    cross_done += 1
                return
            for v in range(1, 10):
                x[r] = v
                ok = True
                for i, j, t, delta in pairs_by_r[r]:
                    if x[t] > x[i] + x[j] + delta:
                        ok = False; break
                if ok:
                    rec(r + 1)
            x[r] = 0
        rec(1)
        total += cnt_pq1
        by_m[m] = dict(pq1=cnt_pq1, m1_cross_checked=cross_done)
        print(f"m={m}: pq1={cnt_pq1}, m1-python cross checked on {cross_done}, elapsed={time.time()-t0:.1f}s", flush=True)
    return total, by_m


def audit_delta41_examples():
    path = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm5', 'certs', 'q9_delta41_examples.json')
    data = json.load(open(path))
    for ex in data:
        m, rho, lev = ex['m'], ex['rho'], ex['lev']
        check_vector(m, rho, lev, verbose_cross=True)
    print(f"Delta=41 actual semigroup examples: {len(data)} passed new filter")
    return len(data)


def main():
    t0 = time.time()
    n41 = audit_delta41_examples()
    total, by_m = enumerate_and_audit(8)
    out = dict(total_pq1=total, delta41_examples=n41, by_m={str(k): v for k, v in by_m.items()},
               elapsed_seconds=round(time.time() - t0, 1),
               status="M1 NEW FILTER ACTUAL-VECTOR SOUNDNESS AUDIT PASSED")
    json.dump(out, open(os.path.join(HERE, 'audit_m1_newfilter_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(out['status'], f"total_pq1={total} elapsed={out['elapsed_seconds']}s")


if __name__ == '__main__':
    main()

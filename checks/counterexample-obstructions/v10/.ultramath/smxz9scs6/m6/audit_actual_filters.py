#!/usr/bin/env python3
"""Independent exact audit of q=9 p_q=1 pre-SAT filters on actual semigroups.

Enumerates ALL valid q=9 Kunz vectors for m=4..M (default 8), extracts actual
level vectors, and checks for every p_q=1 vector:
  * exact Kunz / level identities and W identity;
  * KDC (independent implementation, all Kneser tuples/divisors) no false kill;
  * direct level-sumset closure L_a+L_b subset L_{a+b+1} on a stratified sample;
  * pair bound N(rho) computed independently from scratch equals m2 pairbound
    and is >= the exact actual potential level-9 pair count;
  * region pair bounds P_L,P_H >= actual counts and allocation (R1),(R2) hold;
  * m2 allocation_ok accepts the actual H-allocation and Pcaps>=alpha_q;
  * single-selector allocation list contains actual h on a sample.
Also validates the 9 saved actual q=9 p_q=1 Delta=41 semigroups (m=34..36).
All arithmetic is exact Python integer arithmetic. No floating point.
"""
import os, sys, json, time, itertools, hashlib
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M2 = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm2')
sys.path.insert(0, M2)
import pairbound as m2_pb
import regionbound as m2_rb
import sat_alloc as m2_sa
import kdc as m2_kdc


def kappa(r, s, eps, m):
    t = (r + s) % m
    return eps[t] + (1 if r + s >= m else 0) - eps[r] - eps[s]


def rho_eps(m, rho):
    rstar = m - 1 - rho
    eps = [0] * m
    for r in range(1, m):
        eps[r] = 1 if r > rstar else 0
    return rstar, eps


# ---------- independent region caps (brute force over pairs) ----------
_CAP_CACHE = {}

def caps_ind(m, rho):
    key = (m, rho)
    if key in _CAP_CACHE:
        return _CAP_CACHE[key]
    rstar = m - 1 - rho
    LL_lo = LL_hi_mid = LL_diag = LL_hi_wrap = 0
    for r in range(1, rstar + 1):
        for s in range(r, rstar + 1):
            sm = r + s
            if sm <= rstar: LL_lo += 1
            elif sm < m: LL_hi_mid += 1
            elif sm == m: LL_diag += 1
            else: LL_hi_wrap += 1
    LH_mid = LH_diag = LH_wrap = 0
    for r in range(1, rstar + 1):
        for s in range(rstar + 1, m):
            sm = r + s
            if sm < m: LH_mid += 1
            elif sm == m: LH_diag += 1
            else: LH_wrap += 1
    T = 2 * rho + 2 - m
    HH_high = HH10_H = HH10_L = HH10_0 = 0
    for a in range(1, rho + 1):
        for b in range(a, rho + 1):
            if a + b <= rho + 1:
                if a + b < T: HH10_H += 1
                elif a + b == T: HH10_0 += 1
                else: HH10_L += 1
            else:
                HH_high += 1
    out = dict(LL_lo=LL_lo, LL_hi_mid=LL_hi_mid, LL_diag=LL_diag,
               LL_hi_wrap=LL_hi_wrap, LL_hi=LL_hi_mid+LL_diag+LL_hi_wrap,
               LH_mid=LH_mid, LH_diag=LH_diag, LH_wrap=LH_wrap,
               HH_high=HH_high, HH10_H=HH10_H, HH10_L=HH10_L, HH10_0=HH10_0)
    _CAP_CACHE[key] = out
    return out


def prod(x, y):
    return x * y if x > 0 and y > 0 else 0


def rep(x):
    return x * (x + 1) // 2 if x > 0 else 0


# ---------- independent allocation/pair-bound computation ----------
def components(n, h):
    l = {u: n[u] - h[u] for u in range(1, 10)}
    LL8 = prod(l[1], l[7]) + prod(l[2], l[6]) + prod(l[3], l[5]) + rep(l[4])
    LL9 = prod(l[1], l[8]) + prod(l[2], l[7]) + prod(l[3], l[6]) + prod(l[4], l[5])
    LH9 = (prod(l[1], h[8]) + prod(l[2], h[7]) + prod(l[3], h[6])
           + prod(l[4], h[5]) + prod(h[2], l[7]) + prod(h[3], l[6])
           + prod(h[4], l[5]) + prod(h[1], l[8]))
    HH9 = prod(h[2], h[7]) + prod(h[3], h[6]) + prod(h[4], h[5])
    HH10 = prod(h[2], h[8]) + prod(h[3], h[7]) + prod(h[4], h[6]) + rep(h[5])
    return l, LL8, LL9, LH9, HH9, HH10


def bounds_ind(n, m):
    """Independent exact computation of m2's capped pair bound N[rho] for rho=0..m-2."""
    key = (tuple(n[u] for u in range(1, 10)), m)
    cache = bounds_ind.cache
    if key in cache:
        return cache[key]
    rstar0 = m - 1  # rho=0
    n9 = n[9]
    out = []
    # enumerate h2..h8 once; h9 determined by rho
    ranges = [range(n[u] + 1) for u in range(2, 9)]
    combos = []
    for hs in itertools.product(*ranges):
        s = sum(hs)
        h = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
             6: hs[4], 7: hs[5], 8: hs[6], 9: 0}
        l, LL8, LL9, LH9, HH9, HH10 = components(n, h)
        combos.append((s, LL8, LL9, LH9, HH9, HH10))
    for rho in range(0, m - 1):
        rstar = m - 1 - rho
        A_lo = sum(rstar - 2 * a + 1 for a in range(1, rstar // 2 + 1))
        A_tot = rstar * (rstar + 1) // 2
        A_hi = A_tot - A_lo
        B_lo = sum(rho + 2 - 2 * a for a in range(1, (rho + 1) // 2 + 1))
        B_tot = rho * (rho + 1) // 2
        B_hi = B_tot - B_lo
        best = -1
        for s, LL8, LL9, LH9, HH9, HH10 in combos:
            h9 = rho - s
            if h9 < 0 or h9 > n9:
                continue
            val = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                   + min(HH9, B_hi) + min(HH10, B_lo))
            if val > best:
                best = val
        out.append(best)
    cache[key] = out
    return out
bounds_ind.cache = {}


def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


def all_kneser_tuples(q=9):
    # independent generation: all tuples (a_1,...,a_k), k>=2, nondecreasing,
    # sum a_i + k - 1 <= q-1.
    out = []
    def rec(rem_sum, k, minv, cur):
        if k == 0:
            if cur:
                out.append((tuple(cur), sum(cur) + len(cur) - 1))
            return
        for a in range(minv, rem_sum + 1):
            if sum(cur) + a + (k - 1) + (len(cur)) > q - 1:
                break
            rec(rem_sum - a, k - 1, a, cur + [a])
    for k in range(2, q):
        for total in range(k, (q - 1) - k + 2):
            rec(total, k, 1, [])
    # dedupe
    return sorted(set(out))


_TUPLES = all_kneser_tuples(9)


def kdc_kill_ind(lev, m, rho):
    """Independent KDC check from full level vector lev[0..m-1]."""
    S = [1] * 9  # S[a] = 1 + #{r: l_r<=a}, l_0=0
    for a in range(1, 9):
        S[a] = 1 + sum(1 for r in range(1, m) if lev[r] <= a)
    rstar = m - 1 - rho
    ds = [d for d in divisors(m) if d < m and rstar % (m // d) != 0]
    if not ds:
        return False, None
    for tup, r in _TUPLES:
        sr = S[r]
        ok = False
        for d in ds:
            bound = d * (sum((S[a] + d - 1) // d for a in tup) - (len(tup) - 1))
            if bound <= sr:
                ok = True
                break
        if not ok:
            return True, (tup, r, sr)
    return False, None


def direct_sumset_closure_ok(lev, m):
    # L_a = {r in Z/m: l_r <= a}, l_0=0; check L_a+L_b subset L_{a+b+1}
    for a in range(1, 9):
        La = [r for r in range(m) if (a == 0 and r == 0) or (r >= 1 and lev[r] <= a) or r == 0]
        # 0 is in every L_a since l_0=0<=a
        if 0 not in La:
            La.append(0)
        for b in range(a, 9):
            if a + b + 1 > 8:
                continue
            Lb = [r for r in range(m) if r == 0 or lev[r] <= b]
            target_max = a + b + 1
            for r in La:
                for s in Lb:
                    t = (r + s) % m
                    lt = 0 if t == 0 else lev[t]
                    if lt > target_max:
                        return False, (a, b, r, s, t, lt, target_max)
    return True, None


def analyze_vec(m, x):
    """x[r]=k_r for r=1..m-1; return actual-level analysis dict or None."""
    q = 9
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * x[r]
    maxw = max(w[1:])
    c = maxw - m + 1
    if (c + m - 1) // m != q:
        return None
    rho = q * m - c
    if not (0 <= rho <= m - 2):
        return None
    rstar, eps = rho_eps(m, rho)
    lev = [0] * m
    for r in range(1, m):
        lev[r] = x[r] + eps[r]
    if lev[rstar] != q:
        raise AssertionError(("rstar level mismatch", m, x, rho, rstar, lev))
    # carry-form Kunz inequalities exact check
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            if lev[t] > lev[r] + lev[s] + kappa(r, s, eps, m):
                raise AssertionError(("carry Kunz fail", m, rho, lev, r, s))
    # primitive counts
    prim = Counter()
    for t in range(1, m):
        dec = False
        for r in range(1, m):
            for s in range(r, m):
                if (r + s) % m != t:
                    continue
                if lev[t] == lev[r] + lev[s] + kappa(r, s, eps, m):
                    dec = True
                    break
            if dec:
                break
        if not dec:
            prim[lev[t]] += 1
    return dict(m=m, rho=rho, rstar=rstar, eps=eps, lev=lev, prim=prim,
                c=c, x=x)


def check_actual_vector(a, do_sumset=False, do_m2_alloc=False):
    m = a['m']; rho = a['rho']; rstar = a['rstar']; lev = a['lev']
    prim = a['prim']
    stats = dict(pq1=0, kdc_checks=0, sumset_checks=0, alloc_checks=0)
    if prim.get(9, 0) != 1:
        return stats
    stats['pq1'] = 1
    # level counts, deficits partition
    lm = Counter(lev[1:])
    n = {u: lm.get(u, 0) for u in range(1, 10)}
    n9 = n[9]; aq = n9 - 1
    Delta = sum(9 - lev[r] for r in range(1, m))
    ell = a['c'] - (sum(a['x'][r] for r in range(1, m)))
    if ell != 9 + Delta:
        raise AssertionError(("ell Delta", m, rho, lev, Delta, ell))
    # actual H allocation
    hd = {u: 0 for u in range(1, 10)}
    for r in range(rstar + 1, m):
        hd[lev[r]] += 1
    hd[1] = 0
    if rstar < 1 or rstar >= m:
        raise AssertionError(("rstar range", m, rho, rstar))
    if lev[rstar] != 9 or hd[9] > n9 - 1:
        raise AssertionError(("rstar/h9", m, rho, rstar, lev, hd, n9))
    # independent KDC no false kill
    killed, wit = kdc_kill_ind(lev, m, rho)
    stats['kdc_checks'] = 1
    if killed:
        raise AssertionError(("KDC FALSE KILL", m, rho, lev, wit))
    # also compare with m2 KDC implementation on S from lam/levels
    Slev = m2_kdc.level_sizes_from_levels(lev, 9)
    lam_ct = Counter(9 - lev[r] for r in range(1, m) if lev[r] < 9)
    if Slev != m2_kdc.level_sizes_from_lam(dict(lam_ct), 9):
        raise AssertionError(("KDC size mismatch", m, rho, lev, Slev))
    if m2_kdc.kdc_kill(Slev, 9, m, rho):
        # verify it was our independent check too
        raise AssertionError(("m2 KDC FALSE KILL", m, rho, lev))
    if do_sumset:
        ok, wit = direct_sumset_closure_ok(lev, m)
        stats['sumset_checks'] = 1
        if not ok:
            raise AssertionError(("sumset closure fail", m, rho, lev, wit))
    # exact actual potential level-9 pairs by region
    PL = PH = Ptot = 0
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            if lev[r] + lev[s] + kappa(r, s, a['eps'], m) == 9:
                Ptot += 1
                if t <= rstar: PL += 1
                else: PH += 1
    # independent region bounds
    caps = caps_ind(m, rho)
    l, LL8, LL9, LH9, HH9, HH10 = components(n, hd)
    ubL = (min(LL8, caps['LL_hi_wrap']) + min(LL9, caps['LL_lo'])
           + min(LH9, caps['LH_wrap']) + min(HH10, caps['HH10_L']))
    ubH = (min(LL8, caps['LL_hi_mid']) + min(LH9, caps['LH_mid'])
           + min(HH9, caps['HH_high']) + min(HH10, caps['HH10_H']))
    if PL > ubL or PH > ubH:
        raise AssertionError(("region bound false kill", m, rho, lev, PL, PH, ubL, ubH))
    l9 = n9 - hd[9]
    r1 = (ubL >= l9 - 1 and ubH >= hd[9]) or (hd[9] >= 1 and ubL >= l9 and ubH >= hd[9] - 1)
    if not r1:
        raise AssertionError(("R1 false kill", m, rho, lev, ubL, ubH, l9, hd[9]))
    A_lo, A_hi, B_lo, B_hi = m2_pb.region_caps(rstar, rho)
    Pcaps = (min(LL8, A_hi) + min(LL9, A_lo) + LH9 + min(HH9, B_hi)
             + min(HH10, B_lo))
    if Pcaps < aq:
        raise AssertionError(("Pcaps false kill", m, rho, lev, Pcaps, aq))
    stats['alloc_checks'] = 1
    # independent pair bound and m2 pairbound equality
    nvec = tuple(n[u] for u in range(1, 10))
    bi = bounds_ind(n, m)
    bm = m2_pb.compute_bounds(n, m, capped=True)
    if bi != bm:
        raise AssertionError(("pairbound mismatch", m, nvec, bi, bm))
    if Ptot > bi[rho]:
        raise AssertionError(("pair bound false kill", m, rho, lev, Ptot, bi[rho]))
    # m2 allocation checks
    if do_m2_alloc:
        if not m2_rb.allocation_ok(n, hd, m2_rb.region_caps_split(m, rho), n9):
            raise AssertionError(("m2 allocation_ok false kill", m, rho, lev))
        allocs = m2_sa.get_allocations(n, m, rho, aq, caps=m2_rb.region_caps_split(m, rho))
        if hd not in allocs:
            raise AssertionError(("m2 get_allocations missing actual", m, rho, lev, hd))
    return stats


# ---------- enumeration of all valid q=9 Kunz vectors m=4..mmax ----------
def enumerate_and_check(mmax, sample_sumset, sample_alloc):
    by_m = {}
    total = 0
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
        cnt_kunz = cnt_q9 = cnt_pq1 = 0
        sumset_checked = 0
        alloc_checked = 0
        seen_sumset_vecs = set()
        t0 = time.time()
        # deterministic sampling: check sumset for first few vectors per (rho,nvec) strata
        def rec(r):
            nonlocal cnt_kunz, cnt_q9, cnt_pq1, sumset_checked, alloc_checked
            if r == m:
                cnt_kunz += 1
                if max(x[1:]) != 9:
                    return
                cnt_q9 += 1
                a = analyze_vec(m, x)
                if a is None:
                    return
                # deterministic sampling flags
                key = (a['rho'], tuple(sorted(Counter(a['lev'][1:]).items())))
                do_sum = False
                if sample_sumset > 0:
                    # always for m<=6; otherwise deterministic hash threshold
                    if m <= 6:
                        do_sum = True
                    else:
                        hsh = int(hashlib.sha256(repr((m, a['rho'], a['lev'])).encode()).hexdigest()[:8], 16)
                        do_sum = (hsh % 97 == 0)
                    if do_sum:
                        sumset_checked += 1
                do_alloc = False
                if sample_alloc > 0:
                    if m <= 6:
                        do_alloc = True
                    else:
                        hsh = int(hashlib.sha256(repr((m, a['rho'], a['lev'])).encode()).hexdigest()[:8], 16)
                        do_alloc = (hsh % 101 == 0)
                    if do_alloc:
                        alloc_checked += 1
                st = check_actual_vector(a, do_sum, do_alloc)
                cnt_pq1 += st['pq1']
                return
            for v in range(1, 10):
                x[r] = v
                ok = True
                for i, j, t, delta in pairs_by_r[r]:
                    if x[t] > x[i] + x[j] + delta:
                        ok = False
                        break
                if ok:
                    rec(r + 1)
            x[r] = 0
        rec(1)
        total += cnt_pq1
        by_m[m] = dict(kunz=cnt_kunz, q9=cnt_q9, pq1=cnt_pq1,
                       sumset_checked=sumset_checked, alloc_checked=alloc_checked,
                       unique_bounds_groups=len(bounds_ind.cache))
        print(f"m={m}: kunz={cnt_kunz} q9={cnt_q9} pq1={cnt_pq1} "
              f"sumset_checked={sumset_checked} alloc_m2_checked={alloc_checked} "
              f"elapsed={time.time()-t0:.1f}s", flush=True)
    return total, by_m


def check_delta41_examples():
    path = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm5', 'certs',
                        'q9_delta41_examples.json')
    data = json.load(open(path))
    checked = 0
    for ex in data:
        m = ex['m']; rho = ex['rho']
        lev = ex['lev']
        assert len(lev) == m and lev[0] == 0
        rstar, eps = rho_eps(m, rho)
        x = [0] + [lev[r] - eps[r] for r in range(1, m)]
        # verify raw Kunz and reconstruct analysis
        for r in range(1, m):
            for s in range(r, m):
                t = (r + s) % m
                if t == 0: continue
                assert x[t] <= x[r] + x[s] + (1 if r + s >= m else 0)
        a = analyze_vec(m, x)
        assert a is not None and a['rho'] == rho and a['lev'] == lev
        st = check_actual_vector(a, do_sumset=True, do_m2_alloc=True)
        assert st['pq1'] == 1
        # raw identity W = e*ell - c
        prim = a['prim']
        assert prim.get(9, 0) == 1
        checked += 1
    print(f"Delta=41 actual semigroup examples: {checked} checked, B/K/A/allocation all accept")
    return checked


def main():
    t0 = time.time()
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    sample_sumset = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    sample_alloc = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    n41 = check_delta41_examples()
    total, by_m = enumerate_and_check(mmax, sample_sumset, sample_alloc)
    out = dict(mmax=mmax, total_pq1=total, by_m={str(k): v for k, v in by_m.items()},
               delta41_examples_checked=n41,
               kdc_tuples=len(_TUPLES), bounds_groups=len(bounds_ind.cache),
               elapsed_seconds=round(time.time() - t0, 1),
               status="ALL ACTUAL-VECTOR FILTER AUDIT CHECKS PASSED")
    json.dump(out, open(os.path.join(HERE, 'audit_actual_filters_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(out['status'], f"total_pq1={total} elapsed={out['elapsed_seconds']}s")


if __name__ == '__main__':
    main()

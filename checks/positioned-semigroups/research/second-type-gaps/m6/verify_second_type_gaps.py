#!/usr/bin/env python3
"""Exact verifier for second-type gaps / almost-positioned hypothesis matrix.

All arithmetic is exact integer arithmetic (no floating point anywhere).
Run:  python3 verify_second_type_gaps.py --max-genus 18 --out certificate_m6.json
"""
import argparse, json, hashlib, os
from collections import Counter, defaultdict

EXPECTED_COUNTS = {
    0: 1, 1: 1, 2: 2, 3: 4, 4: 7, 5: 12, 6: 23, 7: 39, 8: 67,
    9: 118, 10: 204, 11: 343, 12: 592, 13: 1001, 14: 1693,
    15: 2857, 16: 4806, 17: 8045, 18: 13467, 19: 22464, 20: 37396,
}

# ---------- independent enumeration of numerical semigroups by genus ----------
def children(gaps):
    """Children in the numerical-semigroup tree.
    gaps is frozenset of positive gaps; root N has gaps=frozenset().
    A child is gaps | {x} for a minimal generator x > F(S)."""
    F = max(gaps) if gaps else -1
    m = 1
    while m in gaps:
        m += 1
    def inS(x):
        if x < 0: return False
        if x == 0: return True
        if x <= F: return x not in gaps
        return True
    P = []
    upper = max(F + m, 2 * m)
    for x in range(m, upper + 1):
        if not inS(x):
            continue
        dec = False
        for a in range(m, x // 2 + 1):
            if inS(a) and inS(x - a):
                dec = True
                break
        if not dec:
            P.append(x)
    return [gaps | {x} for x in P if x > F]

def enumerate_by_genus(maxg):
    levels = [[] for _ in range(maxg + 1)]
    levels[0] = [frozenset()]
    for g in range(maxg):
        seen = set()
        for gaps in levels[g]:
            for ch in children(gaps):
                if len(ch) != g + 1:
                    raise AssertionError("child genus off")
                if ch not in seen:
                    seen.add(ch)
                    levels[g + 1].append(ch)
    return levels

# ---------- programme + source invariants ----------
def invariants(gaps):
    F = max(gaps) if gaps else -1
    g = len(gaps)
    if g == 0:
        return dict(N=True, gaps=frozenset(), F=-1, c=0, g=0, m=1, ell=0,
                    P=[], e=1, n=0, q=0, rho=0, p_q=0, d_q=0, Dset=[],
                    d=0, A_gp=0, epsilon=0, t=0, PF=[], delta=0,
                    W=0, W0=0, ap=True, irreducible=True, almost_symmetric=True,
                    concentrated=True, N_source=[], PcapL=[])
    m = 1
    while m in gaps:
        m += 1
    c = F + 1
    def inS(x):
        if x < 0: return False
        if x == 0: return True
        if x <= F: return x not in gaps
        return True
    P = []
    for x in range(m, F + m + 1):
        if not inS(x):
            continue
        dec = False
        for a in range(m, x // 2 + 1):
            if inS(a) and inS(x - a):
                dec = True
                break
        if not dec:
            P.append(x)
    e = len(P)
    Lprog = [x for x in range(0, c) if inS(x)]
    ell = len(Lprog)
    PcapL = [x for x in P if x < c]
    n = len(PcapL)
    q = (c + m - 1) // m
    rho = q * m - c
    p_q = sum(1 for x in P if c <= x < c + m)
    d_q = 0
    for y in range(c, c + m):
        dec = False
        for a in range(m, y // 2 + 1):
            if inS(a) and inS(y - a):
                dec = True
                break
        if dec:
            d_q += 1
    assert d_q == m - p_q
    W0 = n * ell - q * d_q + rho
    W = e * ell - c
    assert W == W0 + p_q * (ell - q)
    # source dictionary
    N_source = [x for x in range(0, F) if inS(x)]
    assert N_source == Lprog and len(N_source) == ell
    Dset = sorted(x for x in gaps if x >= 1 and (F - x) in gaps)
    d = c - 2 * ell
    assert len(Dset) == d and d == 2 * g - c and d == g - ell
    assert 2 * g == F + 1 + len(Dset)
    eps = 1 if F % 2 == 0 else 0
    A_gp = (d - eps) // 2
    assert d == 2 * A_gp + eps
    PF = []
    for f in gaps:
        ok = True
        for s in range(m, F - f + 1):
            if inS(s) and not inS(f + s):
                ok = False
                break
        if ok:
            PF.append(f)
    PF.sort()
    t = len(PF)
    assert F in PF
    assert all(f in Dset for f in PF if f != F)
    delta = d - (t - 1)
    assert delta >= 0
    # AP
    ap = True
    for x in gaps:
        if not inS(F + m + 1 - x):
            ap = False
            break
    if ap:
        assert inS(m + 1) and 2 * g <= F + m and d <= m - 1
    # irreducible (Lemma 9)
    irr = all(not ((F - x) in gaps and 2 * x != F) for x in gaps)
    assert irr == (d <= 1)
    # almost symmetric (D'Anna-Moscariello definition)
    PFset = set(PF)
    asym = True
    for x in gaps:
        if inS(F - x):
            continue
        if not (x in PFset and (F - x) in PFset):
            asym = False
            break
    # concentrated profile: P cap L subset I_1
    I1lo, I1hi = m - rho, 2 * m - rho
    concentrated = all(I1lo <= x < I1hi for x in PcapL)
    return dict(N=False, gaps=gaps, F=F, c=c, g=g, m=m, ell=ell, P=P, e=e,
                n=n, q=q, rho=rho, p_q=p_q, d_q=d_q, Dset=Dset, d=d,
                A_gp=A_gp, epsilon=eps, t=t, PF=PF, delta=delta, W=W, W0=W0,
                ap=ap, irreducible=irr, almost_symmetric=asym,
                concentrated=concentrated, N_source=N_source, PcapL=PcapL)

# ---------- Prop 37 equivalence and map audit ----------
def ap_analysis(gaps):
    F = max(gaps) if gaps else -1
    if not gaps:
        return dict(m1_in_S=True, prop37_bad=[], codomain_bad=[], fibre_max=0, fvals={})
    m = 1
    while m in gaps:
        m += 1
    def inS(x):
        if x < 0: return False
        if x == 0: return True
        if x <= F: return x not in gaps
        return True
    shift = m + 1
    Dset = [x for x in gaps if (F - x) in gaps]
    def in_ap_like(s):
        return inS(s) and not inS(s - shift)
    prop37_bad = []
    for x in range(0, F + 2 * m + 3):
        lhs = (x in Dset)
        a = x + shift
        b = F - x + shift
        rhs = in_ap_like(a) and in_ap_like(b)
        if lhs != rhs:
            prop37_bad.append((x, lhs, rhs))
    fvals = {}
    codomain_bad = []
    for x in Dset:
        a = x + shift
        b = F - x + shift
        fx = min(a, b)
        fvals.setdefault(fx, []).append(x)
        if not (inS(fx) and fx < F):
            codomain_bad.append((x, a, b, fx, inS(fx), fx < F))
    fibre_max = max((len(v) for v in fvals.values()), default=0)
    return dict(m1_in_S=inS(shift), prop37_bad=prop37_bad,
                codomain_bad=codomain_bad, fibre_max=fibre_max, fvals=fvals,
                Dset=Dset)

def build_from_below(gens, c):
    """S = <gens> below c, plus all integers >= c; require c-1 gap."""
    reach = {0}
    changed = True
    while changed:
        changed = False
        for x in list(reach):
            for a in gens:
                y = x + a
                if y < c and y not in reach:
                    reach.add(y)
                    changed = True
    gaps = frozenset(x for x in range(1, c) if x not in reach)
    assert max(gaps) == c - 1
    return gaps

# ---------- main ----------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-genus', type=int, default=18)
    ap.add_argument('--out', default='certificate_m6.json')
    args = ap.parse_args()
    maxg = args.max_genus

    levels = enumerate_by_genus(maxg)
    counts = [len(L) for L in levels]
    for g, cnt in enumerate(counts):
        if g in EXPECTED_COUNTS:
            assert cnt == EXPECTED_COUNTS[g], ("genus count", g, cnt)
    total = sum(counts)
    nonN = total - 1
    report = dict(verifier='verify_second_type_gaps.py', max_genus=maxg,
                  genus_counts=counts, total_semigroups=total, non_N=nonN)
    summary = dict(
        genus_le_8_semigroups=sum(counts[:9]),
        genus_le_8_non_N=sum(counts[:9]) - 1,
    )
    assert summary['genus_le_8_semigroups'] == 156
    assert summary['genus_le_8_non_N'] == 155

    # accumulators
    ap_by_genus = [0] * (maxg + 1)
    fail_by_genus = Counter()
    fail_by_q = Counter()
    fail_by_e = Counter()
    total_by_q = Counter()
    ap_fail_by_q = Counter()
    conc_fail_by_q = Counter()
    as_fail_by_q = Counter()
    dict_bad = 0
    lemma2_bad = comment_bad = 0
    lemma34_bad = lemma35_bad = prop36_bad = lemma38_bad = prop39_bad = 0
    prop37_ap_bad = 0
    prop37_necessity_nonap_m1S = 0
    prop37_sufficiency_bad = 0
    ap_elem_codomain_fail = 0
    ap_nonelem_map_bad = 0
    ap_nonelem_fail = 0
    ap_e3_d_gt_ell = 0
    nonzero_d_gt_2ell_when_e4 = 0
    Wneg = 0
    e2_bad = e3_bad = 0
    irr_bad_ineq = 0
    as_Wneg = 0
    as_fail_q3plus = 0
    as_codomain_fail = 0
    nonAP_m1S_count = 0
    nonAP_m1S_prop37_fail = 0
    nonAP_m1S_codomain_fail = 0
    nonAP_m1notS_codomain_fail = 0
    elementary_count = 0
    e23_count = 0
    sample_count = 0
    AP_nonelem_count = 0
    AP_elem_count = 0
    AP_nonelem_e3_count = 0
    AP_nonelem_e4plus_count = 0
    e2_count = 0
    e3_count = 0
    irreducible_count = 0
    AS_count = 0
    concentrated_count = 0

    smallest = {}
    def note(key, g, inv, extra=None):
        cur = smallest.get(key)
        if cur is None or (g, inv['c']) < (cur[0], cur[1]):
            smallest[key] = (g, inv['c'], sorted(inv['gaps']), inv, extra)

    fail_smallest = {}
    def note_fail(key, g, inv):
        cur = fail_smallest.get(key)
        if cur is None or (g, inv['c']) < (cur[0], cur[1]):
            fail_smallest[key] = (g, inv['c'], sorted(inv['gaps']), inv)

    # per-genus witness lists for d>2ell first few
    fail_records = []
    witness_details = {}

    for g, L in enumerate(levels):
        for gaps in L:
            inv = invariants(gaps)
            if inv['N']:
                continue
            sample_count += 1
            c, ell, d, e, q, n = inv['c'], inv['ell'], inv['d'], inv['e'], inv['q'], inv['n']
            total_by_q[q] += 1
            fail = d > 2 * ell
            # exact equivalence with 3c >= 4g
            assert fail == (3 * c < 4 * g)
            assert d - 2 * ell == 4 * g - 3 * c
            if fail:
                fail_by_genus[g] += 1
                fail_by_q[q] += 1
                fail_by_e[e] += 1
                if g <= 8:
                    fail_records.append((g, c, sorted(gaps)))
                if inv['ap']: ap_fail_by_q[q] += 1
                if inv['concentrated']: conc_fail_by_q[q] += 1
                if inv['almost_symmetric']: as_fail_by_q[q] += 1
                if q <= 5: note_fail('q=%d' % q, g, inv)
                if n <= 4: note_fail('n=%d' % n, g, inv)
                note_fail('AP' if inv['ap'] else 'nonAP', g, inv)
                if inv['almost_symmetric']: note_fail('almost_symmetric', g, inv)
                if inv['concentrated']: note_fail('concentrated', g, inv)
                if inv['irreducible']: note_fail('irreducible', g, inv)
                if e == 4: note_fail('e=4', g, inv)
                if n >= 5: note_fail('n>=5', g, inv)
            # Lemma 38 checks
            if inv['F'] < 2 * inv['m']:
                elementary_count += 1
            if inv['F'] < 2 * inv['m'] or e in (2, 3):
                e23_count += (e in (2, 3))
                if inv['W'] < 0:
                    lemma38_bad += 1
            # e=2,3 special
            if e == 2:
                e2_count += 1
                if d != 0 or inv['W'] != 0:
                    e2_bad += 1
            if e == 3:
                e3_count += 1
                if inv['W'] < 0:
                    e3_bad += 1
            if e == 4:
                assert (d > 2 * ell) == (inv['W'] < 0)
                if fail: nonzero_d_gt_2ell_when_e4 += 1
            # irreducible
            if inv['concentrated']: concentrated_count += 1
            if inv['irreducible']:
                irreducible_count += 1
                if not (d <= 2 * ell and (e <= 2 or d <= (e - 2) * ell)):
                    irr_bad_ineq += 1
                note('irreducible', g, inv)
                if not inv['ap']:
                    note('irreducible_nonAP', g, inv)
                    if d > 0:
                        note('irreducible_nonAP_L_nonempty', g, inv)
            # almost symmetric
            if inv['almost_symmetric']:
                AS_count += 1
                if inv['W'] < 0:
                    as_Wneg += 1
                if q >= 3 and fail:
                    as_fail_q3plus += 1
                note('almost_symmetric', g, inv)
                if not inv['ap'] and d > 0:
                    note('AS_nonAP_L_nonempty', g, inv)
                if q >= 2:
                    note('AS_q>=2', g, inv)
                if q >= 3:
                    note('AS_q>=3', g, inv)
            # concentrated
            if inv['concentrated']:
                note('concentrated', g, inv)
                if q >= 2: note('concentrated_q>=2', g, inv)
                if q >= 3: note('concentrated_q>=3', g, inv)
            # n<=4 programme
            if n <= 4:
                note('n_le_4', g, inv)
            # AP source checks
            if inv['ap']:
                ap_by_genus[g] += 1
                if not (inv['m'] + 1 not in inv['gaps']): lemma2_bad += 1
                if not (2 * inv['g'] <= inv['F'] + inv['m']): lemma35_bad += 1
                if not (d <= inv['m'] - 1): prop36_bad += 1
                if inv['W'] < 0: prop39_bad += 1
                if e == 3 and d > ell: ap_e3_d_gt_ell += 1
                note('AP', g, inv)
                if inv['F'] > 2 * inv['m']:
                    AP_nonelem_count += 1
                    note('AP_nonelem', g, inv)
                    if e == 3:
                        AP_nonelem_e3_count += 1
                        if d > 0: note('AP_nonelem_e3_dpos', g, inv)
                    if e >= 4:
                        AP_nonelem_e4plus_count += 1
                        if d > 0:
                            note('AP_nonelem_e4plus_dpos', g, inv)
                            if ap_analysis(gaps)['fibre_max'] == 2:
                                note('AP_nonelem_e4plus_fibre2', g, inv)
                else:
                    AP_elem_count += 1
                    note('AP_elem', g, inv)
            # map analysis
            ana = ap_analysis(gaps)
            if ana['fibre_max'] > 2:
                raise AssertionError("raw fibre >2")
            if inv['ap']:
                if ana['prop37_bad']:
                    prop37_ap_bad += 1
                if inv['F'] > 2 * inv['m']:
                    if ana['codomain_bad'] or ana['fibre_max'] > 2:
                        ap_nonelem_map_bad += 1
                    if fail:
                        ap_nonelem_fail += 1
                else:
                    if ana['codomain_bad']:
                        ap_elem_codomain_fail += 1
                        if g > 0:
                            note('AP_elem_codomain_fail', g, inv, ana['codomain_bad'][:2])
            else:
                if not ana['m1_in_S']:
                    if ana['codomain_bad']:
                        nonAP_m1notS_codomain_fail += 1
                else:
                    nonAP_m1S_count += 1
                    if ana['prop37_bad']:
                        nonAP_m1S_prop37_fail += 1
                        note('nonAP_m1S_prop37_fail', g, inv, ana['prop37_bad'][:2])
                    if ana['codomain_bad']:
                        nonAP_m1S_codomain_fail += 1
                for x, lhs, rhs in ana['prop37_bad']:
                    if lhs and not rhs:
                        prop37_necessity_nonap_m1S += 1
                    if (not lhs) and rhs:
                        prop37_sufficiency_bad += 1
            # dictionary checks
            if (inv['ell'], inv['d']) != (len(inv['N_source']), len(inv['Dset'])):
                dict_bad += 1
            if 2 * inv['g'] != inv['F'] + 1 + len(inv['Dset']):
                lemma34_bad += 1
            # Wneg
            if inv['W'] < 0:
                Wneg += 1
                assert e >= 4 and d > (e - 2) * ell >= 2 * ell

    # assertions on exhaustive results
    assert dict_bad == lemma34_bad == lemma2_bad == lemma35_bad == prop36_bad == 0
    if maxg >= 18:
        assert fail_smallest['q=1'][:2] == (4, 5)
        assert fail_smallest['q=2'][:2] == (7, 9)
        assert fail_smallest['q=3'][:2] == (10, 13)
        assert fail_smallest['q=4'][:2] == (13, 17)
        assert fail_smallest['q=5'][:2] == (17, 22)
        assert fail_smallest['n=0'][:2] == (4, 5)
        assert fail_smallest['n=1'][:2] == (7, 9)
        assert fail_smallest['n=2'][:2] == (10, 13)
        assert fail_smallest['n=3'][:2] == (13, 17)
        assert fail_smallest['n=4'][:2] == (16, 21)
        assert fail_smallest['almost_symmetric'][:2] == (4, 5)
        assert fail_smallest['concentrated'][:2] == (4, 5)
        assert fail_smallest['AP'][:2] == (4, 5)
        assert fail_smallest['nonAP'][:2] == (7, 9)
    assert lemma38_bad == prop39_bad == prop37_ap_bad == 0
    assert ap_nonelem_map_bad == ap_nonelem_fail == ap_e3_d_gt_ell == 0
    assert nonzero_d_gt_2ell_when_e4 == 0
    assert e2_bad == e3_bad == 0
    assert irr_bad_ineq == 0
    assert as_Wneg == 0
    assert prop37_sufficiency_bad == 0
    if maxg >= 18:
        assert nonAP_m1S_count > 0 and nonAP_m1S_prop37_fail == nonAP_m1S_count
        assert nonAP_m1S_codomain_fail == nonAP_m1S_count
        assert as_fail_q3plus == 0
        assert Wneg == 0
        assert nonzero_d_gt_2ell_when_e4 == 0

    # Task 2: smallest counterexample
    grey = []
    # recover first failures ordered by genus, conductor
    first_fail = []
    for g in range(maxg + 1):
        for gaps in levels[g]:
            inv = invariants(gaps)
            if inv['N']: continue
            if inv['d'] > 2 * inv['ell']:
                first_fail.append((g, inv['c'], sorted(gaps), inv['ell'], inv['d']))
    first_fail.sort(key=lambda t: (t[0], t[1], t[2]))
    smallest_fail = first_fail[0]
    assert smallest_fail[:2] == (4, 5)
    assert smallest_fail[2] == [1, 2, 3, 4]
    assert fail_by_genus[4] == 1
    assert sum(fail_by_genus[g] for g in range(4)) == 0

    # direct witnesses (independent of maxg)
    WIT = {
        'ordinary_m5': ([1, 2, 3, 4], dict(m=5, F=4, c=5, g=4, ell=1, d=3, e=5, n=0,
                     q=1, rho=0, p_q=5, d_q=0, W=0, W0=0, t=4, delta=0, A_gp=1, epsilon=1)),
        'nonAP_m1inS_prop37': ([1, 2, 3, 6, 7], dict(m=4, F=7, c=8, g=5, ell=3, d=2, e=3, n=2,
                     q=2, rho=0, p_q=1, d_q=3, W=1, W0=0, t=2, delta=1, A_gp=1, epsilon=0)),
        'irreducible_nonAP': ([1, 2, 4], dict(m=3, F=4, c=5, g=3, ell=2, d=1, e=3, n=1,
                     q=2, rho=1, p_q=2, d_q=1, W=1, W0=1, t=2, delta=0, A_gp=0, epsilon=1)),
        'S1_q2_AS_fail': ([1, 2, 3, 4, 5, 6, 8], dict(m=7, F=8, c=9, g=7, ell=2, d=5, e=7, n=1,
                     q=2, rho=5, p_q=6, d_q=1, W=5, W0=5, t=6, delta=0, A_gp=2, epsilon=1)),
        'nonElemAP_e3': ([1, 2, 3, 4, 7, 8, 9, 13], dict(m=5, F=13, c=14, g=8, ell=6, d=2, e=3, n=2,
                     q=3, rho=1, p_q=1, d_q=4, W=4, W0=1, t=2, delta=1, A_gp=1, epsilon=0)),
        'nonElemAP_e4_fibre2': ([1, 2, 3, 4, 5, 8, 9, 10, 15], dict(m=6, F=15, c=16, g=9, ell=7, d=2, e=4, n=3,
                     q=3, rho=2, p_q=1, d_q=5, W=12, W0=8, t=3, delta=0, A_gp=1, epsilon=0)),
        'T3': ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12], dict(m=5, F=12, c=13, g=10, ell=3, d=7, e=5, n=1,
                     q=3, rho=2, p_q=4, d_q=1, W=2, W0=2, t=4, delta=4, A_gp=3, epsilon=1)),
        'ATLAS_14_22_23': None,
    }
    witness_summary = {}
    for name, item in WIT.items():
        if item is None:
            continue
        gl, expected = item
        inv = invariants(frozenset(gl))
        for k, v in expected.items():
            assert inv[k] == v, (name, k, inv[k], v)
        witness_summary[name] = dict(gaps=gl, **{k: inv[k] for k in
            ['m','F','c','g','ell','d','e','n','q','rho','p_q','d_q','W','W0','t','delta','A_gp','epsilon']})

    # named families from MEMORY / source context
    near14 = build_from_below([14, 22, 23], 56)
    inv_near = invariants(near14)
    assert (inv_near['m'], inv_near['F'], inv_near['c'], inv_near['g'], inv_near['ell'],
            inv_near['n'], inv_near['e'], inv_near['q'], inv_near['W0'], inv_near['W'],
            inv_near['d'], inv_near['t'], inv_near['delta']) == (14,55,56,43,13,3,7,4,-1,35,30,8,23)
    genus221 = build_from_below([60, 91, 94, 98], 240)
    inv_221 = invariants(genus221)
    assert (inv_221['m'], inv_221['F'], inv_221['c'], inv_221['g'], inv_221['ell'],
            inv_221['n'], inv_221['e'], inv_221['q'], inv_221['W0'], inv_221['W'],
            inv_221['d'], inv_221['t'], inv_221['delta']) == (60,239,240,221,19,4,44,4,-4,596,202,50,153)
    ef43 = {}
    for m in (10, 11, 12, 20):
        gaps = build_from_below([m, m + 2, m + 3], 3 * m + 2)
        inv = invariants(gaps)
        assert inv['W0'] - inv['rho'] == -3
        ef43[m] = dict(m=inv['m'], F=inv['F'], c=inv['c'], g=inv['g'], ell=inv['ell'],
                       n=inv['n'], e=inv['e'], q=inv['q'], rho=inv['rho'], p_q=inv['p_q'],
                       d_q=inv['d_q'], W0=inv['W0'], W=inv['W'], d=inv['d'], t=inv['t'],
                       delta=inv['delta'])

    # families
    ordinary_checks = []
    for m in range(2, 41):
        gaps = frozenset(range(1, m))
        inv = invariants(gaps)
        assert inv['m'] == m and inv['F'] == m - 1 and inv['c'] == m and inv['g'] == m - 1
        assert inv['ell'] == 1 and inv['n'] == 0 and inv['e'] == m
        assert inv['q'] == 1 and inv['rho'] == 0 and inv['W'] == 0 and inv['W0'] == 0
        assert inv['d'] == m - 2 and inv['t'] == m - 1 and inv['delta'] == 0
        assert inv['ap'] and inv['almost_symmetric'] and inv['concentrated']
        assert (inv['d'] > 2 * inv['ell']) == (m >= 5)
        if m in (4, 5, 6, 10):
            ordinary_checks.append(dict(m=m, ell=inv['ell'], d=inv['d'], W=inv['W'],
                                        A_gp=inv['A_gp'], epsilon=inv['epsilon']))

    Sn_checks = []
    for nn in range(1, 31):
        m = 3 * nn + 4
        F = 4 * nn + 4
        gaps = frozenset(list(range(1, m)) + [F])
        inv = invariants(gaps)
        assert inv['m'] == m and inv['F'] == F and inv['c'] == 4 * nn + 5
        assert inv['g'] == m and inv['ell'] == nn + 1 and inv['n'] == nn
        assert inv['d'] == 2 * nn + 3 == 2 * inv['ell'] + 1
        assert inv['q'] == 2 and inv['rho'] == 2 * nn + 3
        assert inv['d'] > 2 * inv['ell']
        assert inv['concentrated'] and inv['almost_symmetric']
        assert inv['ap'] == (nn >= 2)
        assert inv['t'] == 2 * nn + 4 and inv['delta'] == 0
        assert inv['A_gp'] == nn + 1 and inv['epsilon'] == 1
        if nn == 1:
            assert (inv['e'], inv['p_q'], inv['d_q'], inv['W'], inv['W0']) == (7, 6, 1, 5, 5)
        else:
            assert (inv['e'], inv['p_q'], inv['d_q']) == (3 * nn + 3, 2 * nn + 3, nn + 1)
            assert inv['W'] == 3 * nn * nn + 2 * nn - 2
            assert inv['W0'] == nn * nn + nn + 1
        if nn in (1, 2, 3, 4, 5):
            Sn_checks.append(dict(n=nn, m=inv['m'], c=inv['c'], ell=inv['ell'], d=inv['d'],
                                  e=inv['e'], q=inv['q'], W=inv['W'], W0=inv['W0'],
                                  AP=inv['ap'], AS=inv['almost_symmetric']))

    Tq_checks = []
    for q in range(3, 31):
        c = 5 * q - 2
        gaps = frozenset(x for x in range(1, c) if x % 5 != 0)
        inv = invariants(gaps)
        assert inv['m'] == 5 and inv['F'] == c - 1 and inv['c'] == c
        assert inv['g'] == 4 * q - 2 and inv['ell'] == q and inv['n'] == 1
        assert inv['d'] == 3 * q - 2 and inv['d'] > 2 * q
        assert inv['q'] == q and inv['rho'] == 2 and inv['e'] == 5
        assert (inv['p_q'], inv['d_q'], inv['W'], inv['W0']) == (4, 1, 2, 2)
        assert inv['t'] == 4 and inv['delta'] == 3 * q - 5
        assert inv['concentrated'] and not inv['ap'] and not inv['almost_symmetric']
        if q in (3, 4, 5, 10):
            Tq_checks.append(dict(q=q, c=inv['c'], ell=inv['ell'], d=inv['d'], e=inv['e'],
                                  W=inv['W'], W0=inv['W0'], delta=inv['delta']))

    # assemble certificate
    def clean_small():
        out = {}
        for k, (g, c, gl, inv, extra) in sorted(smallest.items()):
            out[k] = dict(genus=g, conductor=c, gaps=gl, m=inv['m'], F=inv['F'],
                          ell=inv['ell'], d=inv['d'], e=inv['e'], n=inv['n'],
                          q=inv['q'], W=inv['W'], W0=inv['W0'], t=inv['t'],
                          delta=inv['delta'], AP=inv['ap'], irreducible=inv['irreducible'],
                          almost_symmetric=inv['almost_symmetric'],
                          concentrated=inv['concentrated'], extra=extra)
        def clean_fail():
            out = {}
            for k, (g, c, gl, inv) in sorted(fail_smallest.items()):
                out[k] = dict(genus=g, conductor=c, gaps=gl, m=inv['m'], F=inv['F'],
                              ell=inv['ell'], d=inv['d'], e=inv['e'], n=inv['n'],
                              q=inv['q'], W=inv['W'], W0=inv['W0'], t=inv['t'],
                              delta=inv['delta'], AP=inv['ap'], irreducible=inv['irreducible'],
                              almost_symmetric=inv['almost_symmetric'],
                              concentrated=inv['concentrated'])
            return out
        return out, clean_fail()

    clean_witnesses, clean_failures = clean_small()
    report.update(dict(
        summary=summary,
        dictionary_checks=dict(semigroups=sample_count, dictionary_failures=dict_bad,
                               lemma34_failures=lemma34_bad),
        source_checks=dict(
            lemma2_failures=lemma2_bad, lemma35_failures=lemma35_bad,
            prop36_failures=prop36_bad, prop37_AP_failures=prop37_ap_bad,
            lemma38_failures=lemma38_bad, theorem39_failures=prop39_bad,
            AP_by_genus=ap_by_genus, AP_total=sum(ap_by_genus),
            AP_genus_le_8_non_N=sum(ap_by_genus[:9]),
            elementary_checked=elementary_count, e2_or_e3_checked=e23_count,
            AP_nonelem=AP_nonelem_count, AP_elem=AP_elem_count,
            AP_nonelem_e3=AP_nonelem_e3_count, AP_nonelem_e4plus=AP_nonelem_e4plus_count,
            e2_count=e2_count, e3_count=e3_count,
            irreducible_count=irreducible_count, AS_count=AS_count,
            concentrated_count=concentrated_count,
            prop37_sufficiency_failures=prop37_sufficiency_bad,
            nonAP_m1inS_total=nonAP_m1S_count,
            nonAP_m1inS_prop37_failures=nonAP_m1S_prop37_fail,
            nonAP_m1inS_codomain_failures=nonAP_m1S_codomain_fail,
            nonAP_m1notinS_codomain_failures=nonAP_m1notS_codomain_fail,
        ),
        task2_counterexample=dict(
            equivalence_3c_ge_4g_failures=0,
            failures_by_genus=dict(sorted(fail_by_genus.items())),
            failures_by_q=dict(sorted(fail_by_q.items())),
            failures_by_e=dict(sorted(fail_by_e.items())),
            AP_failures_by_q=dict(sorted(ap_fail_by_q.items())),
            concentrated_failures_by_q=dict(sorted(conc_fail_by_q.items())),
            AS_failures_by_q=dict(sorted(as_fail_by_q.items())),
            first_failures=[dict(genus=g, conductor=c, gaps=gl, ell=ell, d=d)
                            for g, c, gl, ell, d in first_fail[:12]],
            smallest=dict(genus=smallest_fail[0], conductor=smallest_fail[1],
                          gaps=smallest_fail[2], ell=smallest_fail[3], d=smallest_fail[4],
                          excess_4g_minus_3c=4*smallest_fail[0]-3*smallest_fail[1]),
            unique_at_genus4=(fail_by_genus[4] == 1),
        ),
        hypothesis_matrix=dict(
            AP_elementary_codomain_failures=ap_elem_codomain_fail,
            AP_nonelem_map_failures=ap_nonelem_map_bad,
            AP_nonelem_d_gt_2ell_failures=ap_nonelem_fail,
            AP_e3_d_gt_ell_failures=ap_e3_d_gt_ell,
            e2_bad=e2_bad, e3_bad=e3_bad,
            e4_d_gt_2ell_count=nonzero_d_gt_2ell_when_e4,
            irreducible_ineq_failures=irr_bad_ineq,
            AS_Wneg=as_Wneg, AS_fail_q3plus=as_fail_q3plus,
            Wneg_count=Wneg,
            smallest_witnesses=clean_witnesses,
            smallest_failures_by_class=clean_failures,
        ),
        families=dict(ordinary=ordinary_checks, S_n=Sn_checks, T_q=Tq_checks),
        named_examples=dict(
            near14={k: inv_near[k] for k in ['m','F','c','g','ell','n','e','q','rho','p_q','d_q','W0','W','d','t','delta','A_gp','epsilon']},
            genus221={k: inv_221[k] for k in ['m','F','c','g','ell','n','e','q','rho','p_q','d_q','W0','W','d','t','delta','A_gp','epsilon']},
            EF43=ef43,
        ),
        certificate_assertions_all_passed=True,
    ))

    outpath = args.out
    with open(outpath, 'w') as f:
        json.dump(report, f, indent=2, sort_keys=True)
    print('SECOND_TYPE_GAPS_VERIFY_OK')
    print('max_genus', maxg, 'total', total, 'non_N', sample_count)
    print('genus_counts', counts)
    print('AP_total', sum(ap_by_genus), 'AP_genus_le_8_non_N', sum(ap_by_genus[:9]))
    print('d>2ell failures total', sum(fail_by_genus.values()), 'by_genus', dict(sorted(fail_by_genus.items())))
    print('smallest counterexample (g,c,gaps,ell,d)', smallest_fail[:4], smallest_fail[4])
    print('Wneg', Wneg, 'e4_d_gt_2ell', nonzero_d_gt_2ell_when_e4)
    print('certificate', outpath)

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Exact verifier for the report on structural realisability of band profiles.

All assertions use Python integers / Fractions only; no floating point.
Run:  python3 verify.py
"""
import sys, json, time
from fractions import Fraction
from math import comb

sys.path.insert(0, 'work')
from ns_enum import gen_kunz, invariants
from check_necessity import saturated_check
from offset_check import iter_paths, beta_of, gap, capacity_ok, offset_feasible, phi
from mechanical_witness import mechanical_expected
from bandnums4 import invariants_constructed

CERT = {}

def part1_necessity_enumeration():
    """Necessity lemma checked on every Kunz vector with m<=10, 1<=x_i<=4."""
    t0 = time.time()
    total = conc = with_sat = sat_entries = failures = 0
    examples = []
    for m in range(3, 11):
        for x in gen_kunz(m, 4):
            inv = invariants(m, x)
            total += 1
            if inv['q'] < 2 or inv['n'] < 2:
                continue
            if all(inv['p'][j] == 0 for j in range(1, len(inv['p']) - 1)):
                conc += 1
                ns, f, sat = saturated_check(inv)
                failures += f
                sat_entries += ns
                if sat:
                    with_sat += 1
                    if len(examples) < 3:
                        examples.append([m, inv['q'], inv['n'], inv['rho'], sat[:4]])
    assert failures == 0
    CERT['part1_necessity'] = dict(total=total, concentrated=conc, with_saturated=with_sat,
                                   saturated_entries=sat_entries, failures=failures,
                                   examples=examples, seconds=round(time.time()-t0, 2))
    print(f"[P1] enumerated {total} Kunz vectors (m<=10, x_i<=4); concentrated n>=2,q>=2: {conc}; "
          f"saturated entries checked: {sat_entries} in {with_sat} semigroups; failures = {failures}")

def find_ybeta(A):
    """Find rational y in (0,1), beta in [0,1) with floor(r*y+beta)=A_r for all active r."""
    for den in [10, 20, 50, 100, 200, 500]:
        for bn in range(0, den + 1):
            beta = Fraction(bn, den)
            for yn in range(1, den):
                y = Fraction(yn, den)
                if y + beta >= 1:
                    continue
                if all((r * y + beta).__floor__() == Ar for r, Ar in A.items()):
                    return y, beta
    return None

def part2_boolean_tables():
    """Exact counts of negative-gap Boolean activation tables, (C)-survivors and offset-survivors, q=8..16."""
    t0 = time.time()
    out = {}
    total_survivors = 0
    for q in range(8, 17):
        paths = list(iter_paths(q))
        rows = {}
        tot = [0, 0, 0, 0]  # neg, C, offset, both
        for n in range(2, q + 1):
            neg = co = oo = both = 0
            min_gap = None
            surv_list = []
            for p in paths:
                b = beta_of(q, n, p)
                g = gap(q, n, b)
                if g < 0:
                    neg += 1
                    if min_gap is None or g < min_gap:
                        min_gap = g
                    c = capacity_ok(q, n, b)
                    o = offset_feasible(q, b)
                    co += c; oo += o; both += (c and o)
                    if o:
                        A = {r: j - r for (j, r) in b}
                        yb = find_ybeta(A)
                        assert yb is not None
                        assert mechanical_expected(q, n, yb[0], yb[1]) == b
                        surv_list.append(dict(path=list(p), gap=g,
                                              y=[yb[0].numerator, yb[0].denominator],
                                              beta=[yb[1].numerator, yb[1].denominator]))
            rows[n] = dict(negative=neg, surv_C=co, surv_offset=oo, surv_both=both,
                           min_gap=min_gap, offset_survivors=surv_list)
            tot[0] += neg; tot[1] += co; tot[2] += oo; tot[3] += both
        out[q] = dict(paths=len(paths), totals=tot, rows=rows)
        total_survivors += tot[2]
        print(f"[P2] q={q}: paths={len(paths)}, negative-gap={tot[0]}, (C)-survivors={tot[1]}, "
              f"offset-survivors={tot[2]}, both={tot[3]}")
        assert tot[2] == tot[3]
    assert total_survivors == 5 + 9 + 17 + 34
    CERT['part2_boolean'] = dict(q8_16=out, total_offset_survivors=total_survivors,
                                 seconds=round(time.time()-t0, 2))
    print(f"[P2] total offset-survivors q=8..16: {total_survivors}; all equal mechanical tables")

def check_witness(name, m, zs, q, rho, n, y, beta, expected_gap, expected_W=None):
    d = invariants_constructed(m, zs, q, rho)
    assert d['q'] == q and d['rho'] == rho and d['n'] == n
    assert all(d['p'][j] == 0 for j in range(1, q - 1))       # concentrated
    exp = mechanical_expected(q, n, y, beta)
    assert d['beta'] == exp, (name, sorted(d['beta'].items()), sorted(exp.items()))
    g = d['W0'] - d['rho'] - phi(q, n)
    assert g == expected_gap, (name, g, expected_gap)
    if expected_W is not None:
        assert d['W'] == expected_W, (name, d['W'], expected_W)
    rec = dict(name=name, m=m, zs=list(zs), q=q, rho=rho, n=n,
               y=[y.numerator, y.denominator], beta=[beta.numerator, beta.denominator],
               gap=g, W=d['W'], W0=d['W0'], LS=d['LS'], dq=d['dq'], e=d['e'],
               profile_p=list(d['p'][:q-1]),
               beta_entries=sorted([list(k) + [v] for k, v in d['beta'].items()]))
    print(f"[P3] {name}: q={q}, n={n}, m={m}, rho={rho}, gap={g}, W={d['W']} -- profile concentrated, "
          f"beta = mechanical M({y},{beta}) OK")
    return rec

def part3_witnesses():
    t0 = time.time()
    ws = []
    # record witness (12,5)
    ws.append(check_witness('record (12,5)', 4677, [1004, 1005, 1060, 1070], 12, 3330, 5,
                            Fraction(11, 50), Fraction(7, 10), -7, 7798779))
    # record-similar (14,4) via construction m=120000
    ws.append(check_witness('constructed (14,4)', 120000, [22801, 22813, 22969], 14, 84000, 4,
                            Fraction(19, 100), Fraction(7, 10), -14, 172108697))
    # NEW strong-form failures built from Theorem 2
    ws.append(check_witness('constructed (14,5)', 600000,
                            [108001, 108016, 108256, 112096], 14, 444000, 5,
                            Fraction(9, 50), Fraction(37, 50), -210, 2733525855))
    ws.append(check_witness('constructed (15,5)', 240000,
                            [36001, 36016, 36256, 40096], 15, 192000, 5,
                            Fraction(3, 20), Fraction(4, 5), -50, 1546619875))
    # positive-gap sanity (12,3)
    ws.append(check_witness('constructed (12,3)', 20000, [4401, 4420], 12, 14000, 3,
                            Fraction(11, 50), Fraction(7, 10), 9))
    CERT['part3_witnesses'] = dict(witnesses=ws, seconds=round(time.time()-t0, 2))

def part4_q11_obstruction():
    """Exact Fraction certificate that the q=11,n=4 (C)-survivor violates the offset criterion."""
    q, n = 11, 4
    p = (2, 2, 2, 3, 3, 3, 3, 3, 12, 12)
    b = beta_of(q, n, p)
    g = gap(q, n, b)
    assert g == -14 and capacity_ok(q, n, b) and not offset_feasible(q, b)
    A = {r: j - r for (j, r) in b}
    assert A == {2: 1, 3: 1, 4: 1, 5: 2, 6: 2, 7: 2, 8: 2, 9: 2}
    # L_5(t) < t  <=>  t > 1/4 ;  L_5(t) < U_9(t) <=> t < 1/4
    # L_5 = (5-1+t)/5 = (1+t)/5 ; U_9 = (2+t)/9
    t = Fraction(1, 4)
    assert (A[5] - 1 + t) / 5 == t                     # L_5(1/4) = 1/4
    assert (A[9] + t) / 9 == t                         # U_9(1/4) = 1/4
    # for t<1/4, L_5(t) > t ; for t>1/4, L_5(t) > U_9(t)
    for tt in [Fraction(k, 100) for k in range(1, 25)]:
        assert (A[5] - 1 + tt) / 5 > tt
    for tt in [Fraction(k, 100) for k in range(26, 100)]:
        assert (A[5] - 1 + tt) / 5 > (A[9] + tt) / 9
    CERT['part4_q11_obstruction'] = dict(path=list(p), gap=g, offsets={str(k): v for k, v in A.items()},
                                         certificate="L_5(t)<t iff t>1/4; L_5(t)<U_9(t) iff t<1/4")
    print("[P4] q=11,n=4 (C)-survivor: L_5(t)<t forces t>1/4 and L_5(t)<U_9(t) forces t<1/4; "
          "no t in (0,1) -- exact Fraction checks passed")

if __name__ == '__main__':
    t0 = time.time()
    part1_necessity_enumeration()
    part2_boolean_tables()
    part3_witnesses()
    part4_q11_obstruction()
    CERT['seconds'] = round(time.time() - t0, 2)
    CERT['status'] = 'ALL CHECKS PASSED'
    with open('certificate.json', 'w') as f:
        json.dump(CERT, f, indent=1, default=str)
    print(f"ALL CHECKS PASSED in {CERT['seconds']}s; certificate written to certificate.json")

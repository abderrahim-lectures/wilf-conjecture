#!/usr/bin/env python3
"""Exact independent verification that the two non-k5 small-q survivors at
t=27 (K3_SURV and K4DH_SURV at q=41) cannot yield a Wilf-negative semigroup.

All arithmetic is exact Python integers. No floating point.
"""
from collections import Counter
import sys, os

# independent admissibility predicate (cross-checked against baseline)
def admissible(q, a, b, c):
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def pair_data(lam, q):
    mult = Counter(lam)
    supp = sorted(mult)
    Pa = Pp = 0
    occ_by_val = {}
    occ_decomp = {c: 0 for c in supp}
    zero_targets = 0
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            any_ok = False
            pos_ok = False
            for c in [0] + supp:
                if admissible(q, a, b, c):
                    if c == 0:
                        any_ok = True
                        zero_targets += occ
                    else:
                        any_ok = True
                        pos_ok = True
                        occ_decomp[c] += occ
            if any_ok: Pa += occ
            if pos_ok: Pp += occ
    Zpos = sum(min(mult[c], occ_decomp[c]) for c in supp)
    return dict(h=len(lam), Pany=Pa, Ppos=Pp, mult=dict(mult), supp=supp,
                occ_decomp=occ_decomp, Zpos=Zpos, zero_targets=zero_targets)

def B4_at(m, data):
    h, Pa, Pp, Zp = data['h'], data['Pany'], data['Ppos'], data['Zpos']
    return min(Pa, Pp + m - 1 - h, (m - 1 - h) + Zp)

def check_survivor(name, q, A, mu, q_delta_min_rho=41, verbose=True):
    lam = [q - a for a in A] + list(mu)
    lam = [x for x in lam if x > 0]
    data = pair_data(lam, q)
    if verbose:
        print(f"--- {name}: q={q} A={A} mu={mu}")
        print(f"  lambda={sorted(lam)} h={data['h']} Pany={data['Pany']} Ppos={data['Ppos']} Zpos={data['Zpos']}")
        print(f"  occ_decomp={data['occ_decomp']}")
    # verify exact matches with prior sq_t27.out values
    if name == 'K3_SURV':
        assert (data['h'], data['Pany'], data['Ppos'], data['Zpos']) == (10, 15, 6, 6)
    if name == 'K4DH_SURV':
        assert (data['h'], data['Pany'], data['Ppos'], data['Zpos']) == (11, 15, 8, 8)
    # Compute minimum of m*Delta - B4(m)*(q+Delta) over m >= max(20,h+1), until positivity
    Delta = 2*q + 27
    vals = []
    m0 = max(20, data['h'] + 1)
    for m in range(m0, 501):
        b4 = B4_at(m, data)
        val = m * Delta - b4 * (q + Delta)
        vals.append((m, b4, val))
    neg_m = [m for (m, b4, val) in vals if val < 0]
    if verbose:
        print(f"  B4-based negative m in [{m0},500]: {neg_m}; values:", [(m, b4, val) for (m, b4, val) in vals if m <= 22])
    # tail: B4 <= Pany fixed; check positivity at m=501 and increasing
    assert 501 * Delta - data['Pany'] * (q + Delta) > 0
    if name == 'K3_SURV':
        # order-3 closure hypotheses: top two deficits q-2, q-2; other max M=20
        A1, A2, A3 = A
        M = max([q - A3] + list(mu))
        assert M == 20
        assert q - A1 - A2 - 1 > M and q - 2 * A1 - 1 > M
        # closure => u+v=0, 2u=v, 3u=0 mod m => 3 | m
        # m = 20 is not divisible by 3, so impossible; m >= 21 gives B4 = 15 and W > 0.
        assert 20 % 3 != 0
        assert neg_m == [20], neg_m
        assert all(b4 == 15 for (m, b4, val) in vals if m >= 21)
        assert 21 * Delta - 15 * (q + Delta) == 39 > 0
        print("  OK: K3_SURV killed: closure forces 3|m; m=20 excluded; m>=21 B4=15 => W>=39+rho>0")
    if name == 'K4DH_SURV':
        assert set(neg_m) <= {20}, neg_m
        # at m=20: B4=15 but collision of (21,39) occurrences on the unique value-20 target reduces D
        occ = data['occ_decomp']
        assert data['mult'][20] == 1
        # number of occurrences admissible to value 20
        assert occ[20] >= 2
        # exact integral max-flow B_match at m=20 must be 14
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from maxflow_bound import match_bound
        bmatch, detail = match_bound(lam, q, 20)
        print(f"  m=20 exact B_match max-flow = {bmatch}; (21,39) targets:",
              [row for row in detail if row[0]==21 and row[1]==39])
        assert bmatch == 14, bmatch
        assert 20 * Delta - 14 * (q + Delta) == 80 > 0
        print("  OK: K4DH_SURV killed: m=20 D<=14 => W>=80+rho>0; m>=21 B4=15 => W>=39+rho>0")

if __name__ == '__main__':
    # cross-check admissibility with baseline on relevant range
    import importlib.util, os
    base = os.path.join(os.path.dirname(__file__), '..', '..', '..', 'smxy17dm3', 'm7', 'baseline', 'classify_t8.py')
    # fall back to relative from repo .ultramath path
    base = os.path.abspath(base)
    assert os.path.exists(base), base
    spec = importlib.util.spec_from_file_location('classify_t8_base', base)
    bt = importlib.util.module_from_spec(spec); spec.loader.exec_module(bt)
    cnt = 0
    for q in range(2, 16):
        for a in range(1, q):
            for b in range(a, q):
                for c in range(0, q):
                    assert admissible(q, a, b, c) == bt.admissible(q, a, b, c)
                    cnt += 1
    for q in (41,):
        vals = sorted(set(range(1, 40)) | set(range(q-25, q)))
        for i, a in enumerate(vals):
            for b in vals[i:]:
                for c in vals:
                    assert admissible(q, a, b, c) == bt.admissible(q, a, b, c)
                    cnt += 1
    print(f"admissibility cross-check OK ({cnt} triples)")
    check_survivor('K3_SURV', 41, (2,2,21), (3,2,2,1,1,1,1))
    check_survivor('K4DH_SURV', 41, (2,20,20,21), (2,1,1,1,1,1,1))
    print("ALL T27 SURVIVOR CHECKS PASSED")

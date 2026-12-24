#!/usr/bin/env python3
"""Exact verifier for Task 4: sharpness and boundary examples.

Records:
  * smallest boundary a2=(c+m)/3 and near-boundary examples;
  * threshold saturations m=floor(T(e)) for e=10,11,12 and the smallest
    integer multiplicities above T(e) (m=33 at e=10 is minimal possible);
  * equality classification for Prop 2.2(b) (m=e(e+1)/2 only e=2);
  * tests on two-generated, MED, near-miss and concentrated families.
"""
import json, os, sys
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from semigroup_core import Semigroup, semigroups_by_genus


def T(e):
    return Fraction(32 * e * e + 20 * e - 125, 100)


def union_semigroup(gens, conductor):
    """Exact S = <gens> union [conductor,infty) via Apéry."""
    S0 = Semigroup(gens=sorted(gens))
    if S0.c <= conductor:
        return S0
    m = S0.m
    G = set(gens)
    G.update(range(conductor, conductor + m))
    return Semigroup(gens=sorted(G))


def main():
    # 1. Boundary statistics over genus <= 13
    ss = semigroups_by_genus(13)
    boundary = []
    dcounts = {}
    examples = {}
    for S in ss:
        if S.c == 0 or S.e < 2:
            continue
        inv = S.invariants()
        a2 = inv['a2']
        d = 3 * a2 - (S.c + S.m)
        dcounts[d] = dcounts.get(d, 0) + 1
        if d == 0:
            boundary.append(dict(genus=S.genus, gens=S.P, m=S.m, c=S.c,
                                 q=inv['q'], rho=inv['rho'], a2=a2,
                                 ell=inv['ell'], W=inv['W']))
        if d in (0, 1, 2, -1) and d not in examples:
            pass
    # minimal genus for d in {0,1,2,-1}
    min_genus = {}
    for target in (0, 1, 2, -1):
        best = None
        for S in ss:
            if S.c == 0 or S.e < 2:
                continue
            inv = S.invariants()
            d = 3 * inv['a2'] - (S.c + S.m)
            if d == target:
                rec = (S.genus, S.m, S.c, sorted(S.P), inv['a2'], inv['q'], inv['rho'])
                if best is None or rec < best:
                    best = rec
        min_genus[str(target)] = best
    # boundary failure counts for Prop 2.1 (exact)
    b_fail = 0
    b_pass = 0
    for rec in boundary:
        S = Semigroup(gens=rec['gens'])
        D = S.s3_data()
        U = set(D['A']) | set(D['A1A1']) | set(D['A1A2'])
        if U == set(range(S.m)):
            b_pass += 1
        else:
            b_fail += 1

    # 2. Prop 2.2(b) equality analysis under strict large-a2 hypothesis.
    # e>=7 excluded by ordered-difference count; e=3..6 exhaustive residues.
    equality_res = {}
    for e in range(2, 8):
        m = e * (e + 1) // 2
        q1 = e - 1
        cnt = 0
        if e <= 6:
            for A1 in combinations(range(1, m), q1):
                A = set([0]) | set(A1)
                seen = set()
                ok = True
                for i, a in enumerate(A1):
                    for b in A1[i:]:
                        s = (a + b) % m
                        if s in seen or s in A:
                            ok = False
                            break
                        seen.add(s)
                    if not ok:
                        break
                if ok and len(seen) == q1 * (q1 + 1) // 2:
                    cnt += 1
        # difference-count obstruction for e>=7:
        # (e-1)(e-2) <= m-1 = e(e+1)/2 - 1  <=> e^2-7e+6 <= 0 <=> e<=6
        diff_ok = ((e - 1) * (e - 2) <= m - 1)
        equality_res[str(e)] = dict(m=m, perfect_A1_count=(cnt if e <= 6 else None),
                                    diff_count_allows=bool(diff_ok))
    assert equality_res['2']['perfect_A1_count'] == 2
    for e in range(3, 7):
        assert equality_res[str(e)]['perfect_A1_count'] == 0
    for e in range(7, 8):
        assert not equality_res[str(e)]['diff_count_allows']
    # actual equality semigroups e=2: <3,a> for a>=4, 3 not dividing a
    eq_semis = []
    for a in [4, 5, 7, 8, 10, 11, 13, 14]:
        S = Semigroup(gens=[3, a])
        inv = S.invariants()
        assert S.e == 2 and S.m == 3
        assert 3 * inv['a2'] > S.c + S.m
        eq_semis.append(dict(gens=S.P, m=S.m, c=S.c, a2=inv['a2'], q=inv['q'], W=inv['W']))

    # 3. Quadratic threshold boundary examples (already in verify_branch_split)
    cases = [
        (10, 32, [2, 3, 9, 15, 16, 19, 24, 26, 31]),
        (10, 33, [3, 5, 6, 11, 15, 16, 18, 22, 24]),
        (10, 34, [4, 8, 9, 15, 16, 18, 19, 25, 30]),
        (11, 39, [3, 6, 13, 21, 22, 23, 26, 27, 35, 38]),
        (11, 40, [6, 7, 10, 15, 17, 22, 23, 25, 26, 33]),
        (12, 47, [11, 12, 14, 16, 18, 20, 21, 34, 35, 45, 46]),
    ]
    thresh = []
    for e_exp, m, R in cases:
        gens = [m] + [2 * m + r for r in R]
        S = Semigroup(gens=sorted(gens))
        inv = S.invariants()
        thresh.append(dict(e=S.e, m=m, a2=inv['a2'], c=S.c, q=inv['q'],
                           rho=inv['rho'], ell=inv['ell'], W0=inv['W0'], W=inv['W'],
                           T=str(T(S.e)), excess=str(Fraction(m) - T(S.e)),
                           is_floor_T=bool(m == int(T(S.e))),
                           above_T=bool(Fraction(m) > T(S.e)),
                           P=S.P))
    # minimal multiplicity above T(e) over all e>=10 is 33, at e=10:
    assert int(T(10)) == 32 and T(10) == Fraction(131, 4)
    for e in range(10, 50):
        assert T(e) >= T(10)
        assert -((-T(e).numerator) // T(e).denominator) >= 33 or int(T(e)) >= 32
    # 4. Families.
    fams = []
    # two-generated <m,a>: branch criterion a(4-m)>1
    for m, a in [(2, 5), (3, 7), (4, 5), (5, 7), (6, 7), (7, 9)]:
        S = Semigroup(gens=[m, a])
        inv = S.invariants()
        d = 3 * inv['a2'] - (S.c + S.m)
        assert (d > 0) == (a * (4 - m) > 1)
        fams.append(dict(family='two_gen', gens=S.P, m=m, a2=inv['a2'], c=S.c,
                         q=inv['q'], e=S.e, ell=inv['ell'], W=inv['W'],
                         d=d, branch=('large' if d > 0 else 'complementary')))
    # maximal embedding dimension S={0} union [m,infty)
    for m in [4, 10, 50, 100]:
        S = Semigroup(gens=list(range(m, 2 * m)))
        inv = S.invariants()
        assert S.e == m and inv['a2'] == m + 1 and S.c == m
        assert 3 * inv['a2'] > 2 * S.m
        fams.append(dict(family='MED', m=m, e=S.e, c=S.c, a2=inv['a2'],
                         q=inv['q'], ell=inv['ell'], W=inv['W'],
                         ratio_m_over_T=str(Fraction(m) / T(m)) if m >= 10 else None))
    # shifted/concentrated depth-6 sharp family D=2: m=61,a=71,c=325
    S = union_semigroup([61, 71], 325)
    inv = S.invariants()
    fams.append(dict(family='concentrated_q6_sharp_D2', m=S.m, c=S.c, q=inv['q'],
                     rho=inv['rho'], ell=inv['ell'], n=inv['n'], W0=inv['W0'],
                     W=inv['W'], a2=inv['a2'], W0_minus_rho=inv['W0'] - inv['rho']))
    # negative W0 witnesses
    for name, gens, cond in [
        ('witness_14_22_23_56', [14, 22, 23], 56),
        ('witness_60_91_94_98_240', [60, 91, 94, 98], 240),
        ('witness_19_26_27_90', [19, 26, 27], 90),
    ]:
        S = union_semigroup(gens, cond)
        inv = S.invariants()
        fams.append(dict(family=name, m=S.m, c=S.c, q=inv['q'], rho=inv['rho'],
                         ell=inv['ell'], n=inv['n'], W0=inv['W0'], W=inv['W'],
                         a2=inv['a2'], d=3 * inv['a2'] - S.c - S.m))

    print('boundary equality count genus<=13:', len(boundary),
          'Prop2.1 pass/fail:', b_pass, b_fail)
    print('min genus by d=3a2-(c+m):', min_genus)
    print('Prop2.2b equality residues:', equality_res)
    print('e=2 equality examples:', eq_semis)
    print('threshold examples:', thresh)
    print('families:', fams[:6], '...')
    cert = dict(boundary_equality_count=len(boundary), prop21_pass=b_pass,
                prop21_fail=b_fail, min_genus_by_d=min_genus,
                d_counts={str(k): v for k, v in sorted(dcounts.items())},
                equality_2_2b=equality_res, equality_e2_examples=eq_semis,
                threshold_examples=thresh, families=fams)
    outp = os.path.join(HERE, 'certificate_sharpness.json')
    with open(outp, 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print('WROTE', outp)
    print('SHARPNESS_VERIFY_OK')


if __name__ == '__main__':
    main()

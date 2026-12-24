#!/usr/bin/env python3
"""Exact tests of S4 (Cisto et al. 2019) monomial-ideal statements:
Lemma 4.5, Theorem 4.7, Lemma 4.8, Proposition 4.10, Proposition 7.1,
on exhaustive small boxes of zero-dimensional monomial ideals, plus the
monomial semigroup of Example 4.6 and small monomial GNS in N^2.

Exact integer arithmetic only.  Writes certificates/s4_monomial_cert.json.
"""
import os, sys, json, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *

HERE = os.path.dirname(os.path.abspath(__file__))

def all_antichains(vectors):
    vectors = sorted(set(vectors))
    out = []
    n = len(vectors)
    def rec(i, cur):
        if i == n:
            out.append(tuple(sorted(cur)))
            return
        rec(i + 1, cur)
        v = vectors[i]
        ok = True
        for u in cur:
            if is_divisible(v, u) or is_divisible(u, v):
                ok = False; break
        if ok:
            cur.append(v); rec(i + 1, cur); cur.pop()
    rec(0, [])
    return out

def mixed_vectors_in_box(a, d):
    """Vectors u with 0 <= u_i < a_i and support size >= 2."""
    allv = list(monomials_in_box(a))
    return [u for u in allv if sum(1 for x in u if x > 0) >= 2]

def enumerate_zero_dim_ideals(d, B):
    """All zero-dimensional monomial ideals in k[x_1,...,x_d] whose pure-power
    bounds a_i = min{a: x_i^a in I} satisfy a_i <= B.

    Every such ideal is uniquely gens = {a_i e_i : i} union M, where M is an
    antichain of mixed vectors with 0 <= u_i < a_i."""
    out = []
    if d == 1:
        for a1 in range(1, B + 1):
            out.append((((a1,),), (a1,)))
        return out
    for a in product(*([range(1, B + 1)] * d)):
        pure = [tuple(a[i] if j == i else 0 for j in range(d)) for i in range(d)]
        mixed = mixed_vectors_in_box(a, d)
        for M in all_antichains(mixed):
            gens = minimise(tuple(pure) + tuple(M))
            # verify pure bounds really a
            if pure_bounds(gens, d) != tuple(a):
                raise AssertionError("pure bound mismatch")
            out.append((gens, tuple(a)))
    return out

def test_ideal(I, d):
    r = verify_S4_monomial(I, d)
    # unit/zero ideal edge cases excluded by zero-dimensional enumeration
    assert r['thm47_holds'], r
    assert r['prop410_holds'], r
    assert r['lem48_holds'], r
    assert r['I2_eq_IJ'] == r.get('I2_eq_IJ', False)
    if r['I2_eq_IJ']:
        assert r['prop71_holds'], r
    return r

def main():
    cert = dict(description="Exact S4 monomial-ideal statement tests",
                source="sources/generalized-wilf-gns-2019.txt",
                locators=dict(
                    Lemma45="lines 514-515",
                    Theorem47="lines 533-535",
                    Lemma48="lines 610-611",
                    Proposition410="lines 667-668",
                    Proposition71="lines 903-908",
                    Example46="lines 547-554",
                    Example72="lines 910-916"))
    summary = dict(ideals_tested=0, thm47_holds=0, prop410_holds=0,
                   lem48_holds=0, I2_eq_IJ_count=0, prop71_holds=0,
                   by_d={}, min_margin=dict(), sha256_records=[])

    all_records = []
    for d, B in [(1, 8), (2, 6), (3, 3)]:
        ideals = enumerate_zero_dim_ideals(d, B)
        byd = dict(count=len(ideals), B=B, I2_eq_IJ=0, eq47=0,
                   complete_intersections=0, min_lem48_margin=None,
                   min_thm47_margin=None)
        for I, aa in ideals:
            r = test_ideal(I, d)
            summary['ideals_tested'] += 1
            summary['thm47_holds'] += int(r['thm47_holds'])
            summary['prop410_holds'] += int(r['prop410_holds'])
            summary['lem48_holds'] += int(r['lem48_holds'])
            if r['I2_eq_IJ']:
                summary['I2_eq_IJ_count'] += 1
                summary['prop71_holds'] += int(r['prop71_holds'])
                byd['I2_eq_IJ'] += 1
            if r['prop410_equality']:
                byd['eq47'] += 1
            if r['complete_intersection']:
                byd['complete_intersections'] += 1
            m48 = r['lem48_rhs'] - r['lem48_lhs']
            m47 = r['thm47_rhs'] - r['thm47_lhs']
            byd['min_lem48_margin'] = m48 if byd['min_lem48_margin'] is None else min(byd['min_lem48_margin'], m48)
            byd['min_thm47_margin'] = m47 if byd['min_thm47_margin'] is None else min(byd['min_thm47_margin'], m47)
            all_records.append(r)
        summary['by_d'][str(d)] = byd
        summary['min_margin']['lem48_d%d' % d] = byd['min_lem48_margin']
        summary['min_margin']['thm47_d%d' % d] = byd['min_thm47_margin']

    # Source Example 4.6: I = all monomials of degree >= 4 in k[x,y], minimal
    # ideal generators = all degree-4 monomials.  S = {0} ∪ exp(I).
    I46 = minimise([(4 - j, j) for j in range(5)])
    r46 = verify_S4_monomial(I46, 2)
    assert r46['ell_R_I'] == 10 and r46['ell_I_I2'] == 26, r46
    assert r46['thm47_holds'] and not r46['complete_intersection']
    # S minimal semigroup generators = monomials in I \ I^2 = degrees 4..7:
    # counts C(4+1,1)+...+C(7+1,1)=5+6+7+8=26, matching e(S)=ell(I/I^2).
    e46 = sum(dg + 1 for dg in range(4, 8))
    assert e46 == 26
    cert['example46'] = dict(I=list(I46), ell_R_I=r46['ell_R_I'],
                             ell_I_I2=r46['ell_I_I2'], e_S=e46,
                             c_S_lhs=2 * r46['ell_R_I'], complete_intersection=False)

    # Source Example 7.2: I=<x^5,x^3y^3,y^5>, J=<x^5,y^5>
    I72 = minimise([(5, 0), (3, 3), (0, 5)])
    r72 = verify_S4_monomial(I72, 2)
    assert r72['ell_R_I'] == 21 and r72['ell_I_I2'] == 46 and r72['ell_R_J'] == 25
    assert r72['I2_eq_IJ'] and r72['prop71_holds']
    cert['example72'] = {k: r72[k] for k in ('ell_R_I', 'ell_I_I2', 'ell_R_J', 'I2_eq_IJ',
                                             'prop71_lhs', 'prop71_mid', 'prop71_holds',
                                             'lem48_lhs', 'lem48_rhs', 'lem48_holds')}

    # Small monomial semigroups in N^2: all zero-dimensional monomial ideals
    # with ell(R/I) <= 7 (genus g = ell(R/I) - 1 <= 6), all are monomial
    # semigroups S={0} ∪ exp(I) with n(S)=1 by Prop 4.3.  Check dictionaries.
    mono_semigroups = []
    for I, aa in enumerate_zero_dim_ideals(2, 5):
        ellRI = length_R_mod_I(I, 2)
        if ellRI <= 7:
            ellII2 = length_I_mod_I2(I, 2)
            # Reconstruct S = {0} ∪ exp(I); holes = nonzero not in exp(I).
            # exp(I) up to pure bounds / check membership on finite set.
            cS = ellRI
            holes = []
            for u in monomials_in_box((cS + 2, cS + 2)):
                if u == (0, 0):
                    continue
                if not any(is_divisible(u, g) for g in I):
                    # check if hole: should have total degree < something
                    holes.append(u)
            # Keep only bounded holes; verify C(S)=holes∪{0} size cS, n=1
            # Compute all x with x <= some hole
            Cset = {(0, 0)}
            for h in holes:
                for x in monomials_in_box((h[0] + 1, h[1] + 1)):
                    Cset.add(x)
            # Filter holes to those in Cset and not S: should be exactly all Cset\{0}
            # Actually for monomial semigroup I, holes are complement of exp(I),
            # and C(S)=holes∪{0}; determine finite holes by box of pure bounds.
            pure = pure_bounds(I, 2)
            holes2 = []
            for u in monomials_in_box((pure[0] + 2, pure[1] + 2)):
                if u == (0, 0):
                    continue
                if not any(is_divisible(u, g) for g in I):
                    # hole; ensure it is <= some hole (it is itself)
                    holes2.append(u)
            # remove dominated? no, holes all
            # C(S) = downclosure of holes2 union {0}; count should be g+1 = ellRI
            C2 = {(0, 0)}
            for h in holes2:
                for x in monomials_in_box((h[0] + 1, h[1] + 1)):
                    C2.add(x)
            # S∩C2 should be {(0,0)} only (n(S)=1); otherwise I not monomial semigroup
            N2 = [x for x in sorted(C2) if x != (0, 0) and any(is_divisible(x, g) for g in I)]
            # N(S) = S∩C(S); here S nonzero = exp(I)
            if N2:
                continue
            assert len(C2) == ellRI, (I, len(C2), ellRI)
            assert ellRI == len(holes2) + 1
            assert ellRI >= 1
            # S minimal generators count = ell(I/I^2)
            rec = dict(I=list(I), c=ellRI, e=ellII2,
                       d_times_c=2 * ellRI, generalized_wilf_holds=(2 * ellRI <= ellII2),
                       genus=len(holes2), n_S=1)
            mono_semigroups.append(rec)
    summary['monomial_gns_d2_c_le_7'] = len(mono_semigroups)
    summary['monomial_gns_all_hold'] = all(x['generalized_wilf_holds'] for x in mono_semigroups)
    assert summary['monomial_gns_all_hold']
    # example 4.6 should appear among them (c=10 not <=7, so separate)
    cert['monomial_gns_d2_c_le_7'] = mono_semigroups

    # record hash of all records (compact projection)
    proj = [dict(I=r['I'], d=r['d'], ell_R_I=r['ell_R_I'], ell_I_I2=r['ell_I_I2'],
                 pure_bounds=r['pure_bounds'], I2_eq_IJ=r['I2_eq_IJ'],
                 complete_intersection=r['complete_intersection'],
                 lem48=(r.get('lem48_lhs'), r.get('lem48_rhs')),
                 prop71=(r.get('prop71_lhs'), r.get('prop71_mid')) if r['I2_eq_IJ'] else None)
            for r in all_records]
    cert['summary'] = summary
    cert['records_sha256'] = sha256_json(proj)
    cert['records_count'] = len(proj)
    os.makedirs(os.path.join(HERE, 'certificates'), exist_ok=True)
    with open(os.path.join(HERE, 'certificates', 's4_monomial_cert.json'), 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print(json.dumps(summary, indent=1, sort_keys=True))
    print('records_sha256', cert['records_sha256'])
    print('CERT_OK')

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Task 2: d=1 specialization of S4 and generalized-Wilf inequality on ALL
numerical semigroups of genus <= 13, exact census.

Exact integer arithmetic only.  Writes certificates/d1_genus13_cert.json.
"""
import os, sys, json, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *

HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    levels, counts = enumerate_numerical_semigroups_by_genus(13)
    # independent Kunz count check for genus <=13
    kunz_counts = [0] * 14
    for m in range(2, 15):
        x = [0] * m
        def rec(i, s):
            if s > 13: return
            if i == m:
                kunz_counts[s] += 1; return
            for v in range(1, 14 - s + 1):
                ok = True; x[i] = v
                for a in range(1, i // 2 + 1):
                    if x[a] + x[i - a] < v: ok = False; break
                if ok:
                    for a in range(1, i + 1):
                        if a + i >= m and x[a] + x[i] + 1 < x[a + i - m]:
                            ok = False; break
                if ok: rec(i + 1, s + v)
            x[i] = 0
        rec(1, 0)
    assert kunz_counts[1:] == [counts[g] for g in range(1, 14)], (kunz_counts, counts)
    assert counts[0] == 1 and sum(counts.values()) == 2414

    recs = []
    # S = N genus 0 separately (no holes)
    Nrec = dict(g=0, gaps=[], m=1, c=0, q=0, rho=0, e=1, ell=0, n=0,
                dq=0, p_q=0, W0=0, W=0,
                monomial_semigroup=True, canonical=dict(
                    generators=[1], ell_R_I=1, ell_I_I2=1,
                    S4_c=0, S4_n=0, S4_e=1, lemma45_holds=True,
                    thm47_lhs=1, thm47_rhs=1, prop410_holds=True,
                    prop71_holds=True))
    recs.append(Nrec)
    stats = dict(total_non_N=0, generalized_wilf_holds=0, generalized_wilf_fail=0,
                 monomial_semigroups=0, lemma45_e_holds=0, lemma45_c_holds=0,
                 lemma45_both_holds=0, e_eq_m_count=0, c_eq_m_count=0,
                 thm47_d1_lhs_le_rhs=0, prop410_d1_holds=0,
                 prop71_d1_holds=0, completion_holds=0,
                 min_W=10**9, min_W0=10**9,
                 by_genus={})
    equality_W = []
    for g in range(1, 14):
        bg = dict(count=counts[g], monomial_semigroups=0, generalized_wilf_holds=0,
                  lemma45_both=0, completion_holds=0, minW=None, minW0=None,
                  e_eq_m=0, c_eq_m=0)
        for gaps in levels[g]:
            S = semigroup_from_gaps(gaps)
            # canonical d=1 monomial ideal I_S = <x^alpha: alpha in S\{0}> = (x^m)
            can = canonical_d1_ideal(S)
            # S4 d=1 dictionary: c_S4 = c, n_S4 = ell, e_S4 = e
            genwilf = (S['e'] * S['ell'] >= S['c'])
            # Lemma 4.5 claims e=ell(I/I^2), c=ell(R/I) for monomial semigroup
            mono = (S['ell'] == 1)
            lem_e = (S['e'] == can['ell_I_I2'])
            lem_c = (S['c'] == can['ell_R_I'])
            # d=1 Thm 4.7 on canonical ideal
            thm47 = (1 * can['ell_R_I'] <= can['ell_I_I2'])
            # d=1 Prop 4.10: equality iff complete intersection. In k[x] every
            # zero-dim monomial ideal is principal -> complete intersection.
            prop410 = ((1 * can['ell_R_I'] == can['ell_I_I2']) == True)
            # d=1 Prop 7.1: a_1=m, J=(x^m), I^2=I J; identity 0=0
            prop71 = (can['ell_I_I2'] - 1 * can['ell_R_I'] ==
                      can['ell_R_I'] - can['ell_R_I'])
            # completion inequality equivalence on this S (when n ell < c)
            nL = S['n'] * S['ell']
            if nL < S['c']:
                comp = (S['ell'] * S['W0'] >= (S['ell'] - S['q']) * (nL - S['c']))
            else:
                comp = True
            assert comp == (S['W'] >= 0), (S, comp)
            stats['total_non_N'] += 1
            stats['generalized_wilf_holds'] += int(genwilf)
            stats['generalized_wilf_fail'] += int(not genwilf)
            stats['monomial_semigroups'] += int(mono)
            stats['lemma45_e_holds'] += int(lem_e)
            stats['lemma45_c_holds'] += int(lem_c)
            stats['lemma45_both_holds'] += int(lem_e and lem_c)
            stats['e_eq_m_count'] += int(S['e'] == S['m'])
            stats['c_eq_m_count'] += int(S['c'] == S['m'])
            stats['thm47_d1_lhs_le_rhs'] += int(thm47)
            stats['prop410_d1_holds'] += int(prop410)
            stats['prop71_d1_holds'] += int(prop71)
            stats['completion_holds'] += int(comp)
            stats['min_W'] = min(stats['min_W'], S['W'])
            stats['min_W0'] = min(stats['min_W0'], S['W0'])
            bg['generalized_wilf_holds'] += int(genwilf)
            bg['monomial_semigroups'] += int(mono)
            bg['lemma45_both'] += int(lem_e and lem_c)
            bg['completion_holds'] += int(comp)
            bg['e_eq_m'] += int(S['e'] == S['m'])
            bg['c_eq_m'] += int(S['c'] == S['m'])
            bg['minW'] = S['W'] if bg['minW'] is None else min(bg['minW'], S['W'])
            bg['minW0'] = S['W0'] if bg['minW0'] is None else min(bg['minW0'], S['W0'])
            if S['W'] == 0:
                equality_W.append(dict(g=g, gaps=sorted(gaps), m=S['m'], c=S['c'],
                                       e=S['e'], ell=S['ell'], q=S['q']))
            recs.append(dict(g=g, gaps=sorted(gaps), m=S['m'], c=S['c'], q=S['q'],
                             rho=S['rho'], e=S['e'], ell=S['ell'], n=S['n'],
                             p_q=S['p_q'], alpha=S['alpha'], dq=S['dq'],
                             W0=S['W0'], W=S['W'],
                             monomial_semigroup=mono,
                             canonical=dict(ell_R_I=can['ell_R_I'],
                                            ell_I_I2=can['ell_I_I2'],
                                            lemma45_e=lem_e, lemma45_c=lem_c,
                                            thm47=thm47, prop410=prop410,
                                            prop71=prop71)))
        stats['by_genus'][str(g)] = bg
    assert stats['generalized_wilf_fail'] == 0
    # sanity: monomial numerical semigroups are exactly ordinary T_{m,1}:
    assert stats['monomial_semigroups'] == 13
    assert stats['c_eq_m_count'] == 13
    # e=m holds for MED semigroups (398 among genus<=13), not only monomial ones;
    # both Lemma 4.5 equalities hold exactly for the 13 monomial/ordinary ones.
    assert stats['e_eq_m_count'] == 398
    assert stats['lemma45_both_holds'] == 13
    cert = dict(description="d=1 specialization and genus<=13 exact census",
                source="sources/generalized-wilf-gns-2019.txt",
                locators=dict(Definition1_6="lines 131-141",
                              GeneralizedWilf="lines 207-210",
                              Lemma45="lines 514-515",
                              Theorem47="lines 533-535",
                              Proposition410="lines 667-668",
                              Proposition71="lines 903-908"),
                genus_counts=counts, kunz_counts=kunz_counts,
                stats=stats, equality_W=equality_W,
                records_count=len(recs),
                records_sha256=sha256_json(recs))
    os.makedirs(os.path.join(HERE, 'certificates'), exist_ok=True)
    with open(os.path.join(HERE, 'certificates', 'd1_genus13_cert.json'), 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print(json.dumps({k: v for k, v in stats.items() if k != 'by_genus'}, indent=1, sort_keys=True))
    print('equality_W count', len(equality_W))
    print('records_sha256', cert['records_sha256'])
    print('D1_GENUS13_OK')

if __name__ == '__main__':
    main()

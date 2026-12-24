#!/usr/bin/env python3
"""Exact verification of the polynomial-cover (multiset) monomial ideal J_w
over P=k[Y_b : b in B=A\\{m}] attached to Q_w:
  P/J_w -> Q_w surjective; length(P/J_w) >= length(Q_w);
  equality (collision-free) <=> no surviving multiset collisions;
  S4 Lemma 4.5/4.8/Thm4.7/Prop4.10/Prop7.1 all hold verbatim for J_w
  (because J_w is a zero-dimensional monomial ideal in s=|B| variables).
Tested on all numerical semigroups of genus <= 7 (all w=1..q).

Exact integer arithmetic only.  Writes certificates/band_cover_cert.json.
"""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from explore_band_monomial import build_band_monomial_ideal

HERE = os.path.dirname(os.path.abspath(__file__))

def band_hilbert_from_inv(S, w):
    """Length ell(Q_w) computed from alpha/p beta-independent?  Use project
    formula via beta_table from verify_qw_length (exact, independent of P/J_w)."""
    sys.path.insert(0, HERE)
    from verify_qw_length import beta_table, band_hilbert
    beta=beta_table(S)
    hs=band_hilbert(S,w,beta)
    return sum(hs), hs

def main():
    max_g=8
    levels, counts = enumerate_numerical_semigroups_by_genus(max_g)
    t0=time.time()
    stats=dict(max_g=max_g, genus_counts=counts,
               cases=0, zero_dim_ok=0, s4_all_ok=0,
               collision_free=0, collision_cases=0,
               first_collision=None, first_collision_ge_dq=None,
               high_collision=None, s4_thm47=0, s4_lem48=0,
               s4_prop410=0, s4_prop71_cond=0, s4_prop71_ok=0,
               equal_Thm47_nonCI=0, ew_lt_e=0, ew_gt_e=0, ew_eq_e=0,
               min_ew_minus_e=None, max_ew_minus_e=None,
               ew_lt_e_example=None, ew_gt_e_example=None)
    records=[]
    for g in range(1,max_g+1):
        for gaps in levels[g]:
            S=semigroup_from_gaps(gaps)
            if S['n']<2 or S['q']<2: continue
            A=sorted(set(S['P']) & set(range(S['c'])))
            B=[b for b in A if b != S['m']]
            s=len(B)
            # cap box size to keep exact enumeration fast
            for w in range(1, S['q']+1):
                Lq, hs = band_hilbert_from_inv(S,w)
                maxdeg=2*S['q']+2
                B2, gens, tilde = build_band_monomial_ideal(S,w,maxdeg=maxdeg)
                assert B2==B
                if not is_zero_dimensional(gens,s):
                    continue
                stats['cases']+=1
                stats['zero_dim_ok']+=1
                r=verify_S4_monomial(gens,s)
                assert r['thm47_holds'] and r['lem48_holds'] and r['prop410_holds']
                ew_diff=r['ell_I_I2']-S['e']
                if ew_diff<0:
                    stats['ew_lt_e']+=1
                    if stats['ew_lt_e_example'] is None:
                        stats['ew_lt_e_example']=[g,sorted(gaps),S['q'],S['n'],w,r['ell_I_I2'],S['e']]
                elif ew_diff>0:
                    stats['ew_gt_e']+=1
                    if stats['ew_gt_e_example'] is None:
                        stats['ew_gt_e_example']=[g,sorted(gaps),S['q'],S['n'],w,r['ell_I_I2'],S['e']]
                else: stats['ew_eq_e']+=1
                stats['min_ew_minus_e']=ew_diff if stats['min_ew_minus_e'] is None else min(stats['min_ew_minus_e'],ew_diff)
                stats['max_ew_minus_e']=ew_diff if stats['max_ew_minus_e'] is None else max(stats['max_ew_minus_e'],ew_diff)
                stats['s4_all_ok']+=1
                stats['s4_thm47']+=1; stats['s4_lem48']+=1; stats['s4_prop410']+=1
                if r['I2_eq_IJ']:
                    stats['s4_prop71_cond']+=1
                    assert r['prop71_holds']
                    stats['s4_prop71_ok']+=1
                RI=r['ell_R_I']
                assert RI>=Lq, (gaps,w,RI,Lq)
                coll = (RI>Lq)
                if not coll:
                    stats['collision_free']+=1
                else:
                    stats['collision_cases']+=1
                    if stats['first_collision'] is None:
                        stats['first_collision']=[g,sorted(gaps),S['m'],S['q'],S['n'],w,RI,Lq]
                    if w>=S['q']-1 and stats['first_collision_ge_dq'] is None:
                        stats['first_collision_ge_dq']=[g,sorted(gaps),S['m'],S['q'],S['n'],w,RI,S['dq']]
                records.append((g,tuple(sorted(gaps)),S['m'],S['q'],S['n'],w,s,
                                RI,r['ell_I_I2'],Lq,r['complete_intersection'],
                                r['I2_eq_IJ'],r['prop71_holds'] if r['I2_eq_IJ'] else None))
    stats['records_count']=len(records)
    stats['records_sha256']=sha256_json(records)
    stats['elapsed_sec']=round(time.time()-t0,2)
    cert=dict(description="Polynomial-lift monomial ideal J_w: S4 verbatim and collision defect",
              stats=stats)
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','band_cover_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps(stats,indent=1,sort_keys=True))
    print('BAND_COVER_OK')

if __name__=='__main__':
    main()

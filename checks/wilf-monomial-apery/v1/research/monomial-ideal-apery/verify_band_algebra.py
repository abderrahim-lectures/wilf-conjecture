#!/usr/bin/env python3
"""Exact tests of the polynomial transport in the compressed case:
J_w = (Y_1,...,Y_s)^q (zero-dimensional monomial ideal, pure bounds q).
Checks S4 formula quantities, Thm 4.7, Prop 4.10 equality, Prop 7.1 condition
I^2=I J0 iff 2q > s(q-1), exact identity when it holds, and explicit box
obstruction otherwise; plus shifted compressed concentrated semigroups
(n=3) realizing Q_w=(Y)^q for q=4..8.

Exact integer arithmetic only.  Writes certificates/band_algebra_cert.json.
"""
import os, sys, json
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from verify_qw_length import beta_table, band_hilbert
HERE=os.path.dirname(os.path.abspath(__file__))

def pure_power_quantities(s,q):
    # R=k[Y_1..Y_s], I=(Y)^q
    RI=comb(s+q-1,s)                       # monomials total degree <= q-1
    II2=comb(s+2*q-1,s)-comb(s+q-1,s)      # degrees q..2q-1
    RJ=q**s                                 # J0=<Y_i^q>, ell(R/J0)=q^s
    CI=(s==1 or q==1)
    return RI,II2,RJ,CI

def main():
    stats=dict(families=0, thm47_ok=0, prop410_ok=0,
               prop71_condition_true=0, prop71_identity_ok=0,
               prop71_condition_false=0, box_obstruction_ok=0,
               exact_library_checks=0)
    rows=[]
    for s in range(1,9):
        for q in range(1,11):
            RI,II2,RJ,CI=pure_power_quantities(s,q)
            stats['families']+=1
            ok47=(s*RI <= II2)
            ok410=((s*RI==II2)==CI)
            assert ok47 and ok410
            stats['thm47_ok']+=int(ok47); stats['prop410_ok']+=int(ok410)
            cond=(2*q > s*(q-1))
            if cond:
                stats['prop71_condition_true']+=1
                assert II2 - s*RI == RJ - RI, (s,q)
                stats['prop71_identity_ok']+=1
            else:
                stats['prop71_condition_false']+=1
                # explicit degree-2q monomial with all exponents <= q-1
                exps=[0]*s
                rem=2*q
                for i in range(s):
                    take=min(q-1,rem); exps[i]=take; rem-=take
                assert rem==0 and sum(exps)==2*q and max(exps)<=q-1
                stats['box_obstruction_ok']+=1
            # exact library check for small boxes
            if s<=4 and q<=4:
                from itertools import product as _prod
                gens_q=[]
                def rec(i, rem, cur):
                    if i==s-1:
                        gens_q.append(tuple(cur+[rem])); return
                    for e in range(rem+1):
                        cur.append(e); rec(i+1, rem-e, cur); cur.pop()
                rec(0,q,[])
                I=minimise(gens_q)
                r=verify_S4_monomial(I,s)
                assert r['ell_R_I']==RI and r['ell_I_I2']==II2 and r['ell_R_J']==RJ
                assert r['complete_intersection']==CI
                assert r['I2_eq_IJ']==cond
                stats['exact_library_checks']+=1
            rows.append((s,q,RI,II2,RJ,CI,cond))
    # shifted compressed concentrated family with n=3, B={0,1}, q=4..8
    shifted=[]
    for q in range(4,9):
        B={0,1}; D=1
        K=max((q-2)*D+1,D+2); m=(q-1)*(K+D)+1
        rho=m-2*K; c=q*m-rho; a=m+K
        S=semigroup_from_generators([m]+[a+b for b in sorted(B)],c)
        beta=beta_table(S)
        hs=band_hilbert(S,q-1,beta)
        expected=[1]+[r+1 for r in range(1,q)]+[0,0]
        assert hs[:q+2]==expected[:len(hs[:q+2])] or hs[:len(expected)]==expected
        RI,II2,RJ,CI=pure_power_quantities(2,q)
        assert sum(hs)==S['dq']==RI==comb(q+1,2)
        assert S['n']==3 and S['q']==q
        # Prop7.1 identity for s=2
        assert II2 - 2*RI == q*q - RI
        shifted.append(dict(q=q,m=m,c=c,rho=rho,n=S['n'],e=S['e'],
                            ell=S['ell'],dq=S['dq'],p_q=S['p_q'],
                            W0=S['W0'],W=S['W'],W0_minus_rho=S['W0']-rho,
                            hilbert=hs[:q+1],RI=RI,II2=II2,RJ=RJ,
                            prop71_lhs=II2-2*RI,prop71_rhs=RJ-RI))
    cert=dict(description="Exact band-algebra polynomial transport (compressed pure power ideal)",
              stats=stats, rows=rows, shifted_compressed_n3=shifted,
              rows_sha256=sha256_json(rows + [(r['q'],r['RI'],r['II2']) for r in shifted]))
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','band_algebra_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps(stats,indent=1,sort_keys=True))
    print('shifted rows',len(shifted),'axes check done')
    print('BAND_ALGEBRA_OK')

if __name__=='__main__': main()

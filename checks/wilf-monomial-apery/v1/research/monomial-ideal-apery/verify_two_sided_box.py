#!/usr/bin/env python3
"""Exact verification of the two-sided box lemma extending S4 Prop 7.1:
for a zero-dimensional monomial ideal I in d variables with pure bounds
a_i=min{a>0:x_i^a in I} and J0=<x_i^{a_i}>,
  d*ell(R/I) <= ell(I/I^2) <= (d-1)*ell(R/I)+prod a_i = (d-1)*ell(R/I)+ell(R/J0),
lower equality iff I is a complete intersection (S4 Prop 4.10), upper
equality iff I^2=I*J0 (S4 Prop 7.1 hypothesis).  When I^2=I*J0, S4 Prop7.1
gives the exact value ell(I/I^2)-d*ell(R/I)=prod a_i-ell(R/I).

Exact integer arithmetic only.  Writes certificates/two_sided_box_cert.json.
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from verify_s4_monomial import enumerate_zero_dim_ideals
HERE=os.path.dirname(os.path.abspath(__file__))

def main():
    stats=dict(ideals=0, lower_fail=0, upper_fail=0,
               lower_equality_count=0, upper_equality_count=0,
               lower_eq_mismatch=0, upper_eq_mismatch=0,
               prop71_when_upper_eq_ok=0, prop71_when_upper_eq_fail=0,
               by_d={})
    rec=[]
    for d,B in [(1,8),(2,6),(3,3)]:
        ideals=enumerate_zero_dim_ideals(d,B)
        bd=dict(B=B, count=len(ideals), lower_eq=0, upper_eq=0,
                prop71_hyp=0)
        for I,aa in ideals:
            stats['ideals']+=1
            RI=length_R_mod_I(I,d); II2=length_I_mod_I2(I,d)
            prod=1
            for a in aa: prod*=a
            J=minimise([tuple(aa[i] if j==i else 0 for j in range(d)) for i in range(d)])
            I2=ideal_square(I); IJ=ideal_product(I,J)
            hyp=(set(I2)==set(IJ))
            ci=is_complete_intersection(I,d)
            lo=d*RI; hi=(d-1)*RI+prod
            if II2<lo: stats['lower_fail']+=1
            if II2>hi: stats['upper_fail']+=1
            if II2==lo:
                stats['lower_equality_count']+=1; bd['lower_eq']+=1
                if not ci: stats['lower_eq_mismatch']+=1
            if II2==hi:
                stats['upper_equality_count']+=1; bd['upper_eq']+=1
                if not hyp: stats['upper_eq_mismatch']+=1
            if hyp:
                bd['prop71_hyp']+=1
                if II2 - d*RI == prod - RI:
                    stats['prop71_when_upper_eq_ok']+=1
                else:
                    stats['prop71_when_upper_eq_fail']+=1
            rec.append((d,tuple(I),RI,II2,prod,hyp,ci))
        stats['by_d'][str(d)]=bd
    assert stats['lower_fail']==0 and stats['upper_fail']==0
    assert stats['lower_eq_mismatch']==0 and stats['upper_eq_mismatch']==0
    assert stats['prop71_when_upper_eq_fail']==0
    cert=dict(description="Two-sided box lemma on exact monomial ideal boxes",
              stats=stats, records_sha256=sha256_json(rec))
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','two_sided_box_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps(stats,indent=1,sort_keys=True))
    print('records_sha256',cert['records_sha256'])
    print('TWO_SIDED_BOX_OK')

if __name__=='__main__': main()

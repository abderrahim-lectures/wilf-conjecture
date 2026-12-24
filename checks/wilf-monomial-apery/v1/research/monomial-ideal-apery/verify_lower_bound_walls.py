#!/usr/bin/env python3
"""Exact certificates for candidate lower bounds on e and for the smallest
actual q=2 witness to 2 e |L| >= n d_q failing.

Exact integer arithmetic only.  Writes certificates/lower_bound_walls_cert.json.
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
HERE=os.path.dirname(os.path.abspath(__file__))

def from_kunz(m,k):
    q=max(k); rstar=max(r for r in range(1,m) if k[r-1]==q)
    rho=m-1-rstar; c=q*m-rho
    X=[0]+[m*k[r-1]+r for r in range(1,m)]
    return invariants_from_apery(m,c,X)

def main():
    # q=2 exhaustive search m=3..13 for 2 e ell >= n d_q; r*=m-1 suffices for minimal m
    q2_counts={}; q2_first=None; tested=0
    for m in range(3,14):
        r=m-1; bad=None; cnt=0
        for mask in range(1,1<<(r-1)):
            A=[i+1 for i in range(r-1) if (mask>>i)&1]
            Aset=set(A); h=len(A); sums=set()
            for ii,a in enumerate(A):
                for b in A[ii:]:
                    ss=a+b
                    if ss<=r and ss not in Aset: sums.add(ss)
            s=len(sums); e=m-s; n=h+1; ell=h+2; dq=1+h+s
            if e<=0: continue
            cnt+=1
            if 2*e*ell < n*dq:
                bad=(m,A,h,s,e,n,ell,dq,2*e*ell,n*dq); break
        q2_counts[m]=cnt
        tested+=cnt
        if bad:
            q2_first=bad; break
    assert q2_first and q2_first[0]==13, q2_first
    m,A,h,s,e,n,ell,dq,lhs,rhs=q2_first
    # reconstruct k and exact semigroup invariants independently
    r=m-1; k=[1 if r in A else 2 for r in range(1,m)]
    S=from_kunz(m,k)
    assert (S['e'],S['n'],S['ell'],S['dq'])==(e,n,ell,dq)
    assert 2*e*ell==60 and n*dq==65 and 60<65
    assert S['W']>=0
    # independent direct semigroup construction from minimal generators
    gens=S['P']; c=S['c']
    S2=semigroup_from_generators(gens,c)
    assert all(S2[x]==S[x] for x in ('m','c','q','rho','e','n','ell','dq','p_q','W0','W'))
    # candidate failures and first witnesses from census certificate
    import json as _json
    cen=_json.load(open(os.path.join(HERE,'certificates','candidates_census_cert.json')))
    walls={}
    for key in ['e>=s*dq','e>=dq/2','e*L>=n*dq','e*L>=(n-1)*dq']:
        walls[key]=cen['first_failures'][key]
    cert=dict(description="Exact walls for candidate lower bounds on e",
              q2_search=dict(m_range=[3,13], tested_rows=tested,
                             counts_by_m={str(k):v for k,v in q2_counts.items()},
                             first_failure=q2_first,
                             witness_k=k,
                             witness_invariants={x:S[x] for x in
                               ('m','c','q','rho','e','n','ell','dq','p_q','W0','W')},
                             witness_generators=S['P'],
                             lhs_2eell=60, rhs_ndq=65),
              census_first_failures=walls)
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','lower_bound_walls_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps({k:v for k,v in cert['q2_search'].items() if k!='first_failure'},indent=1,sort_keys=True))
    print('q2 first failure',q2_first)
    print('witness k',k)
    print('LOWER_BOUND_WALLS_OK')

if __name__=='__main__': main()

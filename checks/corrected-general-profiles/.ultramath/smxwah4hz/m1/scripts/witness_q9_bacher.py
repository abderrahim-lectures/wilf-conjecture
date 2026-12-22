#!/usr/bin/env python3
"""Exact verification of the q=9 concentrated witness
S = <61,86,87> union [549,infty) (Bacher h=7, a/b=10/7, n=3):
depth 9, rho=0, profile (3,0,0,0,0,0,0,0), |L|=105, W0=-9,
Phi_9(3)=-36, B_9(3)=-57, G_9=27, W>0."""
import sys, json
from math import comb
sys.path.insert(0,'scripts')
from sharpness_bq import semigroup_invariants, E0, Bband, Phi

def main():
    m,c=61,549
    gens=[61,86,87]+list(range(c,c+m))
    inv=semigroup_invariants(gens)
    out={k:inv[k] for k in ['m','c','q','rho','n','p','L','W0','Pq','dq']}
    out['Phi']=Phi(inv['q'],inv['n'])
    out['B']=Bband(inv['q'],inv['n'])
    out['G']=inv['W0']-out['Phi']
    out['E0_formula']=E0(7,10,7,3)
    assert inv['q']==9 and inv['rho']==0 and inv['n']==3
    assert inv['p']==(3,0,0,0,0,0,0,0)
    assert inv['L']==105 and inv['W0']==-9 and inv['Pq']==25 and inv['dq']==36
    assert out['Phi']==-36 and out['B']==-57 and out['G']==27 and out['E0_formula']==-9
    # Wilf number W = W0 + p_q(|L|-q)
    out['W']=inv['W0']+inv['Pq']*(inv['L']-inv['q'])
    assert out['W']>0
    print("q=9 Bacher witness verified:",out)
    json.dump(out,open('certs/witness_q9_bacher.json','w'),indent=0)

if __name__=='__main__': main()

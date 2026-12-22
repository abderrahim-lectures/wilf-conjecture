#!/usr/bin/env python3
"""Explicit support-{1,2} families at depth q=9..14, rho=1, cell (0,1/(q-1)) open.
q odd:  m=(q-1)k+q,   j=2k+2
q even: m=3(q-2)k/2+q-1, j=3k+2  (q-2 even so 3(q-2)/2 integer)
generators <m, m+1,...,m+k, 2m+j>; profile (k+1,1,0,...,0)."""
import sys
from math import comb
sys.path.insert(0,'src')
from families import invariants

def check(q,k):
    if q%2==1:
        m=(q-1)*k+q; j=2*k+2
    else:
        m=(3*(q-2)//2)*k + (q-1); j=3*k+2
    gens=[m]+[m+u for u in range(1,k+1)]+[2*m+j]
    inv=invariants(m,gens,q)
    assert inv['p'][0]==k+1 and inv['p'][1]==1 and all(v==0 for v in inv['p'][2:]), (q,k,inv['p'])
    assert inv['rho']==1 and inv['rho']*(q-1) < m
    return inv

if __name__=='__main__':
    rows=[]
    for q in range(9,15):
        for k in range(1,7):
            inv=check(q,k)
            rows.append((q,k,inv['m'],inv['n'],inv['p'][:2],inv['W0'],inv['B'],inv['G']))
    for row in rows: print('q=%d k=%d m=%d n=%d p=%s W0=%d B_q=%d G=%d'%row)
    print('ALL GENERAL FAMILY CHECKS PASSED:',len(rows),'cases')

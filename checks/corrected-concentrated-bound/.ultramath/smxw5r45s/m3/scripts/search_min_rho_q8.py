#!/usr/bin/env python3
"""Exhaustive search over the saturated path for profile (1,2) at q=8,
for minimal rho with strong gap <0."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from search_profile12_q8 import stats

def candidates(rho):
    # m >= rho+1 (rho<m), and 6rho-5m >= 8 (so delta_y>=1 possible)
    mmax=(6*rho-8)//5
    for m in range(rho+1,mmax+1):
        # delta_y >=1 and 7*delta_y < 6rho-5m
        ymax=(6*rho-5*m-1)//7
        for dy in range(1,min(m-1,ymax)+1):
            for dx in range(0,dy):
                yield m,dx,dy

def main(maxrho=80):
    tested=0; found=[]
    for rho in range(1,maxrho+1):
        best=None
        for m,dx,dy in candidates(rho):
            st=stats(m,rho,dx,dy)
            if st is None or isinstance(st,tuple): continue
            tested+=1
            if st['n']==3 and st['p']==(1,2,0,0,0,0,0) and st['gap']<0:
                found.append(st); best=st; break
        if best:
            print('MIN RHO?',rho,best)
            return
        if rho%10==0: print('rho',rho,'tested',tested,flush=True)
    print('none up to',maxrho,'tested',tested)

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 80)

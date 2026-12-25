#!/usr/bin/env python3
"""Exact checks for the book family B_r = {(i,0,k):i+k<=r-1} union {(0,j,k):j+k<=r-1}."""
import sys, time
from ritlib import graph_invariants

def book(r):
    X=set()
    for i in range(r):
        for k in range(r-i):
            X.add((i,0,k)); X.add((0,i,k))
    return frozenset(X)

def check(maxr=8):
    out=[]
    for r in range(2,maxr+1):
        X=book(r); inv=graph_invariants(X)
        m=inv['m']; assert m==r*r, (r,m)
        # injection phi(i,j,k)=i+r*j+(r+1)*k mod r^2
        a,b,c=1,r,r+1
        residues={(i*a+j*b+k*c)%m for (i,j,k) in X}
        assert len(residues)==m, ('not injective',r)
        # corners count
        cnum=len(inv['corners'])
        assert cnum==2*r-1, (r,cnum)
        # exact vm formula
        exp = r*r//2 - 2 if r%2==0 else (r*r-3)//2
        assert inv['vm']==exp, (r,inv['vm'],exp)
        assert inv['margin'] == (0 if r%2==0 else 2), (r,inv['margin'])
        out.append((r,m,cnum,len(inv['V']),inv['vm'],inv['margin']))
    return out

if __name__=='__main__':
    t=time.time(); rows=check(8)
    print('r |X| corners |V| vm margin')
    for row in rows: print(*row)
    print('BOOK CHECKS PASSED (r=2..8) time %.1fs'%(time.time()-t))

#!/usr/bin/env python3
"""Necessary condition for q=4 type-I rows with p3=0:
alpha3 <= C(n1+1,2) + n1A*n2A + rho*n2, maximized over B-zone x-counts (b1,b2).
Reads rows from m4 final_n12.txt (columns as in REPORT)."""
from math import comb
import sys

def bound(alpha1,alpha2,alpha3,alpha4,P,rho):
    # b1 = #B with x=1, b2 = #B with x=2 (B zone has rho residues)
    best=-1; arg=None
    for b1 in range(0,rho+1):
        for b2 in range(0,rho-b1+1):
            n1A=alpha1
            n2A=alpha2-b1
            n2=n2A+b2
            n1=alpha1+b1
            if n2A<0: continue
            val=comb(n1+1,2) + n1A*n2A + min(n1A,rho-1)*b2 + b1*min(n2A,rho-1)
            # note (1,1) pairs total C(n1+1,2) already covers wrap and nonwrap
            if val>best:
                best=val; arg=(b1,b2,val)
    return best,arg

def main(path):
    rows=[]
    with open(path) as f:
        header=f.readline().split()
        for line in f:
            line=line.strip()
            if not line: continue
            vals=list(map(int,line.split()))
            d=dict(zip(header,vals))
            rows.append(d)
    print('rows',len(rows))
    bad=0
    for d in rows:
        al1,al2,al3,al4,P,rho=d['al1'],d['al2'],d['al3'],d['A'],d['P'],d['rho']
        # sanity: level3 size = al3
        b,arg=bound(al1,al2,al3,al4,P,rho)
        ok = b>=al3
        if not ok: bad+=1
        print('n=%d p=(%d,%d,%d) m=%d rho=%d al=(%d,%d,%d,%d) P=%d  max_cap=%d %s alpha3=%d %s'%(
            d['n'],d['p1'],d['p2'],d['p3'],d['m'],rho,al1,al2,al3,al4,P,b,arg,al3,'OK' if ok else 'KILLED'))
    print('killed',bad,'of',len(rows))

if __name__=='__main__':
    main(sys.argv[1])

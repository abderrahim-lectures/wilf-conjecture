from fractions import Fraction as F
from math import comb
import json,sys

def G_beta(q,n,beta):
    # Family B(beta) value; levels j(r)=1+floor((1+beta)r)
    obj=n*(n-1)*(q-2)
    for r in range(2,q+1):
        x=(1+beta)*r
        j=1+x.numerator//x.denominator
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def breakpoints(q):
    pts={F(0),F(1)}
    for r in range(2,q+1):
        for m in range(r+1):
            pts.add(F(m,r))
    return sorted(pts)

def farey_min(q,n,pts=None):
    if pts is None: pts=breakpoints(q)
    best=None; bestf=None; bestint=None
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        mid=(a+b)/2
        v=G_beta(q,n,mid)
        if best is None or v<best:
            best=v; bestf=mid; bestint=(a,b)
    return best,bestf,bestint

if __name__=='__main__':
    QMAX=int(sys.argv[1]) if len(sys.argv)>1 else 30
    NMAX=int(sys.argv[2]) if len(sys.argv)>2 else 12
    res={}
    for q in range(10,QMAX+1):
        pts=breakpoints(q)
        row={}
        for n in range(2,min(NMAX,q+2)+1):
            v,bf,bi=farey_min(q,n,pts)
            row[n]=[v,str(bf),str(bi[0]),str(bi[1])]
        res[q]=row
        print(q, [row[n][0] for n in sorted(row)])
    json.dump(res,open('H_ext.json','w'))

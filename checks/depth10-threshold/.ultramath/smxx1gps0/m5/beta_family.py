from fractions import Fraction as F
from math import comb

def val_beta(q,n,beta):
    # family B(beta): j(r)=1+floor((1+beta)*r)
    C0=n*(n-1)*(q-2); obj=C0
    for r in range(2,q+1):
        x=(1+beta)*r
        j=1+ x.numerator//x.denominator
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def breakpoints(q):
    # floors of (1+beta)r change when beta*r integer for some r<=q -> beta=m/r
    pts={F(0),F(1)}
    for r in range(2,q+1):
        for m in range(0,r+1):
            pts.add(F(m,r))
    return sorted(pts)

def min_beta(q,n):
    pts=breakpoints(q); best=None; bi=None
    cand=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        cand.append((a+b)/2)
    for x in pts:
        if x<1: cand.append(x)
    for x in cand:
        v=val_beta(q,n,x)
        if best is None or v<best: best=v; bi=x
    return best,bi

if __name__=="__main__":
    for q in range(10,25):
        row=[]
        for n in range(2,min(q+3,12)):
            v,b=min_beta(q,n)
            row.append(f"n{n}:{v}")
        print("q",q," ".join(row))

from fractions import Fraction as F
from math import comb

def phi(q,n): return n*n - comb(n+q-2,q-1)

def val_beta(q,n,beta):
    # beta Fraction in [0,1)
    b=n-1; C0=n*(n-1)*(q-2); obj=C0
    for r in range(2,q+1):
        j = r+1 + (r*beta.numerator)//beta.denominator
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def breakpoints(q):
    pts={F(0),F(1)}
    for r in range(1,q+1):
        for m in range(0,r+1):
            pts.add(F(m,r))
    return sorted(pts)

def opt(q,n,pts=None):
    if pts is None: pts=breakpoints(q)
    best=None; bestint=None
    # intervals between consecutive points: test midpoints and left/right endpoints
    candidates=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        candidates.append(('mid',(a+b)/2,a,b))
        candidates.append(('pt',a,None,None))
    candidates.append(('pt',pts[-1],None,None))
    for typ,x,a,b in candidates:
        if x>=1: continue
        v=val_beta(q,n,x)
        if best is None or v<best:
            best=v; bestint=(typ,x,a,b)
    return best,bestint

if __name__=="__main__":
    import sys
    qmax=int(sys.argv[1]) if len(sys.argv)>1 else 20
    for q in range(10,qmax+1):
        pts=breakpoints(q)
        row=[]
        for n in range(2,min(q+3,12)):
            v,bi=opt(q,n,pts)
            fa=phi(q,n)-n*(n-1)
            mark='*' if v<fa else ''
            # print fraction interval
            row.append(f"n{n}:{v}{mark}@{bi[1]}")
        print("q",q," ".join(row))

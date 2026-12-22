from math import comb
from fractions import Fraction as F

def sym_val(q,n,s):
    # s rational; e_r=floor(r*s) (delta->0+); handle integer by using s slightly? use floor exact
    base=n*(n-1)*(q-2)
    tot=base
    for r in range(2,q+1):
        e=(r*s).numerator//(r*s).denominator
        j=r+1+e
        if j<=q:
            tot += comb(n+r-2,n-2)*(n*(q-j)-q)
    return tot

def min_sym(q,n):
    # breakpoints s=k/r for r<=q, k integer; evaluate midpoints and endpoints
    bps={F(0),F(1)}
    for r in range(2,q+1):
        for k in range(0,r+1):
            bps.add(F(k,r))
    bps=sorted(bps)
    best=10**18; bs=None
    # also s up to 2
    bps2=bps+[F(1)+x for x in bps if x<=1]
    bps2=sorted(set(bps2))
    for i in range(len(bps2)-1):
        mid=(bps2[i]+bps2[i+1])/2
        v=sym_val(q,n,mid)
        if v<best: best=v;bs=mid
    # at breakpoints too (floor exact may equal left/right)
    for s in bps2:
        v=sym_val(q,n,s)
        if v<best: best=v;bs=s
    return best,bs

if __name__=='__main__':
    for q in [10,11,12,13,14]:
        row=[]
        for n in range(2,min(q,6)+1):
            b,s=min_sym(q,n)
            row.append((n,b,str(s)))
        print('q=',q,row)

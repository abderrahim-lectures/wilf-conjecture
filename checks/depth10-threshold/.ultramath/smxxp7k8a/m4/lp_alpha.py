import numpy as np
from scipy.optimize import linprog
from math import comb, floor, ceil
from fractions import Fraction as F

def lp_pstar_alpha(q,n,alpha):
    # variables beta[r,j], r=2..q, j in [L_r, min(q,U_r)]
    a=F(alpha).limit_denominator(10**6)
    vars=[]; idx={}
    for r in range(2,q+1):
        L=floor(r*(2-a.numerator/a.denominator)+a.numerator/a.denominator) # floor(2r-(r-1)alpha)
        # exact: floor((2r*den-(r-1)*num)/den)
        L=(2*r*a.denominator-(r-1)*a.numerator)//a.denominator
        # U = ceil(3r-(r-1)alpha)-1 = floor(3r-(r-1)alpha - eps); for rational alpha, floor unless integer then -1
        num=3*r*a.denominator-(r-1)*a.numerator
        U=(num-1)//a.denominator
        for j in range(max(2,L), min(q,U)+1):
            idx[(r,j)]=len(vars); vars.append((r,j))
    N=len(vars)
    if N==0: return n*(n-1)*(q-1)-n*(n-1)
    c=[n*(q-j)-q for (r,j) in vars]
    A=[]; b=[]
    for (r,j),k in idx.items(): pass
    # degree caps
    for r in range(2,q+1):
        row=[0.0]*N
        for k,(rr,j) in enumerate(vars):
            if rr==r: row[k]=1.0
        A.append(row); b.append(comb(n+r-2,r))
    # Macaulay for w=2..q, h1=n-1
    h1=n-1
    for w in range(2,q+1):
        for r in range(2,q+1):
            row=[0.0]*N
            for k,(rr,j) in enumerate(vars):
                if rr==r and r<=j<=min(q,r+w-1): row[k]+=r
                if rr==r-1 and (r-1)<=j<=min(q,(r-1)+w-1): row[k]-=(h1+r-1)
            if r==2:
                A.append(row); b.append((h1+1)*h1)
            else:
                A.append(row); b.append(0.0)
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    return res.fun + n*(n-1)*(q-1)-n*(n-1), res

if __name__=='__main__':
    for q,n in [(10,3),(10,4),(11,4),(12,5)]:
        best=1e18; ba=None
        for k in range(0,100):
            al=F(k,100)
            v,_=lp_pstar_alpha(q,n,al if k%33 else F(k,100)+F(1,1000))
            if v<best: best=v;ba=al
        print(q,n,"best over alpha grid",best,"at",ba)

import numpy as np
from scipy.optimize import linprog
from math import comb
from fractions import Fraction

def phi(q,n):
    return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))

def B(q,n,r):
    return comb(n+r-2,r)

def build_lp(q,p,lam,strict=False,capacities=False,Dmax_extra=None):
    """p list length q-1 (p_1..p_{q-1}), lam=Fraction in [0,1).
    Objective: min Delta + rho - n Lp. Returns value (float/Fraction) and solver object.
    rho variable index nb.
    """
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    # variable indexing beta (j,r) 2<=r<=j<=q
    idx={}
    names=[]
    for r in range(2,q+1):
        for j in range(r,q+1):
            idx[(j,r)]=len(names); names.append((j,r))
    nb=len(names)
    irho=nb
    nvar=nb+1
    # objective coefficients
    c=np.zeros(nvar)
    for (j,r),k in idx.items():
        coef = -q + (n*(q-j) if j<=q-1 else 0)
        c[k]=coef
    c[irho]=1.0
    const = n*(n-1)*(q-1) - phi(q,n) - n*Lp
    # linprog min c x s.t. A_ub x <= b_ub, A_eq, bounds >=0
    A=[]; b=[]
    # Macaulay: r h_r^w - (h1+r-1) h_{r-1}^w <= 0
    def h_coeff(r,w):
        # returns vector coeff on beta for h_r^w (r>=2)
        v=np.zeros(nvar)
        for j in range(r, min(q,r+w-1)+1):
            if r>=2:
                v[idx[(j,r)]] += 1
        return v
    h1={}
    for w in range(1,q):
        h1[w]=sum(p[j-1] for j in range(1,min(w,q-1)+1))-1
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            # r h_r - (h1[w]+r-1) h_{r-1} <=0
            row=np.zeros(nvar)
            if r>=2:
                row += r*h_coeff(r,w)
            # h_{r-1}
            hm = h_coeff(r-1,w) if r-1>=2 else None
            if r-1==1:
                row[irho]+=0
                # constant -(h1[w]+0)*h1[w] -> move to b
                const_term = -(h1[w]+r-1)*h1[w]
                A.append(row); b.append(-const_term)
            else:
                row -= (h1[w]+r-1)*hm
                A.append(row); b.append(0.0)
    # sumset caps T_r <= B_r
    for r in range(2,q+1):
        row=np.zeros(nvar)
        for j in range(r,q+1): row[idx[(j,r)]]+=1
        A.append(row); b.append(B(q,n,r))
    # rho >= lam*(n+D)
    a=lam.numerator; bb=lam.denominator
    row=np.zeros(nvar)
    row[irho]=bb
    for k in range(nb): row[k]=-a
    rhs=a*n + (1 if (strict and a>0) else 0)
    # if lam=0 strict: rho>=1
    if strict and a==0: rhs=1
    A.append(row); b.append(rhs)
    bounds=[(0,None)]*nvar
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=bounds,method='highs')
    if not res.success:
        return None, res
    return res.fun+const, res

if __name__=="__main__":
    from fractions import Fraction
    q=7
    # test concentrated n=2..8 with lam=0 and lam breakpoints
    for n in range(2,8):
        p=[n]+[0]*(q-2)
        for lam in [Fraction(0),Fraction(1,6),Fraction(1,5),Fraction(1,4),Fraction(1,3),Fraction(1,2),Fraction(2,3),Fraction(3,4),Fraction(5,6)]:
            val,res=build_lp(q,p,lam,strict=False)
            print("n",n,"lam",lam,"val",None if val is None else round(val,3))
        print()

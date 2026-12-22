import numpy as np
from scipy.optimize import linprog
from math import comb, floor, ceil
from fractions import Fraction
from itertools import combinations_with_replacement

def frac_floor(x):
    return x.numerator // x.denominator

def frac_ceil(x):
    return -((-x.numerator)//x.denominator)

def multiset_count(b,k):
    if k==0: return 1
    if b<=0: return 0
    return comb(b+k-1,k)

def build_types(q,p,alpha):
    # p dict level1..q-1 including p1 etc; B counts b1=p1-1, bj=pj
    b={1:p.get(1,0)-1}
    for j in range(2,q): b[j]=p.get(j,0)
    # levels available with b>0, but include types with zero count skipped
    types=[]
    # enumerate multisets of levels sizes 1..q with total r in 2..q
    levels=[j for j in range(1,q) if b[j]>0]
    for r in range(2,q+1):
        # combinations with replacement of levels of length r
        if not levels: continue
        for comb_levels in combinations_with_replacement(levels,r):
            counts={u:comb_levels.count(u) for u in set(comb_levels)}
            cnt=1
            for u,k in counts.items():
                cnt*=multiset_count(b[u],k)
            if cnt<=0: continue
            n1=counts.get(1,0)
            S=sum(comb_levels)
            # relaxed t_min: drop +n1/m (>=0) from exact lower bound
            val_min=Fraction(S,1)+(n1-r+1)*alpha
            tmin=frac_floor(val_min)
            # t_max = ceil(S+r-(r-1)*alpha)-1
            val_max=Fraction(S+r,1)-(r-1)*alpha
            tmax=frac_ceil(val_max)-1
            # j must be >=r? and <=q and >=2
            lo=max(r,tmin,2)
            hi=min(q,tmax)
            if lo<=hi:
                types.append(dict(r=r,counts=counts,n1=n1,S=S,count=cnt,lo=lo,hi=hi))
    return types

def lp_test_q6(p, alpha, lam_lower, use_bands=True):
    # p dict 1..5 p5=0
    q=6
    n=sum(p.get(j,0) for j in range(1,q))
    Lp=sum((j-1)*p.get(j,0) for j in range(1,q))
    levels=[j for j in range(1,q) if (p.get(j,0)-(1 if j==1 else 0))>0]
    types=build_types(q,p,alpha)
    # variables indexed (type_idx,j)
    vars=[]
    for ti,T in enumerate(types):
        for j in range(T['lo'],T['hi']+1):
            vars.append((ti,j))
    N=len(vars)
    # objective coeff c_j + lam_lower
    c=np.zeros(N)
    for k,(ti,j) in enumerate(vars):
        cj=n*(6-j)-6 if j<=5 else -6
        c[k]=cj+float(lam_lower)
    # constant
    Phi=-comb(n,3)-comb(n+2,4)-comb(n+3,5)
    base_conc=n*(n-1)*5
    const=base_conc - Phi + float(lam_lower)*n - n*Lp
    if N==0:
        return const,[]
    A=[]; b=[]
    # type caps
    for ti,T in enumerate(types):
        row=np.zeros(N)
        for k,(tt,j) in enumerate(vars):
            if tt==ti: row[k]=1
        A.append(row); b.append(T['count'])
    # sumset caps T_r <= C(n+r-2,r)
    for r in range(2,7):
        row=np.zeros(N)
        for k,(ti,j) in enumerate(vars):
            if types[ti]['r']==r: row[k]=1
        A.append(row); b.append(comb(n+r-2,r))
    # band Macaulay
    def beta_coeff(level,r):
        row=np.zeros(N)
        for k,(ti,j) in enumerate(vars):
            T=types[ti]
            if j==level and T['r']==r: row[k]+=1
        return row
    pvals={j:p.get(j,0) for j in range(1,7)}
    def h1(w):
        return sum(pvals[j] for j in range(1,min(w,5)+1))-1
        # beta_{1,1}=p1-1 + p2..p_min(w,5)
    # h_r^(w): sum_{j=r}^{min(6,r+w-1)} beta_{j,r}
    def hrow(w,r):
        row=np.zeros(N)
        for k,(ti,j) in enumerate(vars):
            T=types[ti]
            if T['r']==r and r<=j<=min(6,r+w-1):
                row[k]+=1
        return row
    if use_bands:
        for w in range(1,7):
            H1=h1(w)
            for r in range(2,7):
                lhs=r*hrow(w,r)
                if r-1==1:
                    # r h_r <= (H1+r-1)*H1 constant
                    A.append(lhs); b.append((H1+r-1)*H1)
                else:
                    rhs_prev=(H1+r-1)*hrow(w,r-1)
                    A.append(lhs-rhs_prev); b.append(0)
    A=np.array(A) if A else None; b=np.array(b) if b else None
    bounds=[(0,None)]*N
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success:
        return None,res.message
    return const+res.fun,res.x

def all_profiles_q6(n):
    # p1>=1,p2,p3,p4>=0 sum n
    for p1 in range(1,n+1):
      for p2 in range(0,n-p1+1):
        for p3 in range(0,n-p1-p2+1):
          p4=n-p1-p2-p3
          yield {1:p1,2:p2,3:p3,4:p4,5:0}

if __name__=='__main__':
    # test intervals midpoints and endpoints from fractions denom <=4
    fracs=sorted(set(Fraction(k,d) for d in range(1,6) for k in range(0,d+1)))
    print('fracs',fracs)
    worst=[]
    # For each open interval (a,b), sample midpoint; lower endpoint a
    intervals=[]
    for a,b in zip(fracs,fracs[1:]):
        intervals.append((a,(a+b)/2,b))
        # endpoints themselves maybe separate
    # also exact breakpoints as [a,a] alpha=a lam_lower=a
    for a in fracs[:-1]:
        intervals.append((a,a,a))
    for n in range(1,9):
      for p in all_profiles_q6(n):
        for (a,alpha,b) in intervals:
            val,x=lp_test_q6(p,alpha,a)
            if val is None: continue
            if val < -1e-7:
                worst.append((val,p,str(alpha),str(a),n))
    worst.sort(key=lambda t:t[0])
    print('negative count',len(worst))
    for row in worst[:30]: print(row)

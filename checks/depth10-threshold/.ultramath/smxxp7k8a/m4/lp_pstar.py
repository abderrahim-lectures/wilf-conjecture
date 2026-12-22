import numpy as np
from scipy.optimize import linprog
from math import comb
from chamber import min_beta

def solve_lp(q,n):
    # profile p*=(1,n-1,0...): variables beta[r][j] for r=2..q, j in [r+1, min(q,3r-1)] and j>=2
    vars=[]
    idx={}
    for r in range(2,q+1):
        for j in range(max(2,r+1), min(q,3*r-1)+1):
            idx[(r,j)]=len(vars); vars.append((r,j))
    N=len(vars)
    c=[0.0]*N
    for k,(r,j) in enumerate(vars):
        c[k]=n*(q-j)-q
    A=[]; b=[]
    # degree caps T_r<=B_r
    for r in range(2,q+1):
        row=[0.0]*N
        for k,(rr,j) in enumerate(vars):
            if rr==r: row[k]=1
        A.append(row); b.append(comb(n+r-2,r))
    # Macaulay: r h_r^{w} - (h1+r-1) h_{r-1}^{w} <=0, h1=n-1 for w>=2; for w=1 h1=p1-1=0 -> h_r^1=0 automatically since j>=r+1
    for w in range(2,q+1):
        h1=n-1
        for r in range(2,q+1):
            row=[0.0]*N
            for k,(rr,j) in enumerate(vars):
                if rr==r and r<=j<=min(q,r+w-1): row[k]+=r
                if rr==r-1 and (r-1)<=j<=min(q,(r-1)+w-1): row[k]-=(h1+r-1)
            if r==2:
                # 2 h_2 <= (h1+1)*h1
                A.append(row); b.append((h1+1)*h1)
            else:
                A.append(row); b.append(0.0)
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    const=n*(n-1)*(q-1)-n*(n-1)
    val=res.fun+const
    print("q,n",q,n,"LP",res.fun,"const",const,"total",val,"H",min_beta(q,n)[0])
    # print positive vars
    pos=[(vars[k],round(res.x[k],4)) for k in range(N) if res.x[k]>1e-7]
    print(" positive:",pos[:50], "count",len(pos))
    return res

for q,n in [(10,3),(10,4),(11,4),(12,5)]:
    solve_lp(q,n)

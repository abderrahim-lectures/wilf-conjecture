import numpy as np
from scipy.optimize import linprog
from math import comb

def B(n,r): return comb(n+r-2,r)

def solve_support(q,n,Lmax):
    vars=[(j,r) for j in range(1,q+1) for r in range(1,j+1)]
    idx={v:i for i,v in enumerate(vars)}
    N=len(vars)
    c=np.zeros(N)
    bounds=[]
    for j,r in vars:
        if j<=q-1: c[idx[(j,r)]] += (n-1)
        if j==q: c[idx[(j,r)]] -= q
        ub = None if j <= r*(Lmax+1)-1 else 0
        if r==1 and j>Lmax: ub=0
        bounds.append((0,ub))
    const=(n-1)+B(n,q-1)
    A=[]; b=[]; Aeq=[]; beq=[]
    row=np.zeros(N)
    for j in range(1,q+1): row[idx[(j,1)]]=1
    Aeq.append(row); beq.append(n-1)
    for j in [q-1,q]:
        row=np.zeros(N); row[idx[(j,1)]]=1; Aeq.append(row); beq.append(0)
    for r in range(2,q+1):
        row=np.zeros(N)
        for j in range(r,q+1): row[idx[(j,r)]]+=1
        A.append(row); b.append(B(n,r))
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            row=np.zeros(N)
            for j in range(r,min(q,r+w-1)+1): row[idx[(j,r)]]+=r
            for j in range(r-1,min(q,r+w-2)+1): row[idx[(j,r-1)]]-= (n+r-2)
            A.append(row); b.append(0)
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=bounds,method='highs')
    if not res.success: return None
    return res.fun+const

if __name__=='__main__':
    for q in range(4,10):
        for n in range(2,min(q+2,9)):
            vals=[]
            for L in range(1,q-1):
                v=solve_support(q,n,L)
                if v is not None: vals.append((L,round(v,3)))
            print('q',q,'n',n,'min',min([v for _,v in vals]) if vals else None,vals)

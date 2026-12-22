import numpy as np
from scipy.optimize import linprog
from math import comb

def B(n,r): return comb(n+r-2,r)

def solve(q,n,verbose=False):
    vars=[]
    for j in range(1,q+1):
        for r in range(1,j+1):
            vars.append((j,r))
    idx={v:i for i,v in enumerate(vars)}
    N=len(vars)
    c=np.zeros(N)
    for j,r in vars:
        if j<=q-1: c[idx[(j,r)]] += (n-1)
        if j==q: c[idx[(j,r)]] -= q
    const=(n-1)+B(n,q-1)
    A=[]; b=[]
    # equality sum_{j} beta_{j,1}=n-1
    row=np.zeros(N)
    for j in range(1,q+1):
        row[idx[(j,1)]]=1
    Aeq=[row]; beq=[n-1]
    # beta_{q-1,1}=0, beta_{q,1}=0
    for j in [q-1,q]:
        row=np.zeros(N); row[idx[(j,1)]]=1; Aeq.append(row); beq.append(0)
    # sumset caps r>=2
    for r in range(2,q+1):
        row=np.zeros(N)
        for j in range(r,q+1): row[idx[(j,r)]]+=1
        A.append(row); b.append(B(n,r))
    # band Macaulay r=2..q, w=1..q-r+1
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            row=np.zeros(N)
            for j in range(r,min(q,r+w-1)+1):
                row[idx[(j,r)]]+=r
            for j in range(r-1,min(q,r+w-2)+1):
                row[idx[(j,r-1)]]-= (n+r-2)
            A.append(row); b.append(0)
    res=linprog(c,A_ub=np.array(A) if A else None,b_ub=np.array(b) if b else None,
                A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=(0,None),method='highs')
    if not res.success:
        return None
    val=res.fun+const
    if verbose:
        print('val',val,'x', {vars[i]:round(res.x[i],4) for i in range(N) if res.x[i]>1e-7})
    return val

if __name__=='__main__':
    for q in range(6,13):
        row=[]
        for n in range(2,min(q+3,8)):
            v=solve(q,n)
            row.append((n,None if v is None else round(v,4)))
        print('q',q,row)

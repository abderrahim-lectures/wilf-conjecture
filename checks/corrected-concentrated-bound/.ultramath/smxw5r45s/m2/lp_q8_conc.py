import numpy as np
from scipy.optimize import linprog
from math import comb

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def model(q,n,extra_C=False,extra_weak=False):
    pairs=[(r,j) for r in range(2,q+1) for j in range(r,q+1)]
    idx={p:i for i,p in enumerate(pairs)}
    N=len(pairs)
    c=np.zeros(N)
    for r,j in pairs:
        c[idx[(r,j)]]=n*(q-j)-q
    const=K(q,n)
    rows=[]; ub=[]
    def add(d,b):
        rows.append(d); ub.append(b)
    # T_r <= B_r
    for r in range(2,q+1):
        d={idx[(r,j)]:1 for j in range(r,q+1)}
        add(d,B(n,r))
    # beta>=0 via bounds
    # Macaulay: for r>=3, w=1..q: h_r^w/B_r <= h_{r-1}^w/B_{r-1}
    # => B_{r-1}*sum_{j=r}^{min(q,r+w-1)} beta_{j,r} - B_r*sum_{j=r-1}^{min(q,r-1+w-1)} beta_{j,r-1} <=0
    for r in range(3,q+1):
        Br=B(n,r); Brm=B(n,r-1)
        for w in range(1,q+1):
            d={}
            for j in range(r,min(q,r+w-1)+1):
                d[idx[(r,j)]]=d.get(idx[(r,j)],0)+Brm
            for j in range(r-1,min(q,r-1+w-1)+1):
                d[idx[(r-1,j)]]=d.get(idx[(r-1,j)],0)-Br
            if d: add(d,0)
    # Also maybe r=2 Macaulay already T_2<=B_2 (h1=n-1)
    if extra_C:
        # 2 beta_{5,3} + beta_{8,6} <= B_6+1
        if (5,3) in idx and (8,6) in idx:
            d={idx[(5,3)]:2, idx[(8,6)]:1}
            add(d,B(n,6)+1)
    if extra_weak:
        # (C) same-stratum for all (u,r) with 2r<=q: 2β_{u,r}+sum_{j=2r}^{min(q,2u-2)} β_{j,2r} <= B_{2r}+1
        for (u,r) in pairs:
            t=2*r
            if t>q: continue
            d={idx[(u,r)]:2}
            for j in range(t,min(q,2*u-2)+1):
                if (j,t) in idx: d[idx[(j,t)]]=d.get(idx[(j,t)],0)+1
            add(d,B(n,t)+1)
    A=np.zeros((len(rows),N))
    for i,d in enumerate(rows):
        for k,v in d.items(): A[i,k]=v
    return const,c,A,np.array(ub,float),pairs,idx

for n in range(3,9):
    for name,args in [('band',(False,False)),('+C1',(True,False)),('+Call',(False,True))]:
        const,c,A,b,pairs,idx=model(8,n,*args)
        res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*len(c),method='highs')
        print(f"n={n} {name}: status={res.status} min={const+res.fun if res.success else None}")

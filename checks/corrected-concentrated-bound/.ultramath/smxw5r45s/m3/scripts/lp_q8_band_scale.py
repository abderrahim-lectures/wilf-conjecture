import numpy as np
from scipy.optimize import linprog
from math import comb
from itertools import product

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def profiles(n,q):
    # p_1..p_{q-1} >=0, p_1>=1, sum=n
    k=q-1
    def rec(i, rem, cur):
        if i==k:
            cur.append(rem); yield tuple(cur); cur.pop(); return
        lo=1 if i==0 else 0
        for v in range(lo, rem+1):
            cur.append(v); yield from rec(i+1, rem-v, cur); cur.pop()
    yield from rec(0,n,[])

def vars_list(q):
    # beta_{j,r}, 2<=r<=j<=q
    return [(j,r) for r in range(2,q+1) for j in range(r,q+1)]

def build(q,n,p,use_scale=True,use_C=False):
    vs=vars_list(q); idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    # objective S=K - n Lp + sum c_j b_j
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    c=[float(n*(q-j)-q) for (j,r) in vs]
    const=float(K(q,n)-n*Lp)
    A=[]; b=[]
    def addrow(d,ub):
        row=np.zeros(N)
        for k,v in d.items(): row[k]+=v
        if row.any():
            A.append(row); b.append(float(ub))
    # T_r<=B_r
    for r in range(2,q+1):
        addrow({idx[(j,r)]:1 for j in range(r,q+1)},{ } ,0) if False else None
        d={idx[(j,r)]:1 for j in range(r,q+1)}
        addrow(d,B(n,r))
    # Macaulay for all w=1..q, r=2..q (h_1 fixed)
    h1=[sum(p[j-1] for j in range(1,min(w,q-1)+1))-1 for w in range(1,q+1)]
    for w in range(1,q+1):
        H1=h1[w-1]
        for r in range(2,q+1):
            # r h_r <= (H1+r-1) h_{r-1}
            # r=2: h_1=H1, so RHS=(H1+1)*H1 (constant), constraint 2 h_2 <= const
            d={}
            for j in range(r,min(q,r+w-1)+1):
                d[idx[(j,r)]]=d.get(idx[(j,r)],0)+r
            if r==2:
                # 2 h_2 <= (H1+1)*H1
                if d: addrow(d,(H1+1)*H1)
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    d[idx[(j,r-1)]]=d.get(idx[(j,r-1)],0)-(H1+r-1)
                if d: addrow(d,0)
    if use_scale:
        for r in range(2,q+1):
            for u in range(r,q+1):
                for k in range(2,q//r+1):
                    if k*(u-1)+1>q:
                        d={idx[(u,r)]:1}
                        for j in range(k*r,q+1):
                            d[idx[(j,k*r)]]=d.get(idx[(j,k*r)],0)+1
                        addrow(d,B(n,k*r))
    Aub=np.array(A) if A else None; bub=np.array(b) if b else None
    res=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(0,None)]*N,method='highs')
    return res,vs,idx,const

if __name__=='__main__':
    import sys
    q=8
    ns=[int(x) for x in sys.argv[1:]] or [3,4,5,6,7,8]
    for n in ns:
        worst=None; cnt=0; neg=0
        for p in profiles(n,q):
            res,vs,idx,const=build(q,n,p,use_scale=True)
            if not res.success:
                print('LP FAIL',n,p,res.message); continue
            S=const+res.fun
            cnt+=1
            if S < -1e-6:
                neg+=1
                if worst is None or S<worst[0]:
                    worst=(S,p,[(vs[i],res.x[i]) for i in range(len(vs)) if res.x[i]>1e-8])
        print(f'n={n}: profiles={cnt} neg={neg} worst={worst}')

import numpy as np
from scipy.optimize import linprog
from math import comb

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def vars_list(q):
    # concentrated profile: beta_{j,r}, r=2..q, j=r..min(q,2r-1)
    vs=[]
    for r in range(2,q+1):
        for j in range(r,min(q,2*r-1)+1):
            vs.append((j,r))
    return vs

def build(q,n,use_scale=True,use_C=False,bigM=None):
    vs=vars_list(q); idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    # objective S = K + sum c_j beta
    c=[float(n*(q-j)-q) for (j,r) in vs]
    A=[]; b=[]
    # T_r <= B_r
    for r in range(2,q+1):
        row=np.zeros(N)
        for j in range(r,min(q,2*r-1)+1):
            if (j,r) in idx: row[idx[(j,r)]]=1
        if row.any(): A.append(row); b.append(B(n,r))
    # Macaulay: B_{r-1} h_r^(w) <= B_r h_{r-1}^(w)
    # h_r^(w)=sum_{j=r}^{min(q,r+w-1)} beta_{j,r}
    for r in range(3,q+1):
        for w in range(1,q-r+2):  # w<=W_r
            row=np.zeros(N)
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: row[idx[(j,r)]]+=B(n,r-1)
            for j in range(r-1,min(q,r-1+w-1)+1):
                if (j,r-1) in idx: row[idx[(j,r-1)]]-=B(n,r)
            if row.any(): A.append(row); b.append(0.0)
    # r=2 Macaulay: lambda_{2,w}<=1 is cap T_2<=B_2 already; also h_2^(w)<=B_2 automatic from T_2.
    if use_scale:
        # scaling inequalities beta_{u,r}+T_{kr}<=B_{kr} for k>=2, kr<=q, k(u-1)+1>q
        for r in range(2,q+1):
            for u in range(r,min(q,2*r-1)+1):
                if (u,r) not in idx: continue
                for k in range(2,q//r+1):
                    if k*(u-1)+1>q:
                        row=np.zeros(N)
                        row[idx[(u,r)]]+=1
                        for j in range(k*r,min(q,2*k*r-1)+1):
                            if (j,k*r) in idx: row[idx[(j,k*r)]]+=1
                        A.append(row); b.append(B(n,k*r))
    Aub=np.array(A) if A else None; bub=np.array(b) if b else None
    res=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(0,None)]*N,method='highs')
    return res,vs,idx

if __name__=='__main__':
    q=8
    for n in range(3,9):
        for us in [False,True]:
            res,vs,idx=build(q,n,use_scale=us)
            Smin=res.fun+K(q,n) if res.success else None
            print(f'n={n} scale={us} status={res.status} obj={res.fun} Smin={Smin}')
            if us and res.success and res.fun < 0:
                print('  beta:',[(vs[i],round(res.x[i],4)) for i in range(len(vs)) if res.x[i]>1e-7])

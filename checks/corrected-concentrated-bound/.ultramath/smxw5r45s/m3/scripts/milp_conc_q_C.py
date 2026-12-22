import numpy as np, sys, time
from math import comb
from scipy.optimize import milp, LinearConstraint, Bounds

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def build(q,n):
    vs=[(j,r) for r in range(2,q+1) for j in range(r,min(q,2*r-1)+1)]
    idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    # z vars for each (u,r) in vs: index N..2N-1
    TOT=2*N
    c=np.zeros(TOT)
    for i,(j,r) in enumerate(vs): c[i]=n*(q-j)-q
    rows=[]; ub=[]
    def add(d,u):
        rows.append(d); ub.append(u)
    # T_r <= B_r
    for r in range(2,q+1):
        d={idx[(j,r)]:1 for j in range(r,min(q,2*r-1)+1)}
        add(d,B(n,r))
    # Macaulay
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            d={}
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: d[idx[(j,r)]]=d.get(idx[(j,r)],0)+r
            if r==2:
                if d: add(d,(n-1+1)*(n-1))
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    if (j,r-1) in idx: d[idx[(j,r-1)]]=d.get(idx[(j,r-1)],0)-(n+r-2)
                if d: add(d,0)
    # scaling SC-h (all k>=1,h>=0)
    for r in range(2,q+1):
        for u in range(r,min(q,2*r-1)+1):
            if (u,r) not in idx: continue
            for k in range(1,q//r+1):
                for h in range(0,q-k*r+1):
                    if k*u+h-k+1>q:
                        s=k*r+h
                        d={idx[(u,r)]:1}
                        for j in range(s,min(q,2*s-1)+1):
                            if (j,s) in idx: d[idx[(j,s)]]=d.get(idx[(j,s)],0)+1
                        add(d,B(n,s))
    # beta <= B_r z
    for i,(u,r) in enumerate(vs):
        d={i:1,N+i:-B(n,r)}
        add(d,0)
    # (C) big-M
    b=n-1
    strata=[(1,1,None,b)] + [(u,r,(u,r),None) for (u,r) in vs]
    M=sum(B(n,r) for r in range(2,q+1))+b+10
    for ia,(u,r,keya,fixa) in enumerate(strata):
        for ib in range(ia,len(strata)):
            v,s,keyb,fixb=strata[ib]
            t=r+s
            if t>q: continue
            Kmax=min(q,u+v-2)
            d={}
            # variable source beta terms
            nz=0
            if r>=2:
                d[idx[(u,r)]]=d.get(idx[(u,r)],0)+1
                d[N+idx[(u,r)]]=d.get(N+idx[(u,r)],0)+M; nz+=1
            if s>=2:
                d[idx[(v,s)]]=d.get(idx[(v,s)],0)+1
                d[N+idx[(v,s)]]=d.get(N+idx[(v,s)],0)+M; nz+=1
            # target strata
            for l in range(t,Kmax+1):
                if (l,t) in idx: d[idx[(l,t)]]=d.get(idx[(l,t)],0)+1
            cb=(fixa if r==1 else 0)+(fixb if s==1 else 0)
            add(d,B(n,t)+1-cb+nz*M)
    A=np.zeros((len(rows),TOT)); bub=np.zeros(len(rows))
    for i,d in enumerate(rows):
        for k,v in d.items(): A[i,k]=v
        bub[i]=ub[i]
    integrality=np.zeros(TOT); integrality[N:]=1
    lb=np.zeros(TOT); ubv=np.full(TOT,np.inf); ubv[N:]=1
    return vs,idx,c,A,bub,integrality,lb,ubv,K(q,n)

def solve(q,n):
    vs,idx,c,A,bub,integrality,lb,ubv,K0=build(q,n)
    res=milp(c,integrality=integrality,bounds=Bounds(lb,ubv),constraints=LinearConstraint(A,-np.inf,bub),options={'time_limit':120})
    return res,K0,vs

if __name__=='__main__':
    for q in [9,10,11]:
        for n in range(3,min(q,9)+1):
            t0=time.time()
            res,K0,vs=solve(q,n)
            print(f'q={q} n={n} success={res.success} status={res.status} Smin={K0+res.fun if res.fun is not None else None} time={time.time()-t0:.2f}',flush=True)

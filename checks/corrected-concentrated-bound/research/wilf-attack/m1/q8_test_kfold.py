from q8_conc_lp import build_model, solve, branch_solve, Q
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog

def add_kfold_rows(model, k=3, Mextra=10000):
    N=model['N']; P=model['P']; pairs=model['pairs']; bv=model['bv']; b=model['b']
    # strata: primitives (u,1,None,size) and beta (u,r,pid,None)
    strata=[]
    for j in range(1,Q):
        if b.get(j,0)>0: strata.append((j,1,None,b[j]))
    for (r,j) in pairs:
        strata.append((j,r,pairs.index((r,j)),None))
    S=len(strata)
    M=sum(comb(sum(b.values())+r-1,r) for r in range(1,Q+1)) + sum(b.values()) + 10000
    # capacity upper total for B_r: comb(n+r-2,r) where n=sum(b.values())+1
    n=sum(b.values())+1
    newA=[]; newub=[]
    from itertools import combinations_with_replacement
    for ia in range(S):
      for ib in range(ia,S):
        for ic in range(ib,S):
          u,r,pia,fa=strata[ia]; v,s,pib,fb=strata[ib]; w,t,pic,fc=strata[ic]
          ttot=r+s+t
          if ttot>Q: continue
          Bt=comb(n+ttot-2,ttot)
          row={}
          # source sizes
          for (rr,pp,ff) in [(r,pia,fa),(s,pib,fb),(t,pic,fc)]:
            if rr>=2:
              for i in bv.get((rr, u if False else None),[]): pass
          # add each source stratum variable
          for (ll,rr,pp,ff) in [(u,r,pia,fa),(v,s,pib,fb),(w,t,pic,fc)]:
            if rr>=2:
              for i in bv.get((rr,ll),[]): row[i]=row.get(i,0)+1
          # target sum beta at levels >= ttot? level lower = u+v+w-2; upper min(Q,u+v+w-2)? Wait formula target levels <= sum u_i - k = u+v+w-3? Let's rederive.
          # Sum levels >= (u+v+w) - (k-1) = u+v+w-2. Disjoint target levels <= u+v+w-3.
          # In q7 k=2: target j from t to min(Q,u+v-2): yes upper u+v-2 = sum u - k +? for k=2 sum u -2? They had min(Q,u+v-2). Hmm lower? Let's check: for k=2, A+B level >= u+v-1 (since u+v-1 <= t <= u+v+1). Disjoint β levels <=u+v-2. They included β levels j=t..min(Q,u+v-2). yes.
          # For k=3: sum levels >= u+v+w-2; disjoint β levels <= u+v+w-3.
          for l in range(ttot, min(Q,u+v+w-3)+1):
            for i in bv.get((ttot,l),[]): row[i]=row.get(i,0)+1
          # big M for absent beta strata among the 3
          nz=0
          for (ll,rr,pp,ff) in [(u,r,pia,fa),(v,s,pib,fb),(w,t,pic,fc)]:
            if rr>=2:
              row[N+pp]=row.get(N+pp,0)+M; nz+=1
          rhs=Bt + (k-1) - (fa if r==1 else 0) - (fb if s==1 else 0) - (fc if t==1 else 0) + nz*M
          # Wait sign: source fixed primitive counts subtract from RHS; beta sources variables LHS.
          # Equation: sum source sizes -(k-1)+ sum target beta <= Bt.
          # source primitive sum fixed -> move RHS: sum beta_source + sum target beta <= Bt + (k-1) - sum fixed prim.
          newA.append(row); newub.append(rhs)
    # append to model matrix
    rows=model['A']; ub=model['ub']
    total=rows.shape[1]
    addA=np.zeros((len(newA),total)); addu=np.zeros(len(newA))
    for ri,(d,u) in enumerate(zip(newA,newub)):
        for i,v in d.items(): addA[ri,i]=float(v)
        addu[ri]=float(u)
    m2=dict(model)
    m2['A']=np.vstack([rows,addA]) if len(newA) else rows
    m2['ub']=np.concatenate([ub,addu]) if len(newA) else ub
    return m2

if __name__=='__main__':
    p=(2,1,0,0,0,0,0); lam=F(0); mu=F(1,7); op=True
    m1=build_model(p,lam,mu,op,True)
    lb,nodes,best=branch_solve(m1,target=-1.0,maxnodes=500)
    print("k=2 only",lb,nodes)
    for k in [3]:
        m2=add_kfold_rows(m1,k=k)
        lb2,res=solve(m2)
        print("root with k",k,lb2,"rows",m2['A'].shape)
        lb2b,nodes2,best2=branch_solve(m2,target=-1.0,maxnodes=2000)
        print("branch k",k,lb2b,nodes2)

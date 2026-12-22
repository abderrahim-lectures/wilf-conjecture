#!/usr/bin/env python3
from math import comb
from itertools import combinations_with_replacement
from boolean_D import feasible_arrays, D_bool

def profiles(n):
    res=[]
    def rec(i, rem, cur):
        if i==7:
            if rem==0: res.append(tuple(cur))
            return
        for v in range(rem+1): rec(i+1, rem-v, cur+[v])
    for p1 in range(1,n+1): rec(1,n-p1,[p1])
    return res

def beta_table(cut,n,q=9):
    beta={}
    b={j:0 for j in range(2,10)}
    for r,s in cut:
        W=q+1-r; Br=comb(n+r-2,r)
        def lam(w):
            if w<=0: return 0
            if w>W: return 1
            return 1 if w>s else 0
        for j in range(r,q+1):
            val=Br*(lam(j-r+1)-lam(j-r))
            if val: beta[(j,r)]=val; b[j]+=val
    return beta,b

def check_C(p,beta,b,n,q=9):
    bd={1:p[0]-1}
    for j in range(2,8): bd[j]=p[j-1]
    bd={u:v for u,v in bd.items() if v>0}
    strata=[(u,1,None,bd[u]) for u in sorted(bd)]
    for (j,r),v in beta.items():
        if r>=2 and v>0: strata.append((j,r,None,v))
    # check all pairs
    for ia,(u,r,_,su) in enumerate(strata):
        for ib in range(ia,len(strata)):
            v,s,_,sv=strata[ib]
            t=r+s
            if t>q: continue
            lhs=su+sv
            for l in range(t,min(q,u+v-2)+1):
                lhs+=beta.get((l,t),0)
            if lhs>comb(n+t-2,t)+1:
                return False
    return True

if __name__=='__main__':
    arrs=feasible_arrays()
    import sys
    nlo=int(sys.argv[1]); nhi=int(sys.argv[2])
    for n in range(nlo,nhi+1):
        profs=profiles(n); surv=0; neg=0; examples=[]
        for p in profs:
            for cut in arrs:
                D,b=D_bool(cut,n)
                if D>=0: continue
                neg+=1
                bd={1:p[0]-1}
                for j in range(2,8): bd[j]=p[j-1]
                # also need b_j for j≤7 equal bd? beta table b_j counts decomposables; profile b_u=primitives; distinct variables; beta table itself computes b_j decomposable
                beta,b=beta_table(cut,n)
                if check_C(p,beta,b,n):
                    surv+=1
                    if len(examples)<5: examples.append((p,cut,D,beta,b))
        print('n',n,'profiles',len(profs),'arrs',len(arrs),'negD tables',neg,'survive C',surv)
        for e in examples: print('  SURV',e)

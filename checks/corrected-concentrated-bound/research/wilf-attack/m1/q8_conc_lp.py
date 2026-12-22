import sys, time, json
sys.path.insert(0,'../../../research/general-profiles')
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog

Q=8
BPS=sorted(set(F(a,b) for b in range(1,8) for a in range(b+1)))
def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def Kfun(n): return n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n
def cell_list():
    out=[]
    for i in range(len(BPS)-1):
        out.append((BPS[i],BPS[i],False))
        out.append((BPS[i],BPS[i+1],True))
    return out

def build_model(p, lam, mu, is_open, with_C):
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,8))
    b={1:p[0]-1}
    for j in range(2,8): b[j]=p[j-1]
    supp=[u for u in range(1,8) if b[u]>0]
    types=[]
    for r in range(2,Q+1):
        for cu in combinations_with_replacement(supp,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu)
            c1=n1+1-r
            if c1>=0: tmin=S+ffloor(F(c1)*lam)
            else: tmin=S+ffloor(F(c1)*mu)
            tmax=S+fceil(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi: types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=F(1) if (is_open and lam==0) else (F(1,lam.denominator) if is_open else F(0))
    const=F(Kfun(n))-n*Lp+lam*n+extra
    coeff=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,Q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    def hdict(r,w): return {i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(Q,r+w-1)}
    def h1(w): return sum(b.get(j,0) for j in range(1,min(w,7)+1))
    Hcache={(r,w):hdict(r,w) for w in range(1,Q) for r in range(2,Q+1)}
    for w in range(1,Q):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    bv={}
    for r in range(2,Q+1):
        for j in range(r,Q+1):
            bv[(r,j)]=[i for i,(ti,jj) in enumerate(vars_) if types[ti][0]==r and jj==j]
    pairs=[(r,j) for r in range(2,Q+1) for j in range(r,Q+1) if bv[(r,j)]]
    P=len(pairs); pid={pr:k for k,pr in enumerate(pairs)}
    if with_C:
        TOT=N+P; cvec=coeff+[F(0)]*P
        for (r,j) in pairs:
            d={i:1 for i in bv[(r,j)]}; d[N+pid[(r,j)]]=-F(comb(n+r-2,r)); add(d,0)
        for k in range(P): add({N+k:1},1)
        Mbig=F(sum(comb(n+r-2,r) for r in range(2,Q+1))+sum(b.values())+10)
        strata=[]
        for j in range(1,8):
            if b[j]>0: strata.append((j,1,None,b[j]))
        for (r,j) in pairs: strata.append((j,r,pid[(r,j)],None))
        for ia,(u,r,pia,fixa) in enumerate(strata):
            for ib in range(ia,len(strata)):
                v,s,pib,fixb=strata[ib]
                t=r+s; Bt=F(comb(n+t-2,t))
                d={}
                if t<=Q:
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                if r>=2:
                    for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                if s>=2:
                    for i in bv.get((s,v),[]): d[i]=d.get(i,0)+1
                cb=F(fixa if r==1 else 0)+F(fixb if s==1 else 0)
                nz=0
                if r>=2: d[N+pia]=d.get(N+pia,0)+Mbig; nz+=1
                if s>=2: d[N+pib]=d.get(N+pib,0)+Mbig; nz+=1
                add(d,Bt+1-cb+nz*Mbig)
    else:
        TOT=N; cvec=coeff
    # convert to numpy float
    A=np.zeros((len(rows),TOT)); ub=np.zeros(len(rows))
    for ri,(d,u) in enumerate(rows):
        for i,v in d.items(): A[ri,i]=float(v)
        ub[ri]=float(u)
    c=np.array([float(x) for x in cvec]); cc=float(const)
    return dict(c=c,A=A,ub=ub,const=cc,TOT=TOT,N=N,P=P,pairs=pairs,bv=bv,b=b,vars=vars_,types=types,constF=const)

def solve(model, fixed=None, with_C=False):
    fixed=fixed or {}
    N=model['N']; TOT=model['TOT']
    if TOT==0:
        class R: pass
        r=R(); r.x=[]
        return model['const'], r
    bounds=[(0,None)]*TOT
    for z,val in fixed.items():
        bounds[N+z]=(val,val)
    res=linprog(model['c'],A_ub=model['A'],b_ub=model['ub'],bounds=bounds,method='highs')
    if not res.success: return None,None
    return model['const']+res.fun, res

def branch_solve(model, target=-1.0, maxnodes=10000):
    # returns (minlower, tree) exploring support variables; use best-first
    import heapq
    N=model['N']
    # start with no fixed; we can branch on z that are fractional? Simpler branch on all z=0/1 via DFS until lower bound >= target? Wait we need certify min over all supports: min over branches.
    # Use DFS: lower bound of relaxation with current fixed; if >=target, prune. Else choose fractional z (or 0.5) and branch.
    best=[float('inf')]; nodes=[0]
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: return None
        lb,res=solve(model,fixed,True)
        if lb is None: return None
        if lb>best[0]: pass
        if lb>=target: return lb
        # find fractional z
        frac=None
        for z in range(model['P']):
            if z not in fixed:
                val=res.x[N+z]
                if 1e-7<val<1-1e-7:
                    frac=z;break
        if frac is None:
            # if integer support still below target, branch on an unfixed z anyway? if all z fixed/integer, this is leaf
            best[0]=min(best[0],lb)
            return lb
        l0=rec({**fixed,frac:0}); l1=rec({**fixed,frac:1})
        if l0 is None or l1 is None: return None
        return min(l0,l1)
    lb=rec({}); return lb,nodes[0],best[0]

if __name__=='__main__':
    t0=time.time()
    worst=(10,None)
    for n in range(3,9):
        p=tuple([n]+[0]*6)
        for lam,mu,op in cell_list():
            # try without C first
            m0=build_model(p,lam,mu,op,False)
            lb0,res=solve(m0)
            if lb0 is not None and lb0>=-1:
                continue
            # try with C branch
            m1=build_model(p,lam,mu,op,True)
            lb,nodes,best=branch_solve(m1,target=-1.0,maxnodes=500)
            print(f"n={n} cell {lam},{mu},{op}: LP0={lb0} withC_lb={lb} nodes={nodes} best={best}",flush=True)
            if lb is None or lb< -1:
                print("  FAIL/HARD",flush=True)
            if lb is not None and lb<worst[0]: worst=(lb,(n,lam,mu,op,lb0,nodes))
    print("done",time.time()-t0,"worst",worst)

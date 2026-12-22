from fractions import Fraction as F
from math import comb
import numpy as np, sys, time
from scipy.optimize import linprog
from strong_scan import Q, profiles, cells, build, Kfun

def add_extras(m):
    n=m['n']; b=m['b']; types=m['types']; vars_=m['vars']; N=m['N']
    bv={}
    for i,(ti,j) in enumerate(vars_):
        r=types[ti][0]; bv.setdefault((r,j),[]).append(i)
    rows=list(m['rows']); bs=list(m['bs'])
    def add(d,ub):
        dd={i:v for i,v in d.items() if v!=0}
        if dd: rows.append(dd); bs.append(float(ub))
    # L1a
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for i in bv[(r,u)]: d[i]=d.get(i,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
            if d: add(d,comb(n+t-2,t)+1)
    # L1b
    B2=comb(n,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for i in bv.get((2,l),[]): d[i]=d.get(i,0)+1
        if d: add(d,B2+1-2*b[u])
    # L2
    for u in sorted(b):
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    if d: add(d,Bt-b[v])
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    if d: add(d,Bt)
    # SC-h
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            for k in range(1,Q//r+1):
                for h in range(0,Q+1):
                    s=k*r+h
                    if s>Q: break
                    if h==0 and k<2: continue
                    if not any(k*u+h*jj-k-h+1>Q for jj in sorted(b)): continue
                    d={}
                    for idx in bv[(r,u)]: d[idx]=d.get(idx,0)+1
                    for j in range(s,Q+1):
                        for idx in bv.get((s,j),[]): d[idx]=d.get(idx,0)+1
                    if d: add(d,comb(n+s-2,s))
    for u in sorted(b):
        for h in range(1,Q+1):
            s=1+h
            if s>Q: break
            if not any(u+h*jj-h>Q for jj in sorted(b)): continue
            d={}
            for j in range(s,Q+1):
                for idx in bv.get((s,j),[]): d[idx]=d.get(idx,0)+1
            if d: add(d,comb(n+s-2,s)-b[u])
    # selfCk
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            for k in range(2,Q//r+1):
                t=k*r
                if t>Q: break
                d={}
                for idx in bv.get((r,u),[]): d[idx]=d.get(idx,0)+k
                for j in range(t,Q+1):
                    if j<=k*u-k or j>=k*u+k:
                        for idx in bv.get((t,j),[]): d[idx]=d.get(idx,0)+1
                if d: add(d,comb(n+t-2,t)+(k-1))
    for u in sorted(b):
        for k in range(2,Q+1):
            d={}
            for j in range(k,Q+1):
                if j<=k*u-k or j>=k*u+k:
                    for idx in bv.get((k,j),[]): d[idx]=d.get(idx,0)+1
            if d: add(d,comb(n+k-2,k)-k*b[u]+(k-1))
    m['rows']=rows; m['bs']=bs
    return m

def solve(m):
    if m['N']==0: return m['const']
    A=None;bb=None
    if m['rows']:
        A=np.zeros((len(m['rows']),m['N']))
        for ri,d in enumerate(m['rows']):
            for i,v in d.items(): A[ri,i]=v
        bb=np.array(m['bs'])
    res=linprog(np.array(m['c']),A_ub=A,b_ub=bb,bounds=[(0,None)]*m['N'],method='highs')
    if not res.success: return None
    return m['const']+res.fun

def main():
    n=int(sys.argv[1]) if len(sys.argv)>1 else 3
    cells_=cells()
    profiles_=list(profiles(n))
    print("profiles",len(profiles_))
    best=None; neg=0; cnt=0; worst=[]
    t0=time.time()
    for pi,p in enumerate(profiles_):
        pbest=None
        for lam,mu,op in cells_:
            m=add_extras(build(p,lam,mu,op))
            v=solve(m); cnt+=1
            if v is None: print("FAIL",p,lam,mu,op); return
            if v<-1e-7:
                neg+=1
                if len(worst)<30: worst.append((v,p,str(lam),str(mu),op))
            if pbest is None or v<pbest[0]: pbest=(v,str(lam),str(mu),op)
            if best is None or v<best[0]: best=(v,p,str(lam),str(mu),op,m['N'])
        if pbest[0]<-1e-7: print("PROFEARLY",p,pbest,flush=True)
    print("DONE cnt",cnt,"neg",neg,"best",best,"time",round(time.time()-t0,1))
    for w in worst[:15]: print("W",w)
if __name__=='__main__': main()

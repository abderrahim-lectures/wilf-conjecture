#!/usr/bin/env python3
"""Float scan of q=10 base relaxation including p_9>0 profiles."""
import sys, os, time
from math import comb
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
sys.path.insert(0,'scripts')
import model_all as M
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phifun(q,n): return n*n-comb(n+q-2,q-1)
def solve(model):
    N=model['N']; const=float(model['const'])
    if N==0: return const
    rows=model['rows']; A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    return const+res.fun

def profiles_p9(n,q=10):
    # p1..p9 sum n, p1>=1,p9>=1
    parts=q-1
    # distribute rem n-p1-p9 over p2..p8 (parts-2 =7)
    def rec(i,rem):
        if i==parts-1: # i=8? fill p8? let's index carefully
            yield (rem,); return
        for v in range(rem+1):
            for t in rec(i+1,rem-v): yield (v,)+t
    for p1 in range(1,n):
        for p9 in range(1,n-p1+1):
            rem=n-p1-p9
            # p2..p8: 7 parts
            def rec7(i,rem):
                if i==6: yield (rem,); return
                for v in range(rem+1):
                    for t in rec7(i+1,rem-v): yield (v,)+t
            for mid in rec7(0,rem):
                yield (p1,)+mid+(p9,)

def work(args):
    q,n,p,cells=args
    shift=Phifun(q,n)-Bfun(q,n)
    best=None
    for lam,mu,op in cells:
        m=M.build_all(p,lam,mu,op,q)
        v=solve(m)
        if v is None: return (p,None,None)
        lb=v+shift
        if best is None or lb<best[0]: best=(lb,str(lam),str(mu),op)
    return (p,best,None)

def main():
    q=10; nlo=int(sys.argv[1]); nhi=int(sys.argv[2]); ncpu=int(sys.argv[3]) if len(sys.argv)>3 else 4
    cells=M.cell_list(q)
    tasks=[]
    for n in range(nlo,nhi+1):
        for p in profiles_p9(n,q): tasks.append((q,n,p,cells))
    print('tasks',len(tasks),flush=True)
    t0=time.time(); best=None; bad=[]; done=0
    with Pool(ncpu) as pool:
        for p,b,err in pool.imap_unordered(work,tasks,chunksize=1):
            done+=1
            if b is None: print('ERR',p,err,flush=True); continue
            n=sum(p); m=b[0]
            if best is None or m<best[0]: best=(m,n,p,b)
            if m<=-1: bad.append((m,n,p,b))
            if done%200==0: print(f'{done}/{len(tasks)} elapsed {time.time()-t0:.0f}s best {best} bad {len(bad)}',flush=True)
    print('DONE n',nlo,nhi,'tasks',len(tasks),'time',time.time()-t0,'worst',best,'bad',len(bad),flush=True)
    print('bad sample',bad[:10])
if __name__=='__main__': main()

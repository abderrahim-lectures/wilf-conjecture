import sys, time, json
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
from qmodel10 import *

Q=10
def float_val(model):
    N=model['N']; const=float(model['const'])
    if N==0: return const
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['cvec']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    return const+res.fun

CELLS=None
def work(p):
    global CELLS
    q=Q; n=sum(p); shift=Phi(q,n)-Bfun(q,n)
    worst=None; bad=[]
    for lam,mu,op in CELLS:
        m=build_exact(p,lam,mu,op,q)
        v=float_val(m)
        if v is None:
            bad.append((p,str(lam),str(mu),op,'lp_fail')); continue
        lb=v+shift
        if worst is None or lb<worst[0]:
            worst=(lb,str(lam),str(mu),op,v)
        if lb<=-1:
            bad.append((p,str(lam),str(mu),op,v,lb))
    return (p,worst,bad)

def main():
    nlo=int(sys.argv[1]); nhi=int(sys.argv[2]); outfn=sys.argv[3]
    global CELLS
    CELLS=cell_list(Q)
    tasks=[p for n in range(nlo,nhi+1) for p in all_profiles(n,Q)]
    print('tasks',len(tasks),'cells',len(CELLS),flush=True)
    t0=time.time(); done=0
    worst={}; bads=[]
    with open(outfn,'w') as f:
        with Pool(4) as pool:
            for p,worstp,bad in pool.imap_unordered(work,tasks,chunksize=1):
                done+=1
                n=sum(p)
                if worstp is not None:
                    if n not in worst or worstp[0]<worst[n][0]: worst[n]=(worstp[0],p,worstp)
                for b in bad: bads.append(b); f.write(json.dumps({'bad':list(b if not isinstance(b,tuple) else map(str,b))})+'\n')
                if done%100==0:
                    print(done,'/',len(tasks),'elapsed',round(time.time()-t0,1),'worst', {k:round(v[0],4) for k,v in sorted(worst.items())},'bad',len(bads),flush=True)
    print('DONE',done,'elapsed',time.time()-t0)
    for n in sorted(worst): print('n',n,'worst lb',worst[n][0],'p',worst[n][1],'cell',worst[n][2])
    print('bad total',len(bads))
    for b in bads[:20]: print('BAD',b)

if __name__=='__main__': main()

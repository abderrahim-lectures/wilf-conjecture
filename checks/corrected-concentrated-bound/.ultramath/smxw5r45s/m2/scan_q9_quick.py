import sys,time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
from q9model import build_model, all_profiles, cell_list
import add_ineq9 as AI

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def work(args):
    p,cells=args
    mins=None; bad=[]
    for lam,mu,op in cells:
        m=build_model(p,lam,mu,op,with_C=False); N=m['N']
        if N==0:
            lb=float(m['const'])
        else:
            rows=ext_rows(m); c=np.array([float(x) for x in m['c']]); M=len(rows)
            A=np.zeros((M,N)); bb=np.zeros(M)
            for i,(d,ub) in enumerate(rows):
                for k,v in d.items(): A[i,k]=float(v)
                bb[i]=float(ub)
            res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
            lb=float(m['const'])+res.fun if res.success else None
        rec=(lb,tuple(p),str(lam),str(mu),op,N)
        if mins is None or (lb is not None and lb<mins[0]): mins=rec
        if lb is None or lb<=-0.9: bad.append(rec)
    return mins,bad

def main(nlo,nhi):
    cells=cell_list(); tasks=[]
    for n in range(nlo,nhi+1):
        for p in all_profiles(n): tasks.append((p,cells))
    t0=time.time(); mins=[]; allbad=[]
    with Pool(4) as pool:
        for i,(mn,bad) in enumerate(pool.imap_unordered(work,tasks,chunksize=2)):
            mins.append(mn); allbad.extend(bad)
            if (i+1)%50==0: print(f'{i+1}/{len(tasks)} bad {len(allbad)} t {time.time()-t0:.0f}s',flush=True)
    mins.sort(key=lambda x:(x[0] is None, x[0] if x[0] is not None else 0)); allbad.sort(key=lambda x:(x[0] is None, x[0] if x[0] is not None else 0))
    print('DONE',len(tasks),'profiles',len(allbad),'bad cases','time',time.time()-t0)
    print('MIN20:')
    for r in mins[:20]: print(r)
    print('BAD first 30:')
    for r in allbad[:30]: print(r)

if __name__=='__main__':
    main(int(sys.argv[1]),int(sys.argv[2]))

import sys, importlib
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool

def get_mods(q):
    return importlib.import_module(f'q{q}model'), importlib.import_module(f'add_ineq{q}' if q>8 else 'add_ineq')

def work(args):
    q,n,cells=args
    QM,AI=get_mods(q)
    def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)
    p=tuple([n]+[0]*(q-2))
    weak=[]; worst=None
    for lam,mu,op in cells:
        m=QM.build_model(p,lam,mu,op,with_C=False); N=m['N']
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
        if worst is None or lb<worst[0]: worst=(lb,str(lam),str(mu),op)
        if lb is None or lb<=-0.9999: weak.append((round(lb,4) if lb is not None else None,str(lam),str(mu),op))
    return q,n,worst,weak

if __name__=='__main__':
    q=int(sys.argv[1]); nlo=int(sys.argv[2]); nhi=int(sys.argv[3])
    QM,AI=get_mods(q); cells=QM.cell_list()
    tasks=[(q,n,cells) for n in range(nlo,nhi+1)]
    with Pool(4) as pool:
        for q,n,worst,weak in pool.imap_unordered(work,tasks):
            print(f'q={q} conc n={n} worst={worst} weak={len(weak)} {weak[:4]}',flush=True)

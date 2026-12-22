import sys, json, time
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
sys.path.insert(0,'scripts')
from q9model import build_model, cell_list
import add_ineq9 as AI
import add_strong as AS
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)+AS.add_strong_rows(m)

def solve(m,rows):
    N=m['N']
    if N==0: return float(m['const'])
    M=len(rows); A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    res=linprog([float(x) for x in m['c']],A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    return float(m['const'])+res.fun if res.success else None

def work(args):
    p,cells=args; out=[]
    for lam,mu,op in cells:
        m=build_model(p,lam,mu,op,with_C=False); rows=ext_rows(m)
        v=solve(m,rows)
        if v is None or v<=-1+1e-7: out.append((v,p,str(lam),str(mu),op,m['N']))
    return out

if __name__=='__main__':
    data=json.load(open('/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/certs/q9_scan_conflict.json'))
    profs=sorted(set(tuple(b['p']) for b in data['bad']))
    cells=cell_list(); tot=0; bad=[]; t0=time.time()
    with Pool(4) as pool:
        for res in pool.imap_unordered(work,[(p,cells) for p in profs]):
            tot+=1; bad.extend(res)
    bad.sort(key=lambda x:(x[0] is None, x[0] if x[0] is not None else 0))
    print('profiles',tot,'bad cases',len(bad),'time',time.time()-t0)
    for r in bad[:80]: print(r)
    json.dump(bad,open('certs/residual_strong.json','w'),default=str)

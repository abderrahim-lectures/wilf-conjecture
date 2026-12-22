import sys, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
sys.path.insert(0,'scripts')
from q8model import build_model

def solve_node(model, fixed):
    N=len(model['c']); M=len(model['rows'])
    keep=[i for i in range(N) if i not in fixed]
    pos={old:new for new,old in enumerate(keep)}
    const=float(model['const'])
    for old,v in fixed.items(): const += float(model['c'][old])*v
    if not keep:
        # check constraints constant
        for d,ub in model['rows']:
            rhs=float(ub)-sum(float(v)*fixed[old] for old,v in d.items() if old in fixed)
            if rhs < -1e-9: return None,None
        return const, np.array([])
    c=np.array([float(model['c'][i]) for i in keep])
    A_rows=[]; b_rows=[]
    for d,ub in model['rows']:
        r=float(ub); dd={}
        for old,v in d.items():
            if old in fixed: r-=float(v)*fixed[old]
            else: dd[pos[old]]=float(v)
        if dd: A_rows.append(dd); b_rows.append(r)
        elif r < -1e-9: return None,None
    A=np.zeros((len(A_rows),len(keep))); b=np.array(b_rows)
    for i,dd in enumerate(A_rows):
        for k,v in dd.items(): A[i,k]=v
    bounds=[(0,1) if old>=model['N'] else (0,None) for old in keep]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None,None
    xf=np.zeros(N)
    for j,old in enumerate(keep): xf[old]=res.x[j]
    for old,v in fixed.items(): xf[old]=v
    return const+res.fun, xf

def bb_z(model, maxnodes=5000):
    stack=[{}]; nodes=0; leaves=0
    while stack:
        fixed=stack.pop(); nodes+=1
        val,xf=solve_node(model,fixed)
        if val is None or val > -1 + 1e-7:
            leaves+=1; continue
        # branch fractional z
        best=None; bestv=0
        for i in range(model['N'], model['TOT']):
            if i in fixed: continue
            v=xf[i]; score=min(v,1-v)
            if score>1e-6 and score>bestv:
                bestv=score; best=i
        if best is None:
            # no fractional z; need x branching or fail
            return ('FAIL', nodes, leaves, val, xf)
        stack.append({**fixed,best:0}); stack.append({**fixed,best:1})
        if nodes>maxnodes: return ('MAX',nodes,leaves,None,None)
    return ('OK',nodes,leaves,None,None)

bad=[]
for fn in ['certs/q8_lp_bad_n3_5.json','certs/q8_lp_bad_n6_8.json']:
    for line in open(fn):
        if line.strip(): bad.append(json.loads(line))
print('total bad',len(bad))
t0=time.time()
for bi,b in enumerate(bad):
    p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
    m=build_model(p,lam,mu,op,with_C=True)
    t1=time.time()
    r=bb_z(m)
    if r[0]!='OK':
        print(bi,p,b['lam'],b['mu'],op,'->',r[0],r[1],r[2],r[3],'time %.1f'%(time.time()-t1),flush=True)
print('done time %.1f'%(time.time()-t0))

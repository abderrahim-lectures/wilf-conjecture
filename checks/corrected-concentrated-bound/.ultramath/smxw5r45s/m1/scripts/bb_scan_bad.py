import sys, json, time, ast
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
sys.path.insert(0,'scripts')
from qmodel import build_model

def solve_node(model, fixed):
    N=len(model['c']); M=len(model['rows'])
    keep=[i for i in range(N) if i not in fixed]
    pos={old:new for new,old in enumerate(keep)}
    const=float(model['const'])
    for old,v in fixed.items(): const += float(model['c'][old])*v
    if not keep:
        for d,ub in model['rows']:
            rhs=float(ub)-sum(float(v)*fixed[old] for old,v in d.items() if old in fixed)
            if rhs < -1e-9: return None,None
        return const,np.array([])
    c=np.array([float(model['c'][i]) for i in keep])
    A_rows=[];b_rows=[]
    for d,ub in model['rows']:
        r=float(ub); dd={}
        for old,v in d.items():
            if old in fixed: r-=float(v)*fixed[old]
            else: dd[pos[old]]=float(v)
        if dd: A_rows.append(dd); b_rows.append(r)
        elif r<-1e-9: return None,None
    A=np.zeros((len(A_rows),len(keep))); b=np.array(b_rows)
    for i,dd in enumerate(A_rows):
        for k,v in dd.items(): A[i,k]=v
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*len(keep),method='highs')
    if not res.success: return None,None
    xf=np.zeros(N)
    for j,old in enumerate(keep): xf[old]=res.x[j]
    for old,v in fixed.items(): xf[old]=v
    return const+res.fun,xf

def bb_z(model, maxnodes=10000):
    stack=[{}]; nodes=0; leaves=0
    while stack:
        fixed=stack.pop(); nodes+=1
        val,xf=solve_node(model,fixed)
        if val is None or val > -1+1e-7: leaves+=1; continue
        best=None; bestv=0
        for i in range(model['N'],model['TOT']):
            if i in fixed: continue
            v=xf[i]; sc=min(v,1-v)
            if sc>1e-6 and sc>bestv: bestv=sc; best=i
        if best is None:
            # try x fractional info
            xfr=[(i,xf[i]) for i in range(model['N']) if i not in fixed and abs(xf[i]-round(xf[i]))>1e-6]
            return ('FAIL_Z',nodes,leaves,val,xfr[:5])
        stack.append({**fixed,best:0}); stack.append({**fixed,best:1})
        if nodes>maxnodes: return ('MAX',nodes,leaves,None,None)
    return ('OK',nodes,leaves,None,None)

def parse_bad(fn):
    lines=open(fn).read().splitlines()
    start=lines.index('BAD:'); end=lines.index('MIN per profile:')
    return [ast.literal_eval(l) for l in lines[start+1:end] if l.startswith('(')]

if __name__=='__main__':
    q=int(sys.argv[1]); fn=sys.argv[2]
    bad=parse_bad(fn)
    print('q',q,'bad',len(bad))
    t0=time.time(); fails=[]
    for bi,(v,p,lam_s,mu_s,op,N) in enumerate(bad):
        p=tuple(p); lam=F(lam_s); mu=F(mu_s); op=bool(op)
        m=build_model(p,lam,mu,op,with_C=True,q=q)
        r=bb_z(m)
        if r[0]!='OK':
            fails.append((p,lam_s,mu_s,op,r))
            print('FAIL',p,lam_s,mu_s,op,r,flush=True)
    print('done fails',len(fails),'time',time.time()-t0)

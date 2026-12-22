import sys, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
sys.path.insert(0,'scripts')
from qmodel import build_model

def xcaps(model):
    return [model['types'][ti][2] for ti,j in model['vars']]

def solve_lp_bounds(model, lb, ub):
    """lb,ub dicts var->number for finite bounds; default x>=0, z row handles upper."""
    N=len(model['c']); M=len(model['rows'])
    c=np.array([float(x) for x in model['c']])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,u) in enumerate(model['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    bounds=[]
    for k in range(N):
        l=lb.get(k,0); u=ub.get(k,None)
        bounds.append((l,u))
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None,None
    # objective includes const only (bounds handled via linprog objective)
    return float(model['const'])+res.fun, res.x

def bb(model, maxnodes=3000):
    caps=xcaps(model)
    N=model['N']; TOT=model['TOT']
    stack=[({}, {})]  # (lb,ub)
    nodes=0; leaves=0; maxd=0
    while stack:
        lb,ub=stack.pop(); nodes+=1; maxd=max(maxd,len(lb)+len(ub))
        val,x=solve_lp_bounds(model,lb,ub)
        if val is None or val > -1+1e-7:
            leaves+=1; continue
        # choose fractional variable: z first then x
        cand=None; bestscore=0; kind=None
        for i in range(N,TOT):
            l=lb.get(i,0); u=ub.get(i,1)
            if u-l<0.5: continue
            v=x[i]; frac=min(v-l,u-v)
            if frac>1e-6:
                sc=min(v-l,u-v)
                if sc>bestscore: bestscore=sc; cand=i; kind='z'
        if cand is None:
            for i in range(N):
                l=lb.get(i,0); u=ub.get(i,caps[i])
                v=x[i]; fl=np.floor(v); ce=np.ceil(v)
                if v-fl>1e-6 and ce-v>1e-6:
                    sc=min(v-fl,ce-v)
                    if sc>bestscore: bestscore=sc; cand=i; kind='x'
                elif v-fl>1e-6 and abs(v-fl)<1e-6 and False: pass
        if cand is None:
            # check if any x variable fractional in simple sense
            xf=[(i,x[i],lb.get(i,0),ub.get(i,caps[i])) for i in range(N) if abs(x[i]-round(x[i]))>1e-5 and lb.get(i,0)-1e-9<=x[i]<=ub.get(i,caps[i])+1e-9]
            return ('FAIL',nodes,leaves,val,xf[:5])
        i=cand
        if kind=='z':
            # branch z=0 (ub=0) and z=1 (lb=1)
            stack.append((lb, {**ub, i:0}))
            stack.append(({**lb, i:1}, ub))
        else:
            v=x[i]; fl=int(np.floor(v)); ce=fl+1
            # branch x<=fl and x>=ce
            stack.append((lb, {**ub, i:fl}))
            stack.append(({**lb, i:ce}, ub))
        if nodes>maxnodes: return ('MAX',nodes,leaves,None,None)
    return ('OK',nodes,leaves,maxd,None)

if __name__=='__main__':
    q=int(sys.argv[1]); data=json.load(open(sys.argv[2]))
    bad=data['bad']
    print('q',q,'bad',len(bad))
    t0=time.time(); fails=[]; mx=(0,None); totnodes=0
    for bi,b in enumerate(bad):
        p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
        m=build_model(p,lam,mu,op,with_C=True,q=q)
        t1=time.time()
        r=bb(m,maxnodes=3000)
        totnodes+=r[1]
        if r[0]!='OK':
            fails.append((p,b['lam'],b['mu'],b['op'],r))
            print('FAIL',bi,p,b['lam'],b['mu'],b['op'],r,flush=True)
        elif r[1]>mx[0]:
            mx=(r[1],(p,b['lam'],b['mu'],b['op'],r));
        if (bi+1)%20==0: print(f'{bi+1}/{len(bad)} elapsed {time.time()-t0:.1f} totnodes {totnodes} max {mx[0]}',flush=True)
    print('DONE fails',len(fails),'totnodes',totnodes,'max',mx,'time',time.time()-t0)

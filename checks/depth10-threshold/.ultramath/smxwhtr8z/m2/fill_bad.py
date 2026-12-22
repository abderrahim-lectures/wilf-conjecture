import sys, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q10_core import *
import gen_q10 as G

bad_cases = [
 (9,(3,0,2,3,0,1,0,0),'7/9','7/9',0),
 (9,(3,0,2,3,0,1,0,0),'7/9','4/5',1),
 (9,(8,0,0,0,1,0,0,0),'4/9','4/9',0),
 (9,(8,0,0,0,1,0,0,0),'4/9','1/2',1),
 (9,(4,0,3,1,0,0,1,0),'7/9','7/9',0),
 (9,(4,0,3,1,0,0,1,0),'7/9','4/5',1),
]
DENS2=(10**3,10**4,10**5,10**6,10**7,10**9,10**12,10**15,10**18,10**21,10**24,10**30,10**40,10**50)

def solve_variant(model, method):
    N=model['N']; const=float(model['const']); rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['cvec']])
    kw={}
    if method=='highs': kw=dict(method='highs')
    elif method=='highs-ds': kw=dict(method='highs-ds')
    elif method=='highs-ipm': kw=dict(method='highs-ipm')
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method=method)
    if not res.success: return None,None,None
    return const+res.fun,res.ineqlin.marginals,res

def try_marg(model,marg,target):
    if marg is None: return None,None
    # drop tiny
    for thresh in [1e-9,1e-8,1e-7,1e-10,1e-11,1e-12]:
        for den in DENS2:
            y=[F(float(v)).limit_denominator(den) if abs(v)>thresh else F(0) for v in marg]
            yp=[[i,yi.numerator,yi.denominator] for i,yi in enumerate(y) if yi!=0]
            try:
                lb=verify_dual(model,yp,target)
                return yp,lb
            except AssertionError:
                continue
    return None,None

for (n,p,ls,ms,op) in bad_cases:
    lam=F(ls); mu=F(ms); op=bool(op)
    model=build_exact(tuple(p),lam,mu,op,Q)
    shift=F(Phi(Q,n)-Bfun(Q,n)); target=F(-1)-shift
    print('CASE',n,p,ls,ms,op,'N',model['N'],'rows',len(model['rows']))
    ok=False
    for meth in ['highs','highs-ds','highs-ipm']:
        v,marg,res=solve_variant(model,meth)
        if marg is None: print(' ',meth,'fail'); continue
        yp,lb=try_marg(model,marg,target)
        print(' ',meth,'v',v,'got',yp is not None, 'lb',lb)
        if yp is not None:
            rec=dict(n=n,p=list(p),lam=ls,mu=ms,op=int(op),y=yp,lower_num=lb.numerator,lower_den=lb.denominator)
            print('RECORD_JSON',json.dumps(rec,separators=(',',':')))
            ok=True; break
    if not ok:
        # active dual fallback with extended dens (copy logic)
        print('  trying active fallback')
        for meth in ['highs','highs-ds']:
            v,marg,res=solve_variant(model,meth)
            if res is None: continue
            x=res.x; yf=res.ineqlin.marginals
            supp=[i for i in range(len(model['rows'])) if abs(yf[i])>1e-9]
            pos=[k for k in range(model['N']) if x[k]>1e-9]
            print('  supp',len(supp),'pos',len(pos))
            import sympy as sp
            rows=model['rows']
            Mmat=sp.Matrix([[sp.Rational(F(rows[i][0].get(k,0)).numerator,F(rows[i][0].get(k,0)).denominator) for i in supp] for k in pos])
            rvec=sp.Matrix([sp.Rational(F(model['cvec'][k]).numerator,F(model['cvec'][k]).denominator) for k in pos])
            sols=list(sp.linsolve((Mmat,rvec)))
            if not sols: print('  no sols'); continue
            sol=sols[0]
            free=sorted(list(set().union(*[v_.free_symbols for v_ in sol])),key=str) if any(v_.free_symbols for v_ in sol) else []
            print('  free',len(free))
            subs0={s:sp.Integer(0) for s in free}
            y0=[F(0)]*len(rows); V=[]
            for idx,i in enumerate(supp):
                val=sol[idx].subs(subs0); y0[i]=F(int(val.p),int(val.q))
            for s in free:
                vec=[F(0)]*len(rows)
                for idx,i in enumerate(supp):
                    val=sp.diff(sol[idx],s).subs(subs0); vec[i]=F(int(val.p),int(val.q))
                V.append(vec)
            K=len(free)
            if K==0:
                y=y0
                if all(yi<=0 for yi in y):
                    yp=[[i,yi.numerator,yi.denominator] for i,yi in enumerate(y) if yi!=0]
                    try:
                        lb=verify_dual(model,yp,F(-10**18))
                        rec=dict(n=n,p=list(p),lam=ls,mu=ms,op=int(op),y=yp,lower_num=lb.numerator,lower_den=lb.denominator)
                        print('RECORD_JSON',json.dumps(rec,separators=(',',':'))); ok=True; break
                    except AssertionError as e: print('  verify fail',e)
            else:
                ATV=[[F(0) for _ in range(K)] for _ in range(model['N'])]
                ATy0=[F(0)]*model['N']
                for i,(d,ub) in enumerate(rows):
                    for k,v_ in d.items():
                        vv=F(v_); ATy0[k]+=vv*y0[i]
                        for f in range(K): ATV[k][f]+=vv*V[f][i]
                Arows=[]; brows=[]
                for k in range(model['N']):
                    Arows.append([float(ATV[k][f]) for f in range(K)]+[1.0]); brows.append(float(F(model['cvec'][k])-ATy0[k]))
                for i in range(len(rows)):
                    Arows.append([float(V[f][i]) for f in range(K)]+[0.0]); brows.append(float(-y0[i]))
                rr=linprog([0.0]*K+[-1.0],A_ub=np.array(Arows),b_ub=np.array(brows),bounds=[(-1e9,1e9)]*K+[(None,None)],method='highs')
                if not rr.success: print('  param LP fail'); continue
                for D in [10**6,10**9,10**12,10**15,10**18,10**24,10**30]:
                    alpha=[F(float(a)).limit_denominator(D) for a in rr.x[:K]]
                    y=[y0[i]+sum(alpha[f]*V[f][i] for f in range(K)) for i in range(len(rows))]
                    if any(yi>0 for yi in y): continue
                    yp=[[i,yi.numerator,yi.denominator] for i,yi in enumerate(y) if yi!=0]
                    try:
                        lb=verify_dual(model,yp,F(-10**18))
                        rec=dict(n=n,p=list(p),lam=ls,mu=ms,op=int(op),y=yp,lower_num=lb.numerator,lower_den=lb.denominator)
                        print('RECORD_JSON',json.dumps(rec,separators=(',',':'))); ok=True; break
                    except AssertionError: continue
                if ok: break

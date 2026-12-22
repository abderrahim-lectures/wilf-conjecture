"""Exact rational model + float oracle for the q=8 general-profile LP/carry relaxation.

Rows are stored exactly as sparse integer dictionaries with integer upper bounds.
Objective coefficients are Fractions (integer + lambda); const is Fraction.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog

Q=8
BPS=sorted(set(F(a,b) for b in range(1,8) for a in range(b+1)))

def cell_list():
    out=[]
    for i in range(len(BPS)-1):
        out.append((BPS[i],BPS[i],False))
        out.append((BPS[i],BPS[i+1],True))
    return out

def ffloor_f(x):
    return x.numerator//x.denominator
def fceil_f(x):
    return -((-x.numerator)//x.denominator)

def Kfun(n):
    return n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n

def build_exact(p, lam, mu, is_open, with_C):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,Q))
    b={1:p[0]-1}
    for j in range(2,Q): b[j]=p[j-1]
    supp=[u for u in range(1,Q) if b[u]>0]
    types=[]
    for r in range(2,Q+1):
        for cu in combinations_with_replacement(supp,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu)
            c1=n1+1-r
            if c1>=0:
                tmin=S+ffloor_f(F(c1)*lam)
            else:
                tmin=S+ffloor_f(F(c1)*mu)
            tmax=S+fceil_f(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi:
                types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=F(1) if (is_open and lam==0) else (F(1,lam.denominator) if is_open else F(0))
    const=F(Kfun(n))-n*Lp+lam*n+extra
    cvec=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
    rows=[]  # list [dict int->int, int ub]
    def add(d,ub):
        dd={i:int(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,int(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,Q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    def hdict(r,w):
        return {i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(Q,r+w-1)}
    def h1(w):
        return sum(b.get(j,0) for j in range(1,min(w,Q-1)+1))
    Hcache={(r,w):hdict(r,w) for w in range(1,Q) for r in range(2,Q+1)}
    for w in range(1,Q):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    bv={}
    for r in range(2,Q+1):
        for j in range(r,Q+1):
            bv[(r,j)]=[i for i,(ti,jj) in enumerate(vars_) if types[ti][0]==r and jj==j]
    pairs=[(r,j) for r in range(2,Q+1) for j in range(r,Q+1) if bv[(r,j)]]
    P=len(pairs); pid={pr:k for k,pr in enumerate(pairs)}
    if with_C:
        TOT=N+P
        cvec=cvec+[F(0)]*P
        for (r,j) in pairs:
            d={i:1 for i in bv[(r,j)]}; d[N+pid[(r,j)]]=-comb(n+r-2,r); add(d,0)
        for k in range(P): add({N+k:1},1)
        Mbig=sum(comb(n+r-2,r) for r in range(2,Q+1))+sum(b.values())+10
        strata=[]
        for j in range(1,Q):
            if b[j]>0: strata.append((j,1,None,b[j]))
        for (r,j) in pairs: strata.append((j,r,pid[(r,j)],None))
        for ia,(u,r,pia,fixa) in enumerate(strata):
            for ib in range(ia,len(strata)):
                v,s,pib,fixb=strata[ib]
                t=r+s; Bt=comb(n+t-2,t)
                d={}
                if t<=Q:
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                if r>=2:
                    for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                if s>=2:
                    for i in bv.get((s,v),[]): d[i]=d.get(i,0)+1
                cb=(fixa if r==1 else 0)+(fixb if s==1 else 0)
                nz=0
                if r>=2: d[N+pia]=d.get(N+pia,0)+Mbig; nz+=1
                if s>=2: d[N+pib]=d.get(N+pib,0)+Mbig; nz+=1
                add(d,Bt+1-cb+nz*Mbig)
    else:
        TOT=N
    return dict(p=tuple(p),lam=lam,mu=mu,is_open=is_open,with_C=with_C,
                n=n,N=N,P=P,TOT=TOT,rows=rows,cvec=cvec,const=const,
                types=types,vars=vars_,pairs=pairs,b=b,bv=bv)

def model_matrix(model):
    key='_mat'
    if key in model: return model[key]
    M=len(model['rows']); TOT=model['TOT']
    A=np.zeros((M,TOT)); ub=np.zeros(M)
    for ri,(d,u) in enumerate(model['rows']):
        for i,v in d.items(): A[ri,i]=float(v)
        ub[ri]=float(u)
    c=np.array([float(x) for x in model['cvec']])
    model[key]=(A,ub,c)
    return model[key]

def solve_float(model, fixed=None):
    fixed=fixed or {}
    A,ub,c=model_matrix(model)
    TOT=model['TOT']
    if TOT==0:
        class R: pass
        r=R(); r.fun=0.0; r.x=[]
        class I: pass
        ii=I(); ii.marginals=[]; r.ineqlin=ii
        return float(model['const']), r
    bounds=[(0,None)]*TOT
    for i,v in fixed.items(): bounds[i]=(int(v),int(v))
    res=linprog(c,A_ub=A,b_ub=ub,bounds=bounds,method='highs')
    if not res.success: return None,res
    return float(model['const'])+res.fun, res

def dual_to_fraction(model, y_raw, fixed=None, denoms=(100,1000,10**4,10**6,10**9,10**12)):
    """Try to convert float duals (marginals) into exact feasible rationals.
    Returns (ysparse list of (row_idx, Fraction), lower Fraction) or None."""
    fixed=fixed or {}
    TOT=model['TOT']; M=len(model['rows'])
    for D in denoms:
        # candidate sparse y
        ysparse=[]
        for i,v in enumerate(y_raw):
            fv=float(v)
            if abs(fv)<1e-12: continue
            q=min(F(0),F(fv).limit_denominator(D))
            if q!=0: ysparse.append((i,q))
        # compute acc only for variables appearing; and check fixed not violated
        acc={}
        dobj=F(0)
        ok=True
        for i,yi in ysparse:
            d,ub=model['rows'][i]
            rhs=F(ub)
            for k,a in d.items():
                if k in fixed: rhs-=a*fixed[k]
                else: acc[k]=acc.get(k,F(0))+yi*a
            dobj+=yi*rhs
        # dual feasibility on unfixed vars
        for k,val in acc.items():
            if val>model['cvec'][k]:
                ok=False; break
        if not ok: continue
        # lower bound
        lb=model['const']+dobj
        for k,v in fixed.items(): lb+=model['cvec'][k]*v
        return ysparse,lb
    return None

def verify_dual(model, fixed, ysparse, target=F(-1)):
    fixed=fixed or {}
    TOT=model['TOT']
    acc={}
    dobj=F(0)
    for i,yi in ysparse:
        yi=F(yi)
        if yi>0: raise AssertionError(('dual positive',i))
        d,ub=model['rows'][i]
        rhs=F(ub)
        for k,a in d.items():
            if k in fixed: rhs-=a*F(fixed[k])
            else: acc[k]=acc.get(k,F(0))+yi*a
        dobj+=yi*rhs
    for k,val in acc.items():
        if val>model['cvec'][k]:
            raise AssertionError(('dual infeasible',k,val,model['cvec'][k]))
    lb=model['const']+dobj
    for k,v in fixed.items(): lb+=model['cvec'][k]*F(v)
    if lb<=target:
        raise AssertionError(('weak bound',lb,target))
    return lb

def farkas_float(model, fixed=None):
    """Return float Farkas y>=0 for infeasibility of model with fixed vars, or None."""
    fixed=fixed or {}
    import numpy as np
    from scipy.optimize import linprog
    A,ub,c=model_matrix(model); TOT=model['TOT']; M=len(model['rows'])
    if TOT==0: return None
    rhs=ub.copy()
    fixed_items=list(fixed.items())
    if fixed_items:
        ks=[k for k,v in fixed_items]; vs=np.array([float(v) for k,v in fixed_items])
        rhs=rhs-A[:,ks]@vs
    unf=[k for k in range(TOT) if k not in fixed]
    if not unf:
        # no variables: infeasible iff any rhs<0 directly; Farkas y=e_i
        idx=[i for i in range(M) if rhs[i]<-1e-9]
        if idx:
            y=np.zeros(M); y[idx[0]]=1.0; return y
        return None
    res=linprog(np.zeros(M),A_ub=-A[:,unf].T,b_ub=np.zeros(len(unf)),
                A_eq=rhs.reshape(1,-1),b_eq=np.array([-1.0]),
                bounds=[(0,None)]*M,method='highs')
    if res.success:
        return res.x
    return None

def farkas_to_fraction(model, y_raw, fixed=None, denoms=(100,1000,10**4,10**6,10**9,10**12)):
    fixed=fixed or {}
    TOT=model['TOT']; M=len(model['rows'])
    for D in denoms:
        ys=[]
        for i,v in enumerate(y_raw):
            fv=float(v)
            if abs(fv)<1e-12: continue
            q=max(F(0),F(fv).limit_denominator(D))
            if q!=0: ys.append((i,q))
        rhs=[]
        ok=True
        # compute rhs dot y
        val=F(0)
        acc={}
        for i,yi in ys:
            d,ub=model['rows'][i]
            r=F(ub)
            for k,a in d.items():
                if k in fixed: r-=a*fixed[k]
                else: acc[k]=acc.get(k,F(0))+yi*a
            val+=yi*r
        if val>=0: continue
        # need acc[k]>=0 for all unfixed k that appear; variables not appearing have 0>=0
        if any(v<0 for v in acc.values()): continue
        return ys
    return None

def verify_farkas(model, fixed, ys, target=F(0)):
    fixed=fixed or {}
    acc={}
    val=F(0)
    for i,yi in ys:
        yi=F(yi)
        if yi<0: raise AssertionError(('farkas negative',i))
        d,ub=model['rows'][i]
        r=F(ub)
        for k,a in d.items():
            if k in fixed: r-=a*F(fixed[k])
            else: acc[k]=acc.get(k,F(0))+yi*a
        val+=yi*r
    for k,v in acc.items():
        if v<0: raise AssertionError(('farkas not dual feasible',k,v))
    if val>=0: raise AssertionError(('farkas rhs not negative',val))
    return True

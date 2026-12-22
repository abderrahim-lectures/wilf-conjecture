#!/usr/bin/env python3
"""Exact branch trees proving concentrated strong bound S=W0-rho-Phi_q(n)>=0
at q=9 for n=3..8, using band/Macaulay + scaling (SC-h) + (C) with binary supports."""
import sys, json, time, numpy as np
from fractions import Fraction as F
from math import comb
from scipy.optimize import linprog
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def build_exact(q,n):
    vs=[(j,r) for r in range(2,q+1) for j in range(r,min(q,2*r-1)+1)]
    idx={v:i for i,v in enumerate(vs)}; N=len(vs); TOT=2*N
    c=[F(0)]*TOT
    for i,(j,r) in enumerate(vs): c[i]=F(n*(q-j)-q)
    rows=[]  # (dict, ub)
    def add(d,u):
        dd={k:F(v) for k,v in d.items() if v!=0}
        if dd: rows.append((dd,F(u)))
    # T_r <= B_r
    for r in range(2,q+1):
        add({idx[(j,r)]:1 for j in range(r,min(q,2*r-1)+1)}, B(n,r))
    # Macaulay condensed (concentrated h1=n-1)
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            d={}
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: d[idx[(j,r)]]=d.get(idx[(j,r)],0)+r
            if r==2:
                if d: add(d,(n-1+1)*(n-1))
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    if (j,r-1) in idx: d[idx[(j,r-1)]]=d.get(idx[(j,r-1)],0)-(n+r-2)
                if d: add(d,0)
    # scaling SC-h
    for r in range(2,q+1):
        for u in range(r,min(q,2*r-1)+1):
            if (u,r) not in idx: continue
            for k in range(1,q//r+1):
                for h in range(0,q-k*r+1):
                    if k*u+h-k+1>q:
                        s=k*r+h
                        d={idx[(u,r)]:1}
                        for j in range(s,min(q,2*s-1)+1):
                            if (j,s) in idx: d[idx[(j,s)]]=d.get(idx[(j,s)],0)+1
                        add(d,B(n,s))
    # beta <= B_r z, z<=1
    for i,(u,r) in enumerate(vs):
        add({i:1,N+i:-B(n,r)},0)
    for i in range(N):
        add({N+i:1},1)
    # (C) big-M
    b=n-1
    strata=[(1,1,None,b)] + [(u,r,(u,r),None) for (u,r) in vs]
    M=sum(B(n,r) for r in range(2,q+1))+b+10
    for ia,(u,r,keya,fixa) in enumerate(strata):
        for ib in range(ia,len(strata)):
            v,s,keyb,fixb=strata[ib]
            t=r+s
            if t>q: continue
            Kmax=min(q,u+v-2)
            d={}; nz=0
            if r>=2:
                d[idx[(u,r)]]=d.get(idx[(u,r)],0)+1
                d[N+idx[(u,r)]]=d.get(N+idx[(u,r)],0)+M; nz+=1
            if s>=2:
                d[idx[(v,s)]]=d.get(idx[(v,s)],0)+1
                d[N+idx[(v,s)]]=d.get(N+idx[(v,s)],0)+M; nz+=1
            for l in range(t,Kmax+1):
                if (l,t) in idx: d[idx[(l,t)]]=d.get(idx[(l,t)],0)+1
            cb=(fixa if r==1 else 0)+(fixb if s==1 else 0)
            add(d,B(n,t)+1-cb+nz*M)
    return dict(vs=vs,idx=idx,N=N,TOT=TOT,c=c,rows=rows,const=F(K(q,n)),q=q,n=n)

def numeric_solve(model, fixed):
    TOT=model['TOT']; N0=model['N']; rows=model['rows']
    A=np.zeros((len(rows),TOT)); b=np.zeros(len(rows))
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    c=np.array([float(x) for x in model['c']])
    bounds=[]
    for j in range(TOT):
        if j>=N0 and (j-N0) in fixed:
            v=float(fixed[j-N0]); bounds.append((v,v))
        else: bounds.append((0,None))
    return linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')

def exact_dual_lb(model, fixed, y):
    rows=model['rows']; c=model['c']; N0=model['N']; TOT=model['TOT']
    if len(y)!=len(rows): return None
    for yi in y:
        if yi>0: return None
    fixed_cols={N0+z:F(v) for z,v in fixed.items()}
    acc=[F(0)]*TOT; dualobj=F(0)
    for i,yi in enumerate(y):
        if yi==0: continue
        d,ub=rows[i]; rhs=ub
        for k,v in d.items():
            if k in fixed_cols: rhs-=v*fixed_cols[k]
            else: acc[k]+=v*yi
        dualobj+=yi*rhs
    for j in range(TOT):
        if j in fixed_cols: continue
        if acc[j]>c[j]: return None
    return model['const']+dualobj+sum(c[j]*v for j,v in fixed_cols.items())

def exact_sympy_dual(model, fixed):
    import sympy as sp
    rows=model['rows']; c=model['c']; N0=model['N']; TOT=model['TOT']
    fixed_cols={N0+z:F(v) for z,v in fixed.items()}
    m=len(rows)
    # reduced rhs
    rhs=[]; rowdicts=[]
    for d,ub in rows:
        r=ub
        for k,v in d.items():
            if k in fixed_cols: r-=v*fixed_cols[k]
        rhs.append(r); rowdicts.append(d)
    us=sp.symbols('u0:'+str(m))
    constraints=[]
    for j in range(TOT):
        if j in fixed_cols: continue
        terms=[sp.Rational(rowdicts[i][j].numerator,rowdicts[i][j].denominator)*us[i]
               for i in range(m) if j in rowdicts[i] and rowdicts[i][j]!=0]
        if terms:
            constraints.append(sp.Ge(sum(terms), -sp.Rational(c[j].numerator,c[j].denominator)))
    constraints += [sp.Ge(u,0) for u in us]
    f=sum(sp.Rational(rhs[i].numerator,rhs[i].denominator)*us[i] for i in range(m) if rhs[i]!=0)
    val,sol=sp.solvers.simplex.lpmin(f, constraints)
    y=[]
    for i in range(m):
        uval=sol.get(us[i],0)
        y.append(F(-int(uval.p),int(uval.q)) if hasattr(uval,'p') else -F(uval))
    lb=exact_dual_lb(model,fixed,y)
    if lb is None or lb<=F(-1): return None,None
    return y,lb

def rationalize(model,fixed,res):
    if not hasattr(res,'ineqlin') or res.ineqlin is None:
        y=[F(0)]*len(model['rows']); lb=exact_dual_lb(model,fixed,y)
        return (y,lb) if lb is not None and lb>F(-1) else (None,None)
    yf=[0.0 if abs(v)<1e-11 else float(v) for v in res.ineqlin.marginals]
    for D in [10**3,10**4,10**6,10**9,10**12]:
        y=[F(v).limit_denominator(D) if v!=0 else F(0) for v in yf]
        lb=exact_dual_lb(model,fixed,y)
        if lb is not None and lb>F(-1): return y,lb
    # exact fallback
    return exact_sympy_dual(model,fixed)

def build_tree(model,fixed=None,stats=None):
    if fixed is None: fixed={}
    if stats is None: stats={'nodes':0,'leaves':0}
    stats['nodes']+=1
    res=numeric_solve(model,fixed)
    if not res.success: raise RuntimeError(('LP fail',fixed,res.message))
    val=float(model['const'])+res.fun
    if val>-1.0+1e-7:
        y,lb=rationalize(model,fixed,res)
        if y is not None:
            stats['leaves']+=1
            sparse=[[i,y[i].numerator,y[i].denominator] for i in range(len(y)) if y[i]!=0]
            return {'leaf':{'fixed':{str(k):v for k,v in fixed.items()},'dual':sparse,'lb':str(lb)}},stats
    N0=model['N']; P=model['N'] # z count = N
    zvals={z:float(res.x[N0+z]) for z in range(P) if z not in fixed}
    if not zvals:
        y,lb=rationalize(model,fixed,res)
        if y is not None:
            stats['leaves']+=1
            sparse=[[i,y[i].numerator,y[i].denominator] for i in range(len(y)) if y[i]!=0]
            return {'leaf':{'fixed':{str(k):v for k,v in fixed.items()},'dual':sparse,'lb':str(lb)}},stats
        raise RuntimeError(('stuck',fixed,val))
    z=max(zvals,key=lambda z:min(abs(zvals[z]),abs(1-zvals[z])))
    t0=build_tree(model,{**fixed,z:0},stats)[0]
    t1=build_tree(model,{**fixed,z:1},stats)[0]
    return {'branch':z,'0':t0,'1':t1},stats

def verify_tree(model,tree,fixed=None):
    if fixed is None: fixed={}
    if 'leaf' in tree:
        lf=tree['leaf']; ff={int(k):int(v) for k,v in lf['fixed'].items()}
        for k,v in ff.items(): assert k not in fixed or fixed[k]==v
        y=[F(0)]*len(model['rows']); seen=set()
        for idx,num,den in lf['dual']:
            assert 0<=idx<len(y) and idx not in seen; seen.add(idx); y[idx]=F(num,den)
        lb=exact_dual_lb(model,{**fixed,**ff},y)
        assert lb is not None and lb>F(-1), (fixed,ff,lb)
        return lb
    z=tree['branch']
    return min(verify_tree(model,tree['0'],{**fixed,z:0}),verify_tree(model,tree['1'],{**fixed,z:1}))

if __name__=='__main__':
    q=9; out=[]
    for n in range(3,9):
        t0=time.time(); model=build_exact(q,n)
        tree,stats=build_tree(model)
        lb=verify_tree(model,tree)
        print(f'q={q} n={n} nodes={stats["nodes"]} leaves={stats["leaves"]} lb={lb} time={time.time()-t0:.2f}',flush=True)
        out.append({'q':q,'n':n,'tree':tree,'lb':str(lb),'nodes':stats['nodes']})
    json.dump({'trees':out},open('certs/q9_conc_trees.json','w'))
    print('wrote certs/q9_conc_trees.json')

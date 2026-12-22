#!/usr/bin/env python3
"""Exact branch trees on binary stratum supports z for the 4 exceptional q=8
profile-(n-1,1) cases, using (C) big-M rows + scaling inequalities."""
import sys, json, time, numpy as np
from fractions import Fraction as F
from math import comb
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lp_q8_general import build_model, cell_list
from scipy.optimize import linprog

Q=8

def make_model(n,p,lam,mu,op):
    return build_model(Q,n,p,lam,mu,op,use_scale=True,use_C=True)

def numeric_solve(model, fixed):
    # fixed: dict z_index (0..P-1) -> 0/1
    TOT=model['TOT']; N0=model['N']; P=len(model['pairs'])
    if TOT==0: return None
    rows=model['rows']; A=np.zeros((len(rows),TOT)); b=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=model['c']
    bounds=[]
    for j in range(TOT):
        if j>=N0 and (j-N0) in fixed:
            v=float(fixed[j-N0]); bounds.append((v,v))
        else:
            bounds.append((0,None))
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    return res

def exact_dual_lb(model, fixed, y):
    """Verify dual y (for rows, sign<=0) with z variables fixed; return lb or None."""
    rows=[({k:F(v) for k,v in d.items()},F(ub)) for d,ub in model['rows']]
    c=[F(x) for x in model['c_exact']]
    N0=model['N']; P=len(model['pairs']); TOT=model['TOT']
    if len(y)!=len(rows): return None
    for yi in y:
        if yi>0: return None
    # reduced rhs and columns
    fixed_cols={N0+z: F(v) for z,v in fixed.items()}
    acc=[F(0)]*TOT
    dualobj=F(0)
    for i,yi in enumerate(y):
        if yi==0: continue
        d,ub=rows[i]
        rhs=ub
        for k,v in d.items():
            if k in fixed_cols:
                rhs-=v*fixed_cols[k]
            else:
                acc[k]+=v*yi
        dualobj+=yi*rhs
    for j in range(TOT):
        if j in fixed_cols: continue
        if acc[j]>c[j]: return None
    lb=F(model['const_exact'])+dualobj+sum(c[j]*v for j,v in fixed_cols.items())
    return lb

def rationalize_fixed(model, fixed, res):
    if not hasattr(res,'ineqlin') or res.ineqlin is None:
        y=[F(0)]*len(model['rows'])
        lb=exact_dual_lb(model,fixed,y)
        return (y,lb) if lb is not None and lb>F(-1) else (None,None)
    yf=res.ineqlin.marginals
    yf=[0.0 if abs(v)<1e-11 else float(v) for v in yf]
    for D in [10**3,10**4,10**6,10**9,10**12]:
        y=[F(v).limit_denominator(D) if v!=0 else F(0) for v in yf]
        lb=exact_dual_lb(model,fixed,y)
        if lb is not None and lb>F(-1):
            return y,lb
    return None,None

def build_tree(model, fixed=None, stats=None):
    if fixed is None: fixed={}
    if stats is None: stats={'nodes':0,'leaves':0}
    stats['nodes']+=1
    res=numeric_solve(model,fixed)
    if res is None:
        return {'leaf':{'fixed':{str(k):v for k,v in fixed.items()},'dual':[]}}, stats
    if not res.success:
        raise RuntimeError(('LP fail',fixed,res.message))
    val=model['const']+res.fun
    # try leaf if numerically promising
    if val > -1.0 + 1e-7:
        y,lb=rationalize_fixed(model,fixed,res)
        if y is not None:
            stats['leaves']+=1
            sparse=[[i,y[i].numerator,y[i].denominator] for i in range(len(y)) if y[i]!=0]
            return {'leaf':{'fixed':{str(k):v for k,v in fixed.items()},'dual':sparse,'lb':str(lb)}}, stats
    # choose branch variable: fractional z among unfixed
    N0=model['N']; P=len(model['pairs'])
    zvals={}
    for z in range(P):
        if z in fixed: continue
        zvals[z]=float(res.x[N0+z]) if N0+z < len(res.x) else 0.0
    if not zvals:
        # all fixed but not certified: try exact rationalize anyway / fail
        y,lb=rationalize_fixed(model,fixed,res)
        if y is not None:
            sparse=[[i,y[i].numerator,y[i].denominator] for i in range(len(y)) if y[i]!=0]
            return {'leaf':{'fixed':{str(k):v for k,v in fixed.items()},'dual':sparse,'lb':str(lb)}}, stats
        raise RuntimeError(('no branch var and no dual',fixed,val))
    # pick most fractional
    z=max(zvals, key=lambda z: min(abs(zvals[z]),abs(1-zvals[z])))
    t0=build_tree(model,{**fixed,z:0},stats)[0]
    t1=build_tree(model,{**fixed,z:1},stats)[0]
    return {'branch':z,'0':t0,'1':t1}, stats

def verify_tree(model, tree, fixed=None):
    if fixed is None: fixed={}
    if 'leaf' in tree:
        lf=tree['leaf']
        ff={int(k):int(v) for k,v in lf['fixed'].items()}
        # check fixed compatibility
        for k,v in ff.items():
            if k in fixed and fixed[k]!=v: raise AssertionError(('fixed mismatch',k))
        yl=[F(num,den) for _,num,den in lf['dual']]
        # build full y vector by row indices; compact format currently only values? We stored index,num,den
        y=[F(0)]*len(model['rows'])
        seen=set()
        for idx,num,den in lf['dual']:
            assert 0<=idx<len(y) and idx not in seen; seen.add(idx); y[idx]=F(num,den)
        lb=exact_dual_lb(model,{**fixed,**ff},y)
        if lb is None or lb<=F(-1): raise AssertionError(('bad leaf',fixed,ff,lb))
        return lb
    z=tree['branch']
    lb0=verify_tree(model,tree['0'],{**fixed,z:0})
    lb1=verify_tree(model,tree['1'],{**fixed,z:1})
    return min(lb0,lb1)

def main():
    # bad cases
    cases=[]
    for n in [3,4,5,6]:
        cases.append((n,(n-1,1,0,0,0,0,0),F(0),F(1,7),True))
    trees=[]
    for n,p,lam,mu,op in cases:
        t0=time.time()
        model=make_model(n,p,lam,mu,op)
        tree,stats=build_tree(model)
        lb=verify_tree(model,tree)
        print(f'n={n} p={p} nodes={stats["nodes"]} leaves={stats["leaves"]} lb={lb} time={time.time()-t0:.2f}')
        trees.append({'n':n,'p':list(p),'lam':str(lam),'mu':str(mu),'op':int(op),
                      'tree':tree,'lb':str(lb),'nodes':stats['nodes']})
    json.dump({'q':Q,'trees':trees},open('certs/q8_scaled_trees.json','w'))
    print('wrote certs/q8_scaled_trees.json')

if __name__=='__main__':
    main()

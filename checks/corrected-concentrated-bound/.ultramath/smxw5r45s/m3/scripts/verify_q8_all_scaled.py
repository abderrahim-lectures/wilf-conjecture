#!/usr/bin/env python3
"""Standalone exact verification of the q=8 all-profile certificate set.

Checks:
  * coverage of every (n,p,alpha-cell) for n=3..8, p1+...+p6=n, p1>=1, p7=0;
  * for every JSONL record, exact weak duality with Fractions and lb > -1;
  * for the 4 missing family cases, every leaf of the binary-support branch tree
    is exact-feasible and has lb > -1.
Exact integer G_8 then gives G_8 >= 0. No floating point in verification.
"""
import json, glob, sys, time, os
from fractions import Fraction as F
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lp_q8_general import build_model, profiles, cell_list

Q=8

def exact_rows(model):
    return [({k:F(v) for k,v in d.items()},F(ub)) for d,ub in model['rows']]

def verify_dual(model, y_sparse, fixed=None):
    fixed = fixed or {}
    rows=exact_rows(model)
    c=[F(x) for x in model['c_exact']]
    TOT=model['TOT']; N0=model['N']
    y=[F(0)]*len(rows)
    for item in y_sparse:
        idx,num,den=item
        assert 0<=idx<len(rows) and y[idx]==0
        y[idx]=F(num,den)
        assert y[idx]<=0, ('dual sign',idx,y[idx])
    fixed_cols={N0+z:F(v) for z,v in fixed.items()}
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
        assert acc[j]<=c[j], ('dual infeasible',j,acc[j],c[j])
    return F(model['const_exact'])+dualobj+sum(c[j]*v for j,v in fixed_cols.items())

def verify_tree(model, tree, fixed=None):
    if fixed is None: fixed={}
    if 'leaf' in tree:
        lf=tree['leaf']
        ff={int(k):int(v) for k,v in lf['fixed'].items()}
        for k,v in ff.items():
            assert k not in fixed or fixed[k]==v
        lb=verify_dual(model, lf['dual'], {**fixed,**ff})
        assert lb>F(-1), ('leaf bound',lb)
        return lb
    z=tree['branch']
    return min(verify_tree(model,tree['0'],{**fixed,z:0}),
               verify_tree(model,tree['1'],{**fixed,z:1}))

def main(base=None):
    if base is None: base=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    t0=time.time()
    # expected keys
    expected=set()
    for n in range(3,9):
        for p in profiles(n,Q,pq_zero=True):
            for lam,mu,op in cell_list(Q):
                expected.add((n,tuple(p),str(lam),str(mu),int(op)))
    seen=set()
    minlb=None; ncert=0
    files=sorted(glob.glob(os.path.join(base,'certs','q8_scaled_n*.jsonl')))
    assert len(files)==6, files
    for fn in files:
        for line in open(fn):
            row=json.loads(line)
            n=row['n']; p=tuple(row['p']); lam=F(row['lam']); mu=F(row['mu']); op=bool(row['op'])
            key=(n,p,str(lam),str(mu),int(op))
            assert key not in seen, ('duplicate',key)
            seen.add(key)
            model=build_model(Q,n,p,lam,mu,op,use_scale=True)
            lb=verify_dual(model,row['dual'])
            assert lb>F(-1), ('bad lb',key,lb)
            stored=F(row['lb'])
            assert lb==stored, ('stored lb mismatch',key,lb,stored)
            ncert+=1
            if minlb is None or lb<minlb: minlb=lb
        print('verified',fn,'certs',ncert,'elapsed',round(time.time()-t0,1),flush=True)
    trees=json.load(open(os.path.join(base,'certs','q8_scaled_trees.json')))['trees']
    tree_keys=set(); min_tree=None
    for tr in trees:
        n=tr['n']; p=tuple(tr['p']); lam=F(tr['lam']); mu=F(tr['mu']); op=bool(tr['op'])
        key=(n,p,str(lam),str(mu),int(op))
        tree_keys.add(key)
        model=build_model(Q,n,p,lam,mu,op,use_scale=True,use_C=True)
        lb=verify_tree(model,tr['tree'])
        assert lb==F(tr['lb'])
        if min_tree is None or lb<min_tree: min_tree=lb
    missing=expected-seen
    assert missing==tree_keys, ('tree coverage mismatch',len(missing),len(tree_keys), list(missing-tree_keys)[:3], list(tree_keys-missing)[:3])
    assert seen|tree_keys==expected
    print('EXACT VERIFICATION PASSED: cases',len(expected),'dual certs',ncert,'trees',len(trees),
          'min dual lb',minlb,'min tree lb',min_tree,'time',round(time.time()-t0,1))
    print('  all lower bounds > -1; G_8 integer -> G_8 >= 0 for every q=8 profile with p7=0, n=3..8')

if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else None)

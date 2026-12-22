#!/usr/bin/env python3
"""Standalone exact verifier for q=9 concentrated profiles (n=3..9, p8=0)."""
import sys, json, gzip
from fractions import Fraction as F
from q9model import build_model, cell_list
import add_ineq9 as AI
import q9_conc_gen as G9

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def verify_leaf(m,rows,fixed,yp):
    N=m['N']; TOT=m['TOT']; fixed_vars={N+z for z in fixed}
    acc=[F(0)]*TOT; dualobj=F(0)
    for ri,ys in yp:
        y=F(ys); ri=int(ri)
        if y>0: return None
        d,ub=rows[ri]; rhs=F(ub)
        for old,v in d.items():
            if old in fixed_vars: rhs-=F(v)*F(fixed[old-N])
        dualobj+=y*rhs
        for old,v in d.items():
            if old not in fixed_vars: acc[old]+=F(v)*y
    for old in range(TOT):
        if old in fixed_vars: continue
        if acc[old]>F(m['c'][old]): return None
    return F(m['const'])+dualobj

def verify_tree(m,tree,fixed=None):
    fixed=fixed or {}
    if tree[0]=='LEAF':
        return verify_leaf(m,ext_rows(m),fixed,tree[1])
    z=tree[1]; ch=tree[2]
    l0=verify_tree(m,ch[0],{**fixed,z:0}); l1=verify_tree(m,ch[1],{**fixed,z:1})
    if l0 is None or l1 is None: return None
    return min(l0,l1)

def main():
    data=json.load(gzip.open('q9_conc_G_certs.json.gz','rt'))
    branches=json.load(open('q9_conc_G_branches.json'))['branches']
    cases=data['cases']; cells=cell_list()
    expected=set()
    for n in range(3,10):
        p=(n,0,0,0,0,0,0)
        for lam,mu,op in cells:
            expected.add((n,p,f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",bool(op)))
    seen=set(); minlb=None; ntree=0
    for c in cases:
        n,p,ls,ms,op,kind,cert,lb_s=c
        p=tuple(p); lam=F(ls); mu=F(ms); op=bool(op)
        seen.add((n,p,ls,ms,op))
        if kind=='lp':
            m=build_model(p,lam,mu,op,with_C=False)
            rows=ext_rows(m)
            lb=verify_leaf(m,rows,{},cert)
            if lb is None or lb<=F(-1): raise AssertionError(('weak lp',c[:6],lb))
        else:
            assert kind=='tree'
            m=build_model(p,lam,mu,op,with_C=True)
            lb=verify_tree(m,branches[cert]['tree'])
            assert lb is not None and lb>F(-1), ('tree weak',c,lb)
            ntree+=1
        if str(lb)!=lb_s: raise AssertionError(('lb mismatch',c[:6],lb,lb_s))
        if minlb is None or lb<minlb[0]: minlb=(lb,(n,p,ls,ms,op,kind))
    assert seen==expected, ('coverage',len(seen),len(expected))
    print('Q9 CONCENTRATED EXACT VERIFICATION PASSED:',len(cases),'cases; trees',ntree)
    print('MIN EXACT LOWER =',minlb[0],'=',float(minlb[0]),'at',minlb[1])

if __name__=='__main__': main()

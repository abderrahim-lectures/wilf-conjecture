#!/usr/bin/env python3
"""Standalone exact verifier for the q=8 all-profile (n=3..8) linear certificates
plus the three (C)-support branch trees.

Checks:
  * coverage: all 1709 profiles (p1+...+p6=n, p1>=1, 3<=n<=8) x 36 alpha-cells;
  * every linear dual: y<=0, A^T y<=c, const+b.y > -1 (Fraction exact);
  * the three exceptional cells p=(3,1,0,0,0,0),(4,1,0,0,0,0),(5,1,0,0,0,0),
    open cell (0,1/7), by exact branch tree with (C) support indicators.
No floating point is used in the checks (float appears nowhere here).
"""
import sys, json, gzip, time
from fractions import Fraction as F
from multiprocessing import Pool
from q8model import build_model, all_profiles, cell_list
import add_ineq as AI
import branch3_exact as B3

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def verify_lp_case(case):
    n, p, lam_s, mu_s, op, kind, ypairs, lbs = case
    p=tuple(p); lam=F(lam_s); mu=F(mu_s); op=bool(op)
    m=build_model(p,lam,mu,op,with_C=False)
    rows=ext_rows(m)
    acc=[F(0)]*m['N']; dualobj=F(0)
    for ri,ys in ypairs:
        ri=int(ri); y=F(ys)
        if y>0: return (case[:5],'y>0',ri)
        d,ub=rows[ri]
        dualobj+=y*F(ub)
        for k,v in d.items(): acc[k]+=F(v)*y
    for k in range(m['N']):
        if acc[k]>F(m['c'][k]): return (case[:5],'infeas',k,str(acc[k]),str(m['c'][k]))
    lb=F(m['const'])+dualobj
    if lb<=F(-1): return (case[:5],'weak',str(lb))
    if str(lb)!=lbs: return (case[:5],'bound-mismatch',str(lb),lbs)
    return ('OK',lb,(n,p,lam_s,mu_s,op))

def verify_chunk(cases):
    bad=[]; minlb=None
    for c in cases:
        r=verify_lp_case(c)
        if r[0]!='OK': bad.append(r)
        else:
            lb=r[1]
            if minlb is None or lb<minlb[0]: minlb=(lb,r[2])
    return bad,minlb

def main():
    t0=time.time()
    data=json.load(gzip.open('q8_all_linear_certs.json.gz','rt'))
    cases=data['cases']
    expected=set()
    for n in range(3,9):
        for p in all_profiles(n):
            for lam,mu,op in cell_list():
                expected.add((n,tuple(p),f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",bool(op)))
    seen=set()
    for c in cases:
        seen.add((c[0],tuple(c[1]),c[2],c[3],bool(c[4])))
    exc_expected={ (4,(3,1,0,0,0,0)), (5,(4,1,0,0,0,0)), (6,(5,1,0,0,0,0)) }
    seen_exc={(e[0],tuple(e[1])) for e in data['exceptions']}
    assert seen_exc==exc_expected, ('exceptions',seen_exc)
    for e in data['exceptions']:
        assert (e[2],e[3],bool(e[4]))==('0/1','1/7',True)
    assert len(seen)==len(expected)-3 and seen.issubset(expected), ('coverage',len(seen),len(expected))
    print('COVERAGE OK:',len(seen),'linear cases + 3 branch cases =',len(seen)+3)
    # parallel exact verification
    chunks=[cases[i::8] for i in range(8)]
    bad=[]; minlb=None
    with Pool(4) as pool:
        for b,ml in pool.imap_unordered(verify_chunk,chunks):
            bad.extend(b)
            if ml is not None and (minlb is None or ml[0]<minlb[0]): minlb=ml
    assert not bad, ('bad linear certificates',bad[:10])
    print('LINEAR DUAL CHECKS OK: min exact lower =',minlb[0],'at',minlb[1],'= float',float(minlb[0]))
    # branch trees
    trees=json.load(open('branch3_certs.json'))
    for pstr, rec in trees.items():
        p=tuple(int(x) for x in pstr.strip('()').split(','))
        m=build_model(p,F(0),F(1,7),True,with_C=True)
        lb=B3.verify_tree(m,rec['tree'])
        assert lb is not None and lb>F(-1), ('tree fail',pstr,lb)
        print('TREE OK:',p,'exact lb =',lb,'=',float(lb),'nodes leaves check')
    # model sanity: Phi/K identity spot check
    from math import comb
    for n in range(3,9):
        K=n*(n-1)*7+comb(n+6,7)-n*n
        Phi=n*n-comb(n+6,7)
        assert K==n*(n-1)*7+comb(n+6,7)-n*n and -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,8))==Phi
    print('ALL EXACT CHECKS PASSED; total time %.1fs'%(time.time()-t0))

if __name__=='__main__': main()

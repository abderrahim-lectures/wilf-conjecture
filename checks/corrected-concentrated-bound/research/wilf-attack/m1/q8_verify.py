#!/usr/bin/env python3
"""Exact rational verification of the q=8 all-profile LP/carry certificates.

Reconstructs every LP in exact integer/Fraction arithmetic (no floating point,
no LP solver) from q8_model.build_exact and verifies:
  * coverage of all profiles n=3..8 and all 36 rho/m cells,
  * every dual vector is feasible (y<=0, A^T y <= c) and yields lower bound > -1,
  * every branch-tree leaf is either a dual leaf with bound > -1 or an exact
    Farkas infeasibility certificate,
  * every infeasible Farkas certificate satisfies y>=0, A_unfixed^T y >=0, rhs.y < 0.
"""
import gzip, json, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
from q8_model import build_exact, verify_dual, verify_farkas, cell_list, Q

def profiles(n):
    def rec(pos,rem,cur):
        if pos==Q-1:
            if rem==0: yield tuple(cur)
            return
        lo=1 if pos==0 else 0
        for v in range(lo,rem+1):
            yield from rec(pos+1,rem-v,cur+[v])
    yield from rec(0,n,[])

def to_fracs(ys):
    return [(i,F(num,den)) for i,num,den in ys]

def verify_tree(model, tree, fixed, stats, target=F(-1)):
    kind=tree[0]
    if kind=='L':
        y=to_fracs(tree[1])
        lb=verify_dual(model,fixed,y,target)
        stats['leaves']+=1
        return lb
    if kind=='I':
        y=to_fracs(tree[1])
        verify_farkas(model,fixed,y)
        stats['infeas_leaves']+=1
        stats['leaves']+=1
        return None
    if kind=='B':
        vi=tree[1]
        if vi in fixed: raise AssertionError(('repeated branch var',vi))
        l0=verify_tree(model,tree[2],{**fixed,vi:0},stats,target)
        l1=verify_tree(model,tree[3],{**fixed,vi:1},stats,target)
        if l0 is None: return l1
        if l1 is None: return l0
        return min(l0,l1)
    raise AssertionError(('bad tree kind',kind))

def verify_chunk(cases):
    stats={'cases':0,'lp0':0,'lpC':0,'treez':0,'treex':0,'leaves':0,'infeas_leaves':0,'trees':0}
    minlb=None; mininfo=None
    for case in cases:
        n,p,lam_s,mu_s,op_i,kind,cert,exlb_s=case
        p=tuple(p); lam=F(lam_s); mu=F(mu_s); op=bool(op_i)
        stats['cases']+=1
        if kind=='lp0':
            model=build_exact(p,lam,mu,op,False)
            y=to_fracs(cert)
            lb=verify_dual(model,{},y,F(-1))
            stats['lp0']+=1
        elif kind=='lpC':
            model=build_exact(p,lam,mu,op,True)
            y=to_fracs(cert)
            lb=verify_dual(model,{},y,F(-1))
            stats['lpC']+=1
        elif kind in ('treez','treex'):
            model=build_exact(p,lam,mu,op,True)
            lb=verify_tree(model,cert,{},stats,F(-1))
            if lb is None: raise AssertionError(('tree root infeasible?',case[:5]))
            stats[kind]+=1; stats['trees']+=1
        else:
            raise AssertionError(('bad kind',kind))
        if lb<=F(-1): raise AssertionError(('bound not > -1',case[:5],lb))
        if minlb is None or lb<minlb:
            minlb=lb; mininfo=(n,p,lam_s,mu_s,op_i,kind)
    return stats,minlb,mininfo

def verify_file(path):
    with gzip.open(path,'rt') as f: data=json.load(f)
    cases=data['cases']
    # coverage
    seen=set()
    for case in cases:
        n,p,lam_s,mu_s,op_i=case[:5]
        seen.add((n,tuple(p),lam_s,mu_s,bool(op_i)))
    expected=set()
    for n in data['ns']:
        for p in profiles(n):
            for lam,mu,op in cell_list():
                expected.add((n,tuple(p),str(lam),str(mu),bool(op)))
    if seen!=expected:
        raise AssertionError(('coverage mismatch',path,len(seen),len(expected),list(expected-seen)[:3],list(seen-expected)[:3]))
    # split chunks
    nc=4
    chunks=[cases[i::nc] for i in range(nc)]
    tot={}; minlb=None; mininfo=None; t0=time.time()
    with Pool(nc) as pool:
        for st,ml,mi in pool.map(verify_chunk,chunks):
            for k,v in st.items(): tot[k]=tot.get(k,0)+v
            if ml is not None and (minlb is None or ml<minlb): minlb=ml; mininfo=mi
    print(path,"cases",tot['cases'],"lp0",tot['lp0'],"lpC",tot['lpC'],"treez",tot['treez'],"treex",tot['treex'],
          "tree_leaves",tot['leaves'],"infeas_leaves",tot['infeas_leaves'],
          "min_lower",minlb,float(minlb),"at",mininfo,"time %.1fs"%(time.time()-t0),flush=True)
    return tot,minlb

if __name__=='__main__':
    files=sys.argv[1:] or ['q8_certs_3_4_5.json.gz','q8_certs_6_7.json.gz','q8_certs_8.json.gz']
    for fn in files: verify_file(fn)
    print("ALL EXACT CERTIFICATES VERIFIED")

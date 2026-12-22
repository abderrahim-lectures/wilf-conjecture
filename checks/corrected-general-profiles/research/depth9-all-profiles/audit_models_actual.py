#!/usr/bin/env python3
"""Exact audit: every row and objective bound of models.build_linear_model is
satisfied by actual depth-9 numerical semigroups (random generator search)."""
import sys, random, os
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE); sys.path.insert(0,HERE)
from check_valid_rows import invariants_from_gens
import models
from fast_search import apery_gens, inv_from_gens

def actual_vectors(inv, gens):
    q=9; m=inv['m']; rho=inv['rho']; C=9*m-rho; p=inv['p']; P=inv['P']; B=inv['B']
    ap=apery_gens(m,gens); apS=[min(ap[r], C+((r-C)%m)) for r in range(m)]
    Pset=set(P)
    # build representations for Ap nonprimitive elements
    all_sums={}
    for r in range(1,10):
        for cu in combinations_with_replacement(B,r):
            s=sum(cu)
            if s not in all_sums: all_sums[s]=cu
    xdict={}
    for z in apS:
        if z==0 or z in Pset: continue
        cu=all_sums.get(z)
        if cu is None: continue
        r=len(cu)
        if r<2 or r>q: continue
        j=(z+rho)//m
        if not (2<=j<=q): continue
        cnt={}
        for b in cu:
            lv=(b+rho)//m; cnt[lv]=cnt.get(lv,0)+1
        key=(r,tuple(sorted(cnt.items())),j)
        xdict[key]=xdict.get(key,0)+1
    return xdict,rho

def check(inv,gens):
    pp=tuple(inv['p'])
    if len(pp)>=8 and pp[7]!=0: return None
    p=pp[:7]; n=inv['n']; m=inv['m']; rho=inv['rho']
    alpha=F(rho,m); cell=None
    for lam,mu,op in models.cell_list():
        if (not op and alpha==lam) or (op and lam<alpha<mu): cell=(lam,mu,op); break
    if cell is None: return None
    lam,mu,op=cell
    try: model=models.build_linear_model(p,lam,mu,op)
    except Exception as e: return ('buildfail',p,e)
    xdict,_=actual_vectors(inv,gens)
    xv=[0]*model['N']
    seen=set()
    for vi,(ti,j) in enumerate(model['vars']):
        T=model['types'][ti]; key=(T[0],T[1],j)
        xv[vi]=xdict.get(key,0)
        seen.add(key)
    # any xdict key outside model vars? would indicate window bug
    extra=[k for k,v in xdict.items() if v and k not in seen]
    if extra: return ('extra_x',p,lam,mu,op,extra[:3])
    for ri,(d,ub) in enumerate(model['rows']):
        val=sum(F(v)*xv[k] for k,v in d.items())
        if val>F(ub):
            return ('rowviol',p,str(lam),str(mu),op,ri,val,F(ub),d)
    lin=model['const']+sum(model['c'][k]*xv[k] for k in range(model['N']))
    inv2=inv_from_gens(m,sorted(gens),9*m-rho)
    if inv2 is None or inv2['p']!=p: return None
    G=inv2['G']
    if lin>G:
        return ('objviol',p,str(lam),str(mu),op,lin,G)
    return None

if __name__=='__main__':
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
    trials=int(sys.argv[2]) if len(sys.argv)>2 else 500
    random.seed(seed); checked=0
    for _ in range(trials*30):
        m=random.randint(5,25); rho=random.randrange(m); C=9*m-rho
        gens={m}
        for _ in range(random.randint(1,10)): gens.add(random.randrange(m+1,C))
        inv=invariants_from_gens(m,sorted(gens),C)
        if inv is None: continue
        # compute W0? check keys
        if 'W0' not in inv:
            # recompute via formula W0=n|L|-9d9+rho; invariants lacks L/d9; use G identity check impossible; skip obj?
            pass
        res=check(inv,sorted(gens))
        if res:
            print('FAIL',res[:8]); sys.exit(1)
        checked+=1
        if checked>=40: break
    print('AUDIT MODELS ACTUAL PASSED',checked)

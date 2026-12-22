#!/usr/bin/env python3
"""Exact validation of SCh/selfCk rows against actual q=9 semigroup beta tables."""
import sys, random
from fractions import Fraction as F
from math import comb
sys.path.insert(0,'.')
from check_valid_rows import invariants_from_gens
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model, all_profiles, cell_list
sys.path.insert(0,'.scratch')
from add_SCh import add_SCh_rows
from add_selfCk import add_selfCk_rows

def check_rows(inv):
    q=9; n=inv['n']; beta=inv['beta']; p=inv['p']
    # need a model shape for profile p and some cell to generate rows; coefficients depend on profile b and n, not cell? windows affect which vars exist, but rows on existing vars; actual beta at levels where no var exists? Should be zero by windows. We'll test using cell containing alpha.
    m_inv=inv['m']; rho=inv['rho']; alpha=F(rho,m_inv)
    cell=None
    for lam,mu,op in cell_list():
        if (not op and alpha==lam) or (op and lam<alpha<mu): cell=(lam,mu,op); break
    if cell is None: return ['nocell']
    lam,mu,op=cell
    model=build_model(tuple(p),lam,mu,op,with_C=False)
    rows=add_SCh_rows(model)+add_selfCk_rows(model)
    # map var index -> (r,j)
    rj=[(model['types'][ti][0],j) for (ti,j) in model['vars']]
    # beta table keys (j,r)
    for ri,(d,ub) in enumerate(rows):
        # sum coeff * beta[j,r]; check coefficients equal per (r,j)
        coeff={}
        for k,v in d.items():
            r,j=rj[k]; key=(r,j)
            if key in coeff and coeff[key]!=v:
                return [('INCONSISTENT',ri,key,coeff[key],v)]
            coeff[key]=v
        val=sum(F(v)*F(beta.get((j,r),0)) for (r,j),v in coeff.items())
        if val>F(ub):
            return [('VIOL',ri,val,F(ub),tuple(p),rho)]
    return []

if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 3)
    trials=int(sys.argv[2]) if len(sys.argv)>2 else 2000
    good=0
    for _ in range(trials*30):
        m=random.randint(5,28); rho=random.randrange(m); C=9*m-rho
        gens={m}
        for _ in range(random.randint(1,12)): gens.add(random.randrange(m+1,C))
        inv=invariants_from_gens(m,sorted(gens),C)
        if inv is None: continue
        # require q=9 (C=9m-rho ensures conductor C if inv not None, q=9 yes)
        errs=check_rows(inv)
        if errs:
            print('FAIL',m,C,inv['n'],inv['p'],errs[:5]); sys.exit(1)
        good+=1
        if good>=100: break
    print('EXACT VALIDATION PASSED',good,'semigroups')

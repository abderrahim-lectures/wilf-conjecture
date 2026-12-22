#!/usr/bin/env python3
"""Verify exact dual certificates for the concentrated strong form at q=8:
W_0(S)-rho-Phi_8(n) >= 0 for n=2..8, all cells (252 cases)."""
import json
from fractions import Fraction as F
from q8model import build_model, cell_list, Kfun
import add_ineq as AI

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def main():
    data=json.load(open('q8_conc_strong_certs.json'))
    cases=data['cases']; cells=cell_list()
    seen=set(); minlb=None
    for n,p,ls,ms,op,yp,lb_s in cases:
        p=tuple(p); lam=F(ls); mu=F(ms); op=bool(op)
        seen.add((n,p,ls,ms,op))
        m=build_model(p,lam,mu,op,with_C=False)
        rows=ext_rows(m)
        acc=[F(0)]*m['N']; dualobj=F(0)
        for ri,ys in yp:
            y=F(ys); ri=int(ri)
            assert y<=0
            d,ub=rows[ri]; dualobj+=y*F(ub)
            for k,v in d.items(): acc[k]+=F(v)*y
        for k in range(m['N']):
            if acc[k] > F(m['c'][k])-F(lam): raise AssertionError(('infeas',n,lam,mu,op,k))
        lb=F(Kfun(n))+dualobj
        assert lb==F(lb_s) and lb>=0, (n,lam,mu,op,lb,lb_s)
        if minlb is None or lb<minlb[0]: minlb=(lb,n,ls,ms,op)
    expected=set()
    for n in range(2,9):
        p=(n,0,0,0,0,0)
        for lam,mu,op in cells:
            expected.add((n,p,f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",bool(op)))
    assert seen==expected
    print('Q8 CONCENTRATED STRONG FORM EXACT VERIFICATION PASSED:',len(cases),'cases; min lower =',minlb)

if __name__=='__main__': main()

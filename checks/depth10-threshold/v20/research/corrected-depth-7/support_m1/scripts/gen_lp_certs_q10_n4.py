#!/usr/bin/env python3
"""Exact rational type-window LP dual certificates for q=10, n=4,
all four support-{1,2} profiles (p1,p2)=(4,0),(3,1),(2,2),(1,3).
Float LP is oracle only; saved duals exact rational and rechecked by verifier."""
import os, sys, json
from fractions import Fraction as F
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0,os.path.join(HERE,'scripts'))
from typewindow import model, profile_cache, cells, solve_float
from exact_dual_helper import try_dual
def main():
    out=[]
    for pid,(a,b) in enumerate([(4,0),(3,1),(2,2),(1,3)]):
        p=tuple([a,b]+[0]*8)
        cache=profile_cache(p,10)
        m=model(p,10,cellfree=True,cache=cache)
        val,marg=solve_float(m); y,lb=try_dual(m,marg)
        assert y is not None
        out.append(dict(kind='cellfree',q=10,n=4,pid=pid,p=list(p),
                        N=m['N'],nrows=len(m['rows']),y=y,
                        lb=[lb.numerator,lb.denominator],float_oracle=val))
        for lam,mu,op in cells(10):
            m=model(p,10,lam,mu,op,cache=cache)
            val,marg=solve_float(m); y,lb=try_dual(m,marg)
            assert y is not None,(pid,lam,mu,op,val)
            out.append(dict(kind='cell',q=10,n=4,pid=pid,p=list(p),
                            lam=[lam.numerator,lam.denominator],
                            mu=[mu.numerator,mu.denominator],open=op,
                            N=m['N'],nrows=len(m['rows']),y=y,
                            lb=[lb.numerator,lb.denominator],float_oracle=val))
        print('done q10 n4 pid',pid,'records',len(out),flush=True)
    path=os.path.join(HERE,'certs','lp_typewindow_q10_n4.json')
    json.dump(out,open(path,'w'),separators=(',',':'))
    print('wrote',path,len(out))
if __name__=='__main__': main()

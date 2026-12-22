import sys, time
from fractions import Fraction as F
from math import comb
from ct_table import gen_profiles
from lp_exact import verify_profile
from sym_min import min_sym
from table_sym import Bq,Rq,Phi

if __name__=='__main__':
    for q in [10,11,12]:
        for n in [3,4]:
            profs=gen_profiles(n,q-1)
            best=None; bp=None; nver=0; nfail=0
            t=time.time()
            for p in profs:
                Lp=sum((j-1)*p[j-1] for j in range(1,q))
                if Lp==0: continue
                v,info=verify_profile(q,p)
                if v is None:
                    nfail+=1; print('FAIL',q,n,p,info); continue
                nver+=1
                if best is None or v<best:
                    best=v; bp=p
            g,s=min_sym(q,n)
            print(f"q={q} n={n} verified={nver} failed={nfail} min_CT={best} at {bp} G_sym={g} formula={n-comb(n+q-2,q-1)} time={time.time()-t:.2f}s")

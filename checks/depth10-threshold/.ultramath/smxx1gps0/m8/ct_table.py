import sys
from ct_lp import solve_ct
from math import comb
from table_sym import Bq,Rq,Phi
from sym_min import min_sym

def gen_profiles(n, L):
    # p_1>=1, sum n over L positions (levels 1..q-1), L=q-1
    res=[]
    def rec(rem, length, cur):
        if length==1:
            res.append(cur+[rem]); return
        start=1 if not cur else 0
        for x in range(start, rem+1):
            rec(rem-x, length-1, cur+[x])
    rec(n, L, [])
    return res

if __name__=='__main__':
    q=int(sys.argv[1]); n=int(sys.argv[2])
    profs=gen_profiles(n,q-1)
    best=1e18; bp=None
    cnt=0
    for p in profs:
        Lp=sum((j-1)*p[j-1] for j in range(1,q))
        if Lp==0: continue
        v,res=solve_ct(q,p)
        v=float(v)
        if v<best:
            best=v; bp=p
        cnt+=1
    g,s=min_sym(q,n)
    print(f"q={q} n={n} profiles={cnt} min_C_T={best:.10f} at {bp} G_sym={g} formula={n-comb(n+q-2,q-1)} B={Bq(q,n)} R={Rq(q,n)} Phi={Phi(q,n)}")

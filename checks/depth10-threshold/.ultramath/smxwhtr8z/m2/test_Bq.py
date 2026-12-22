import sys,itertools
from math import comb
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/graph-combinatorics')
import explore

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def test_m(m):
    xs=explore.gen_depth(m,m)  # all Kunz vectors with entries <=m (all)
    # Actually gen_depth(m,q) returns max entry==q; need union
    # do union
    xs=[]
    for q in range(1,m+1):
        xs += explore.gen_depth(m,q)
    bad=[]; cnt=0; mindiff=None
    for x in xs:
        inv=explore.invariants_from_kunz(x,m)
        q=inv['q']; n=inv['n']; W0=inv['W0']
        if q>=9 and n>=1:
            cnt+=1
            b=Bq(q,n)
            d=W0-b
            if mindiff is None or d<mindiff[0]: mindiff=(d,m,q,n,W0,b,inv['c'],inv['rho'],inv['p'][1:q])
            if d<0: bad.append((m,q,n,W0,b,inv['c'],inv['rho'],inv['p'][1:q],x))
    return cnt,bad,mindiff

for m in range(3,11):
    cnt,bad,md=test_m(m)
    print('m',m,'q>=9 cnt',cnt,'viol',len(bad),'min',md[:8] if md else None, flush=True)
    for b in bad[:3]: print('  BAD',b[:8])

import random
from math import comb
from explore import analyze_c
from sample_q7 import random_semigroup_q

def slack(r):
    return r['F']

def deletions(r):
    P=r['P_L']; m=r['m']; c=r['c']
    out=[]
    for x in P:
        if x==m: continue
        Pp=[p for p in P if p!=x]
        try:
            u=analyze_c(Pp,c)
        except Exception as e:
            continue
        # check same m,c,q,rho, n-1
        out.append((x,u))
    return out

def test(qtarget,N=3000,seed=0,mmax=60):
    rng=random.Random(seed)
    bad=[]; cnt=0; nonmono=0
    for it in range(N):
        r=random_semigroup_q(mmax,qtarget,rng)
        if r is None or r['n']<3: continue
        cnt+=1
        s=slack(r)
        best=None
        for x,u in deletions(r):
            if u['m']!=r['m'] or u['c']!=r['c'] or u['q']!=r['q'] or u['rho']!=r['rho'] or u['n']!=r['n']-1:
                # could happen conductor changes? skip flag
                continue
            sv=slack(u)
            if best is None or sv>best[0]: best=(sv,x,u)
            if sv<s: nonmono+=1
        if best is None:
            bad.append(('nodelete',r)); continue
        if best[0]<s:
            bad.append((s,best[0],r['n'],r['prof'] if 'prof' in r else r['pvec'],r['m'],r['c'],r['rho'],r['b'][2:r['q']+1],best[1],best[2]['pvec']))
            if len(bad)<=10: print('FAIL',bad[-1])
    print('q',qtarget,'tested',cnt,'semigroups; failures',len(bad),'nonmono deletions',nonmono)
    return bad

if __name__=='__main__':
    for q in [6,7]:
        test(q,2000,seed=q)

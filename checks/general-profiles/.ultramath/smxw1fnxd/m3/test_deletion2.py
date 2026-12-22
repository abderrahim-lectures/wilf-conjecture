import random
from explore import analyze_c
from sample_q7 import random_semigroup_q

def deletions(r):
    P=r['P_L']; m=r['m']; c=r['c']; out=[]
    for x in P:
        if x==m: continue
        Pp=[p for p in P if p!=x]
        try: u=analyze_c(Pp,c)
        except Exception: continue
        if u['m']==r['m'] and u['c']==r['c'] and u['q']==r['q'] and u['rho']==r['rho'] and u['n']==r['n']-1:
            out.append((x,u))
    return out

def test(qtarget,N=3000,seed=0,mmax=60):
    rng=random.Random(seed)
    allbad=0; cnt=0; bestbad=0
    for it in range(N):
        r=random_semigroup_q(mmax,qtarget,rng)
        if r is None or r['n']<2: continue
        cnt+=1
        s=r['F']
        ds=deletions(r)
        if not ds:
            print('NO VALID DELETION',r['n'],r['pvec'],r['m'],r['c']); continue
        mn=min(u['F'] for x,u in ds)
        mx=max(u['F'] for x,u in ds)
        if mn>s:
            allbad+=1
            if allbad<=10:
                print('ALL INCREASE q',qtarget,'S slack',s,'minU',mn,'maxU',mx,'n',r['n'],'prof',r['pvec'][:qtarget-1],'m,c,rho',r['m'],r['c'],r['rho'],'b',r['b'][2:qtarget+1])
    print('q',qtarget,'tested',cnt,'ALL-increase failures',allbad)
    return allbad

if __name__=='__main__':
    for q in [5,6,7]:
        test(q,2500,seed=q)

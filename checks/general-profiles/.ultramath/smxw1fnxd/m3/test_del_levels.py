import random
from collections import Counter,defaultdict
from explore import analyze_c
from sample_q7 import random_semigroup_q

def deletions(r):
    P=r['P_L']; m=r['m']; c=r['c']; out=[]
    for x in P:
        if x==m: continue
        Pp=[p for p in P if p!=x]
        u=analyze_c(Pp,c)
        if u['m']==r['m'] and u['c']==r['c'] and u['q']==r['q'] and u['rho']==r['rho'] and u['n']==r['n']-1:
            lev=(x+r['rho'])//r['m']
            out.append((x,lev,u))
    return out

for qtarget in [6,7]:
    rng=random.Random(100+qtarget)
    stats=Counter(); highest_bad=[]; nbad=0; cnt=0
    for it in range(4000):
        r=random_semigroup_q(70,qtarget,rng)
        if r is None or r['n']<3: continue
        ds=deletions(r)
        if not ds: continue
        cnt+=1
        s=r['F']
        good=[(x,lev,u) for x,lev,u in ds if u['F']<=s]
        if not good:
            nbad+=1
            print('ALL INCREASE q',qtarget,'n',r['n'],'prof',r['pvec'][:qtarget-1],'m,c,rho',r['m'],r['c'],r['rho'],'s',s,'slacks',[u['F'] for x,lev,u in ds])
            continue
        # check highest level primitive among P_L\m
        maxlev=max(lev for x,lev,u in ds)
        goodlevels=set(lev for x,lev,u in good)
        stats[(maxlev, maxlev in goodlevels)]+=1
        if maxlev not in goodlevels:
            highest_bad.append((r['n'],r['pvec'][:qtarget-1],r['m'],r['c'],r['rho'],s,maxlev,sorted(goodlevels),[(lev,u['F']) for x,lev,u in ds]))
    print('q',qtarget,'cnt',cnt,'allbad',nbad,'stats maxlev->good?',stats)
    print('highest good failures sample:')
    for z in highest_bad[:15]: print('  ',z)

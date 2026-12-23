import itertools, random, math
from collections import defaultdict

def stabilizer_stats(profs):
    profs=list(profs)
    if not profs: return dict(eff=1,full=1,kernel=1,eff_perms=[])
    L=len(profs[0])
    ps=sorted(profs); cols=[tuple(p[i] for p in ps) for i in range(L)]
    exact=defaultdict(list)
    for i,c in enumerate(cols): exact[c].append(i)
    kernel=1
    for idxs in exact.values(): kernel*=math.factorial(len(idxs))
    bysig=defaultdict(list)
    for c,idxs in exact.items(): bysig[tuple(sorted(c))].append((c,idxs))
    sig_classes=list(bysig.values())
    def class_perms(group):
        n=len(group); res=[]
        for perm in itertools.permutations(range(n)):
            if all(len(group[r][1])==len(group[perm[r]][1]) for r in range(n)):
                res.append(perm)
        return res
    choices=[class_perms(g) for g in sig_classes]
    valid=0; pset=set(profs); nontriv=[]
    for combo in itertools.product(*choices):
        mp={}
        for g,perm in zip(sig_classes,combo):
            for r,dst in enumerate(perm):
                for o,nw in zip(g[r][1],g[dst][1]): mp[o]=nw
        newset=set()
        for p in profs:
            q=[0]*L
            for o,nw in mp.items(): q[nw]=p[o]
            newset.add(tuple(q))
        if newset==pset:
            valid+=1
            if any(mp[i]!=i for i in range(L)): nontriv.append(mp)
    return dict(eff=valid,full=kernel*valid,kernel=kernel,eff_perms=nontriv)

def brute(profs):
    L=len(profs[0]); pset=set(profs); cnt=0
    for perm in itertools.permutations(range(L)):
        newset=set(tuple(p[perm[i]] for i in range(L)) for p in profs)
        if newset==pset: cnt+=1
    return cnt

random.seed(1)
for trial in range(200):
    L=random.randint(1,6); m=random.randint(1,5)
    profs=set()
    for _ in range(m):
        profs.add(tuple(random.randint(0,2) for _ in range(L)))
    profs=list(profs)
    if len(profs)!=m: continue
    a=stabilizer_stats(profs); b=brute(profs)
    if a['full']!=b:
        print('MISMATCH',L,profs,a,b); break
else: print('all tests passed')
# test symmetric set
for L in range(2,7):
    profs=[tuple(sorted(p,reverse=True)) for p in itertools.product(range(3),repeat=L)]
    profs=list(set(profs))
    a=stabilizer_stats(profs); b=brute(profs)
    print('sym L',L,len(profs),a['full'],b,a['eff'])

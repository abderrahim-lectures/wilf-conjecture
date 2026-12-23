import json, itertools, math
from collections import defaultdict, Counter
R='../../../research/corrected-depth-6'; R4='../../../research/corrected-depth-4'
def stabilizer_stats(profs):
    profs=list(profs)
    if not profs: return dict(L=0,m=0,eff=1,full=1,kernel=1,zero_cols=0,eff_perms=[])
    L=len(profs[0]); ps=sorted(profs)
    cols=[tuple(p[i] for p in ps) for i in range(L)]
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
    valid=0; nontriv=[]; pset=set(profs)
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
            if any(mp[i]!=i for i in range(L)):
                nontriv.append({str(i+1):mp[i]+1 for i in range(L) if mp[i]!=i})
    return dict(L=L,m=len(profs),eff=valid,full=kernel*valid,kernel=kernel,
                zero_cols=sum(1 for c in cols if all(v==0 for v in c)),eff_perms=nontriv)

lists={
 '148':json.load(open(R4+'/audit_m8_support_farey/certs/open_148_profiles.json')),
 '113':json.load(open(R4+'/audit_m8_support_farey/certs/remaining_open_after_m8.json')),
 '72':json.load(open(R+'/farey_m7/remaining_open_after_m7.json')),
 '66':json.load(open(R+'/farey_m1/work/remaining_after_m1.json')),
}
for name,lst in lists.items():
    byq=defaultdict(list)
    for x in lst: byq[(x['q'],x['n'])].append(tuple(x['p']))
    nontriv=[]; triv=0
    for key in sorted(byq):
        st=stabilizer_stats(byq[key])
        if st['eff']>1: nontriv.append((key,st['eff_perms'],st['eff'],st['full'],st['zero_cols']))
        else: triv+=1
    print(name,'slices',len(byq),'trivial',triv,'nontrivial',len(nontriv))
    for x in nontriv: print('   ',x)

# support sets
for q in (8,10):
    profs=[(3,)+(0,)*(q-1-1),(2,1)+(0,)*(q-1-2),(1,2)+(0,)*(q-1-3)]
    assert all(len(p)==q-1 for p in profs)
    print('support',q,stabilizer_stats(profs))

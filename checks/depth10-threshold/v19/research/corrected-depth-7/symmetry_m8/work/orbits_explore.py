import json, os, sys
from collections import Counter, defaultdict
from math import comb

R='../../../research/corrected-depth-6'
R4='../../../research/corrected-depth-4'

def comps_fixed(total,length,p1min=True):
    if length==1: yield (total,); return
    if not p1min:
        for v in range(total+1):
            for tail in comps_fixed(total-v,length-1,False): yield (v,)+tail
        return
    for p1 in range(1,total+1):
        for rest in comps_fixed(total-p1,length-1,False): yield (p1,)+rest

sys.path.insert(0, os.path.join(R,'depth28'))
import chain_cap as CC

def exp_residual(q):
    out=set()
    for n in range(3,q-1):
        J=CC.Jmin(q,n,CC.CH_closed)
        if not J or J<=2: continue
        L=J-1
        for c in comps_fixed(n,L,True):
            if c[0]==n: continue
            out.add(tuple(c)+(0,)*(q-2-L))
    return out

res=exp_residual(28)
open28=set(tuple(p) for p in json.load(open(os.path.join(R,'depth28','q28_open_residual_v2.json'))))
v2=set(tuple(json.loads(l)['p']) for l in open(os.path.join(R,'depth28','certs/q28_residual_v2.jsonl')))
rm=set(tuple(json.loads(l)['p']) for l in open(os.path.join(R,'depth28','q28_residual_after_margin.jsonl')))
margin = rm - v2 - open28

for n in sorted(set(sum(p) for p in res)):
    J=CC.Jmin(28,n,CC.CH_closed); L=J-1
    fam=[p for p in res if sum(p)==n]
    # orbits: canonical rep = (p1, sorted(p[1:L] desc), zeros)
    orbits=defaultdict(list)
    for p in fam:
        rep=tuple(sorted(p[1:L], reverse=True))
        orbits[(p[0],rep)].append(p)
    print(f"n={n} J={J} L={L} profiles={len(fam)} orbits={len(orbits)}")
    # orbit size stats vs multinomial
    sizes=Counter(len(v) for v in orbits.values())
    print("  orbit size multiset:", sorted(sizes.items())[:20], '...' if len(sizes)>20 else '')
    # how do statuses split in orbits?
    pure=0; mixed=0; open_orbs=0; cert_only=0; types=Counter()
    for rep,mem in orbits.items():
        st=tuple(sorted((('O' if p in open28 else 'V' if p in v2 else 'M' if p in margin else '?') for p in mem)))
        c=Counter(st)
        types[tuple(sorted(c.items()))]+=1
        if 'O' in c: open_orbs+=1
        # orbit invariant under permutation group? if mem all present yes by construction
    print("  orbit status composition types:", dict(types))
    # check whether any orbit is fully open or partially open
    fullopen=sum(1 for mem in orbits.values() if all(p in open28 for p in mem))
    partopen=sum(1 for mem in orbits.values() if any(p in open28 for p in mem) and not all(p in open28 for p in mem))
    print("  full-open orbits:", fullopen, "partial-open orbits:", partopen)
    # print a couple mixed orbit examples for n=10,14
    if n in (10,14):
        cnt=0
        for rep,mem in sorted(orbits.items()):
            sts=[('O' if p in open28 else 'V' if p in v2 else 'M' if p in margin else '?') for p in mem]
            if len(set(sts))>1 and cnt<3:
                print("   example:", mem[:8], "status", Counter(sts))
                cnt+=1

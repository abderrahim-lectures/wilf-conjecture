import json, os, sys
from fractions import Fraction as F
from math import comb
from collections import Counter, defaultdict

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

# import Jmin/CH_closed from research copy read-only via sys.path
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
print("q28 residual universe:", len(res))
slices=Counter(sum(p) for p in res)
print("slices:", sorted(slices.items()))
for n,cnt in sorted(slices.items()):
    fam=[p for p in res if sum(p)==n]
    # coordinate multisets
    L=26
    sigs=[tuple(sorted(p[i] for p in fam)) for i in range(L)]
    uniq=len(set(sigs))
    # active coords
    active=[i for i in range(L) if any(p[i] for p in fam)]
    sigs_act=[sigs[i] for i in active]
    print(f"n={n} count={cnt} active={len(active)} distinct_sigs={len(set(sigs_act))}/{len(active)}", "IDENTICAL" if len(set(sigs_act))<len(active) else "all-distinct")

# open list
open28=json.load(open(os.path.join(R,'depth28','q28_open_residual_v2.json')))
open28=[tuple(p) for p in open28]
print("open28:", len(open28), Counter(sum(p) for p in open28))
print("open subset of res:", set(open28)<=res)

# Farey lists
open148=json.load(open(os.path.join(R4,'audit_m8_support_farey/certs/open_148_profiles.json')))
open113=json.load(open(os.path.join(R4,'audit_m8_support_farey/certs/remaining_open_after_m8.json')))
open72=json.load(open(os.path.join(R,'farey_m7','remaining_open_after_m7.json')))
open66=json.load(open(os.path.join(R,'farey_m1','work','remaining_after_m1.json')))
for name,lst in [('148',open148),('113',open113),('72',open72),('66',open66)]:
    print(name, type(lst), len(lst), lst[0] if isinstance(lst,list) else '')
    qs=Counter(x['q'] for x in lst)
    print("  q:", sorted(qs.items()))

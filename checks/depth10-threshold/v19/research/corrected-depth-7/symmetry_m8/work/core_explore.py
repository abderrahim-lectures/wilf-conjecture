import json, os
from collections import Counter, defaultdict
R='../../../research/corrected-depth-6'; R4='../../../research/corrected-depth-4'
def core(p):
    p=list(p)
    while p and p[-1]==0: p.pop()
    return tuple(p)
def load(name,path):
    d=json.load(open(path)); return d
lists={
 '148':load('148',R4+'/audit_m8_support_farey/certs/open_148_profiles.json'),
 '113':load('113',R4+'/audit_m8_support_farey/certs/remaining_open_after_m8.json'),
 '72':load('72',R+'/farey_m7/remaining_open_after_m7.json'),
 '66':load('66',R+'/farey_m1/work/remaining_after_m1.json'),
}
for name,lst in lists.items():
    cores=defaultdict(list)
    for x in lst: cores[core(x['p'])].append((x['q'],x['n'],x['H']))
    multi={c:v for c,v in cores.items() if len(v)>1}
    print(name,'profiles',len(lst),'distinct cores',len(cores),'multi-core count',len(multi))
    # distribution
    print('  core mult dist',Counter(len(v) for v in cores.values()))
    for c,v in list(multi.items())[:20]:
        print('   ',c,v)
    print('  lengths of cores',Counter(len(c) for c in cores))
# cross intersections
for a in lists:
  for b in lists:
    if a<b:
      ca=set(core(x['p']) for x in lists[a]); cb=set(core(x['p']) for x in lists[b])
      print('inter',a,b,len(ca&cb), sorted(ca&cb)[:5])
# support profiles
sup={}
for q in (8,10):
    sup[q]=[(3,)+(0,)*(q-1-1),(2,1)+(0,)*(q-1-2),(1,2)+(0,)*(q-1-3)]
    print('sup',q,[core(p) for p in sup[q]])
# q28 universe cores vs farey cores
import sys
sys.path.insert(0,R+'/depth28')
import chain_cap as CC
def comps(total,length):
    if length==1: yield (total,); return
    for v in range(total+1):
        for t in comps(total-v,length-1): yield (v,)+t
res=set()
for n in range(3,27):
    J=CC.Jmin(28,n,CC.CH_closed)
    if not J or J<=2: continue
    for c in comps(n,J-1):
        p=(c[0]+1,)+c[1:] if False else None
    # use earlier: compositions p1>=1
    def comps1(total,length):
        if length==1: yield (total,); return
        for p1 in range(1,total+1):
            for t in comps(total-p1,length-1): yield (p1,)+t
    for c in comps1(n,J-1):
        if c[0]==n: continue
        res.add(tuple(c)+(0,)*(26-(J-1)))
print('universe cores distinct',len(set(core(p) for p in res)))
for name,lst in lists.items():
    cs=set(core(x['p']) for x in lst)
    ru=set(core(p) for p in res)
    print('intersection q28-universe vs',name,len(ru&cs), sorted(ru&cs)[:10])
for q in (8,10):
    cs=set(core(p) for p in sup[q])
    print('intersection universe vs sup',q,len(set(core(p) for p in res)&cs), 'with 148',len(set(core(x['p']) for x in lists['148'])&cs))

import sys, collections, itertools, math
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
sys.path.insert(0,'../../../research/etame-matching')
from lib import all_divsets
from verify_divset_residue import has_injection
from lattice_standard import standard_downset
# injective D<=3 e=3 by m
inj=collections.defaultdict(set)
for X in all_divsets(3,3):
    if sum(1 for u in X if sum(u)==1)!=3: continue
    if has_injection(X,3,len(X)): inj[len(X)].add(X)
print('injective e3 m counts', {m:len(v) for m,v in sorted(inj.items())})
# lattice standard shapes by m up to 20
for m in range(1,21):
    shapes=set()
    for a in itertools.product(range(m),repeat=3):
        if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
        X=standard_downset(a,m)
        if X is not None: shapes.add(X)
    # count those with maxdeg<=3
    sub=[X for X in shapes if max(sum(u) for u in X)<=3]
    print('m',m,'std',len(shapes),'std_deg3',len(sub),'inj_deg3',len(inj.get(m,[])), 'covered', len(set(inj.get(m,[]))&set(shapes)))

import sys, itertools, collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
sys.path.insert(0,'../../../research/etame-matching')
from lib import all_divsets, graph_from_divset
from verify_divset_residue import has_injection, vm_dp

def canon_max(maxs):
    # maxs list tuples; canonical over S3 permutations sorted
    best=None
    for p in itertools.permutations(range(3)):
        t=tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in maxs))
        if best is None or t<best: best=t
    return best

def maxs_of(X,n=3): return [u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(n))]
def shape_from_maxs(maxs):
    X=set()
    for a in maxs:
        for u in itertools.product(*[range(c+1) for c in a]):
            X.add(u)
    return frozenset(X)

ds=all_divsets(3,3)
classes=collections.defaultdict(list)
for X in ds:
    n1=sum(1 for u in X if sum(u)==1); D=sum(1 for u in X if sum(u)>=2)
    if D==0 or n1!=3: continue
    if has_injection(X,3,len(X)):
        ms=maxs_of(X)
        classes[canon_max(ms)].append(X)
print('num classes e=3 injective:',len(classes))
items=sorted(classes.items(), key=lambda kv:(len(kv[1]), kv[0]))
for ms, xs in items:
    X=xs[0]; m=len(X); H=tuple(sum(1 for u in X if sum(u)==d) for d in range(4))
    n1=3; D=m-4; gd=graph_from_divset(X,3); vm=vm_dp(gd['V'],gd['edges'],gd['loops']); marg=4*vm-2*D
    print(f'm={m:2d} c={len(ms)} H={H} vm={vm} marg={marg} mult={len(xs)} maxs={ms}')

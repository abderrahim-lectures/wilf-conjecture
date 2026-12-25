import sys, itertools, collections, time
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
sys.path.insert(0,'../../../research/etame-matching')
from lib import all_divsets, graph_from_divset, vm_integral_from_graph
from verify_divset_residue import has_injection, vm_dp

def invariants(X):
    n=len(next(iter(X)))
    n1=sum(1 for u in X if sum(u)==1)
    D=sum(1 for u in X if sum(u)>=2)
    maxs=[u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(n))]
    c=len(maxs)
    gd=graph_from_divset(X,n)
    vm=vm_dp(gd['V'],gd['edges'],gd['loops'])
    # hilbert
    H=tuple(sum(1 for u in X if sum(u)==d) for d in range(max(sum(u) for u in X)+1))
    return dict(m=len(X),n1=n1,D=D,c=c,vm=vm,margin=(n1+1)*vm-2*D,H=H,maxs=sorted(maxs),loops=len(gd['loops']))

for n,D in [(2,5),(2,6),(3,3)]:
    ds=all_divsets(n,D)
    stats=collections.Counter(); injs=[]
    for X in ds:
        inv=invariants(X)
        key=(inv['n1'], inv['m'])
        if inv['D']==0: continue
        inj=has_injection(X,n,inv['m'])
        if inj:
            injs.append((X,inv))
            stats[(n,inv['n1'],inv['c'],inv['H'],inv['vm']==0)] += 1
    print('=== n,D',n,D,'total',len(ds),'injective(D>0):',len(injs))
    # print summary by n1, c, H
    by=collections.Counter()
    for X,inv in injs:
        by[(inv['n1'],inv['c'])]+=1
    print('n1,c counts:',sorted(by.items()))
    byH=collections.Counter()
    for X,inv in injs:
        byH[(inv['n1'],inv['H'])]+=1
    print('H counts top:',sorted(byH.items(), key=lambda kv:-kv[1])[:30])
    # margins min
    print('min margin',min(inv['margin'] for X,inv in injs))

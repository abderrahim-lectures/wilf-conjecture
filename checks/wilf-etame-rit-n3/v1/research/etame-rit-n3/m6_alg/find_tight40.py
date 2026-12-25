import sys,itertools,math
sys.path.insert(0,'.')
from lattice_standard import standard_downset
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp
seen=set()
for a in itertools.product(range(40),repeat=3):
    if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],40))!=1: continue
    X=standard_downset(a,40)
    if X is None or X in seen: continue
    seen.add(X)
    n1=sum(1 for u in X if sum(u)==1); D=36
    cs=[u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]
    if len(cs)<=10:
        gd=graph_from_divset(X,3); vm=vm_dp(gd['V'],gd['edges'],gd['loops'])
        if 4*vm==72:
            print('tight',a,len(cs),vm,len(gd['V']),len(gd['loops']))
            print('X=',sorted(X)); break

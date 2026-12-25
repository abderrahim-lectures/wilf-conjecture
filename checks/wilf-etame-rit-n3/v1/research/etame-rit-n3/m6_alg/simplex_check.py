import sys,itertools,time,math
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import has_injection

def simplex(d):
    return frozenset((i,j,k) for i in range(d+1) for j in range(d+1) for k in range(d+1) if i+j+k<=d)

for d in range(1,8):
    X=simplex(d); m=len(X); D=m-4
    if D<=0: print('d',d,'m',m,'trivial'); continue
    gd=graph_from_divset(X,3); V=gd['V']; E=gd['edges']; L=gd['loops']
    if len(V)<=22:
        from verify_divset_residue import vm_dp
        vm=vm_dp(V,E,L)
    else:
        vm=vm_integral_from_graph(V,E,L)
    print('d',d,'m',m,'D',D,'V',len(V),'loops',len(L),'vm',vm,'margin',4*vm-2*D,flush=True)

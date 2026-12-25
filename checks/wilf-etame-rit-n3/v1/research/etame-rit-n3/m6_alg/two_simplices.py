import sys,itertools
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp, has_injection

def two_simplex(d):
    A={(0,j,k) for j in range(d+1) for k in range(d+1-j)}
    B={(i,0,k) for i in range(d+1) for k in range(d+1-i)}
    return frozenset(A|B)
for d in range(1,9):
    X=two_simplex(d); m=len(X); D=m-4; n1=3
    gd=graph_from_divset(X,3); V=gd['V']; E=gd['edges']; L=gd['loops']
    if not V: vm=0
    elif len(V)<=22: vm=vm_dp(V,E,L)
    else: vm=vm_integral_from_graph(V,E,L)
    marg=4*vm-2*D
    print('d',d,'m',m,'D',D,'V',len(V),'loops',len(L),'vm',vm,'margin',marg, 'H',[sum(1 for u in X if sum(u)==k) for k in range(d+1)])

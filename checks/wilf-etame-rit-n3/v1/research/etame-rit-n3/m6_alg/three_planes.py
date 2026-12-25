import sys
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp, has_injection
def three_planes(d):
    X=set()
    for i in range(d+1):
      for j in range(d+1-i):
        for k in range(d+1-i-j):
          if (i==0)+(j==0)+(k==0)>=2: X.add((i,j,k))
    return frozenset(X)
for d in range(1,9):
    X=three_planes(d); m=len(X);D=m-4
    gd=graph_from_divset(X,3); V=gd['V'];E=gd['edges'];L=gd['loops']
    if not V: vm=0
    elif len(V)<=22: vm=vm_dp(V,E,L)
    else: vm=vm_integral_from_graph(V,E,L)
    print('d',d,'m',m,'D',D,'V',len(V),'loops',len(L),'vm',vm,'margin',4*vm-2*D,flush=True)
    if m<=64:
        print('   inj',has_injection(X,3,m),flush=True)

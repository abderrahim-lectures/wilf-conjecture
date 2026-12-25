import sys,collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets, graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp
def vm2(X):
    gd=graph_from_divset(X,2); V=gd['V']; E=gd['edges']; L=gd['loops']
    if len(V)<=22: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)
worst=[]; minval=10**9
for Dmax in [5,6]:
  for X in all_divsets(2,Dmax):
    if sum(1 for u in X if sum(u)==1)!=2: continue
    a=len(X); vm=vm2(X)
    r=2*vm-a
    if r<minval: minval=r; worst=[(r,a,vm,sorted(X))]
    elif r==minval: worst.append((r,a,vm,sorted(X)))
print('min 2vm-a',minval,'examples')
for w in worst[:5]: print(w)
# test vm >= (a-h?)/2 etc

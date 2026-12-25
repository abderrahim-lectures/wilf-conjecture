import sys,collections,itertools
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets, graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp

def vm2(X):
    gd=graph_from_divset(X,2); V=gd['V']; E=gd['edges']; L=gd['loops']
    if len(V)<=22: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)

for Dmax in [5,6]:
    bad=[]; minr=10**9; cnt=0
    for X in all_divsets(2,Dmax):
        n1=sum(1 for u in X if sum(u)==1)
        if n1!=2: continue
        D=len(X)-3
        if D<=0: continue
        # constraints depends on chosen axis; test both axes? Define h_k = max k +1, h_j=max j+1.
        vm=vm2(X); cnt+=1
        for axis in [1,0]:
            h=max(u[axis] for u in X)+1
            r=3*vm - (2*D - (h-2))
            if r<minr: minr=r; arg=(len(X),D,h,vm,sorted(X))
            if r<0: bad.append((r,len(X),D,h,vm,sorted(X)))
    print('Dmax',Dmax,'tested',cnt,'bad',len(bad),'minr',minr)
    if bad: print(' first bad',bad[:5])

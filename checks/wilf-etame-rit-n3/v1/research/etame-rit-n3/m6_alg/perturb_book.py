import sys,itertools
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp, has_injection

def book(d1,d2):
    A={(0,j,k) for j in range(d1+1) for k in range(d1+1-j)}
    B={(i,0,k) for i in range(d2+1) for k in range(d2+1-i)}
    return frozenset(A|B)
def vm_of(X):
    gd=graph_from_divset(X,3); V=gd['V'];E=gd['edges'];L=gd['loops']
    if not V: return 0
    if len(V)<=24: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)
def corners(X,n=3): return [u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(n))]
for d in [2,3,4,5,6]:
    X0=book(d,d); m=len(X0)
    for u in corners(X0):
        X=X0-{u}; mm=len(X); D=mm-4
        vm=vm_of(X); marg=4*vm-2*D
        inj=None
        if mm<=40: inj=has_injection(X,3,mm)
        print('d',d,'remove',u,'m',mm,'vm',vm,'marg',marg,'inj',inj,flush=True)

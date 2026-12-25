import sys
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp, has_injection
def book(d1,d2):
    A={(0,j,k) for j in range(d1+1) for k in range(d1+1-j)}
    B={(i,0,k) for i in range(d2+1) for k in range(d2+1-i)}
    return frozenset(A|B)
res=[]
for d1 in range(1,8):
  for d2 in range(d1,9):
    X=book(d1,d2); m=len(X); D=m-4
    if m<=4: continue
    gd=graph_from_divset(X,3); V=gd['V'];E=gd['edges'];L=gd['loops']
    if not V: vm=0
    elif len(V)<=24: vm=vm_dp(V,E,L)
    else: vm=vm_integral_from_graph(V,E,L)
    marg=4*vm-2*D
    res.append((marg,m,d1,d2,vm,D,len(V)))
res.sort()
print('worst margins:')
for r in res[:25]: print(r)
print('num negative',sum(1 for r in res if r[0]<0))
# test injection for negative or zero small m
for marg,m,d1,d2,vm,D,nV in res:
    if marg<=0 and m<=40:
        X=book(d1,d2)
        print('TEST d1,d2',d1,d2,'m',m,'marg',marg,'inj',has_injection(X,3,m),flush=True)

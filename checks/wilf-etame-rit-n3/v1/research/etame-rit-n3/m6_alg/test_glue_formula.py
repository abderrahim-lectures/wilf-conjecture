import sys,random
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp
def vm2(X):
    gd=graph_from_divset(X,2); V=gd['V']; E=gd['edges']; L=gd['loops']
    if len(V)<=22: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)
def vm3(X):
    gd=graph_from_divset(X,3); V=gd['V']; E=gd['edges']; L=gd['loops']
    if len(V)<=22: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)
rng=random.Random(3)
def rand_2d():
    rows=[]; cur=rng.randint(2,9)
    while cur>0 and len(rows)<9:
        rows.append(cur)
        cur=max(1,cur-rng.randint(0,min(2,cur))) if rng.random()<0.7 else rng.randint(1,cur)
        if len(rows)>=4 and rng.random()<0.2: break
        if len(rows)>=4 and cur==1 and rng.random()<0.5: break
    if len(rows)<2: rows=[2,1]
    return frozenset((j,k) for j in range(len(rows)) for k in range(rows[j]))
mins=10**9; bad=None
for trial in range(500):
    A=rand_2d(); B=rand_2d()
    hA=max(k for j,k in A)+1; hB=max(k for j,k in B)+1; h=min(hA,hB)
    # C shared axis length h, as 2D chain in k? C={(0,k):k<h}
    C=frozenset((0,k) for k in range(h))
    X=frozenset((0,j,k) for j,k in A)|frozenset((i,0,k) for i,k in B)
    vx=vm3(X); va=vm2(A); vb=vm2(B); vc=vm2(C)
    diff=vx-(va+vb-vc)
    if diff<mins: mins=diff; best=(A,B,vx,va,vb,vc)
    if diff<0 and bad is None: bad=(A,B,vx,va,vb,vc)
print('min diff',mins,'bad',bad is not None)
if bad: print(bad)

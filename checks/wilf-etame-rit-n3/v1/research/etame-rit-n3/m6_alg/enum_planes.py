import sys,time,collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets, graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp
def vm3(X):
    gd=graph_from_divset(X,3); V=gd['V'];E=gd['edges'];L=gd['loops']
    if not V: return 0
    if len(V)<=22: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)
Dmax=int(sys.argv[1]) if len(sys.argv)>1 else 5
t=time.time()
planes=all_divsets(2,Dmax)
print('2d shapes',len(planes))
# Represent each 2D downset in coordinates (j,k) for A; to embed as plane i=0: (0,j,k); as plane j=0: (i,0,k) need coords (i,k) from same shape.
# We'll enumerate ordered pairs A,B of 2D downsets; X=A_plane x=0 union B_plane y=0.
shapes=set()
for A in planes:
    Ap=frozenset((0,j,k) for j,k in A)
    # axis height hA = max k +1
    hA=max(k for j,k in A)+1
    for B in planes:
        # intersection along z-axis length = min(hA, max k in B +1); union downset always? A and B both contain k-axis 0..hA-1 etc; intersection chain length min yes; union is downset.
        Bp=frozenset((i,0,k) for i,k in B)
        X=Ap|Bp
        shapes.add(X)
print('shapes',len(shapes),'time',time.time()-t)
wild=[]; margins=collections.Counter(); minm=10**9
for X in shapes:
    m=len(X); n1=sum(1 for u in X if sum(u)==1); D=m-1-n1
    if D==0 or n1!=3: continue
    # quick greedy
    # use graph only if potential? build graph anyway
    gd=graph_from_divset(X,3); V=gd['V'];E=gd['edges'];L=gd['loops']
    # greedy
    Ls=set(L); el=[]
    for u,v in E:
        if u==v: continue
        wt=(0 if u in Ls else 1)+(0 if v in Ls else 1)
        if wt>0: el.append((wt,u,v))
    el.sort(reverse=True); used=set(); g=0
    for wt,u,v in el:
        if u in used or v in used: continue
        used.add(u);used.add(v);g+=wt
    greedy=len(Ls)+g
    if (n1+1)*greedy<2*D:
        vm=vm_dp(V,E,L) if len(V)<=22 else vm_integral_from_graph(V,E,L)
        marg=(n1+1)*vm-2*D
        if marg<minm: minm=marg
        if marg<0: wild.append((m,n1,D,vm,marg,X))
print('wild count',len(wild),'minm',minm,'time',time.time()-t)
for w in wild[:10]: print(w[:5],sorted(w[5])[:20])

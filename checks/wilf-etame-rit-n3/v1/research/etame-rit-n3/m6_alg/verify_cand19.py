import sys, itertools, math, collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp, has_injection
from lattice_standard import standard_downset

m=19
cands={}
for a in itertools.product(range(m),repeat=3):
    if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
    X=standard_downset(a,m)
    if X is None: continue
    n1=sum(1 for u in X if sum(u)==1); D=m-1-n1
    if D==0: continue
    cs=[u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]
    # greedy
    gd=graph_from_divset(X,3); loops=gd['loops']; L=set(loops)
    el=[]
    for u,v in gd['edges']:
        if u==v: continue
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt>0: el.append((wt,u,v))
    el.sort(reverse=True); used=set(); g=0
    for wt,u,v in el:
        if u in used or v in used: continue
        used.add(u); used.add(v); g+=wt
    greedy=len(L)+g
    if 4*greedy < 2*D:
        cands.setdefault(X,[]).append(a)
print('num distinct shapes',len(cands))
for X,slopes in cands.items():
    print('X=',sorted(X))
    print('slopes count',len(slopes),'sample',slopes[:20])
    print('m,n1,D,corners',len(X),sum(1 for u in X if sum(u)==1),len(X)-4,len([u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]))
    gd=graph_from_divset(X,3)
    vm=vm_dp(gd['V'],gd['edges'],gd['loops'])
    marg=4*vm-2*(len(X)-4)
    print('exact vm',vm,'margin',marg,'vertices',len(gd['V']),'loops',len(gd['loops']),'edges',len(gd['edges']))
    print('H',tuple(sum(1 for u in X if sum(u)==d) for d in range(max(sum(u) for u in X)+1)))
    # verify slope injection
    a=slopes[0]; vals=[sum(a[i]*u[i] for i in range(3))%m for u in X]
    print('slope',a,'distinct?',len(set(vals))==m, sorted(vals))
    print('has_injection',has_injection(X,3,m))

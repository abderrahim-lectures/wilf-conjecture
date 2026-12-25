import sys,itertools,collections,time
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp

def vm_of(X):
    gd=graph_from_divset(X,3)
    V=gd['V']; E=gd['edges']; L=gd['loops']
    if len(V)<=20: return vm_dp(V,E,L)
    return vm_integral_from_graph(V,E,L)
def corners(X):
    return [u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]
rows=[]
for line in open('../m3/wild_d4_canon.txt'):
    t=line.split()
    if not t: continue
    m,D,nc,nV,vm,mm=map(int,t[:6])
    X=frozenset(tuple(map(int,x.split(','))) for x in t[6:])
    rows.append((m,D,nc,nV,vm,X))
print('rows',len(rows))
cnt=collections.Counter(); minimal=[]; nonmin=[]
for m,D,nc,nV,vm,X in rows:
    if m>26: continue
    # verify margin
    n1=sum(1 for u in X if sum(u)==1)
    assert (n1+1)*vm<2*D
    cs=corners(X)
    # delete any corner: factor with slack 1 = n1+1+1 (assuming n1 unchanged; corner deg>=2)
    bad_min=True
    for u in cs:
        Xp=X-{u}
        n1p=sum(1 for w in Xp if sum(w)==1)
        Dp=sum(1 for w in Xp if sum(w)>=2)
        vmp=vm_of(Xp)
        marg=(n1p+1+1)*vmp-2*Dp
        if marg<0:
            bad_min=False; break
    cnt[bad_min]+=1
    if bad_min: minimal.append((m,X))
    else: nonmin.append((m,X))
print('deletion-minimal count',cnt[True],'nonminimal',cnt[False])
print('minimal m dist',collections.Counter(m for m,X in minimal))
print('nonmin m dist',collections.Counter(m for m,X in nonmin))

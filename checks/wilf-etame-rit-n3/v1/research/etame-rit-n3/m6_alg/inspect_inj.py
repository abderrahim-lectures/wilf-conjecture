import sys, collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
sys.path.insert(0,'../../../research/etame-matching')
from lib import all_divsets, graph_from_divset
from verify_divset_residue import has_injection, vm_dp

def maxs_of(X,n): return sorted([u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(n))])
def inv(X,n):
    n1=sum(1 for u in X if sum(u)==1); D=sum(1 for u in X if sum(u)>=2)
    c=len(maxs_of(X,n)); gd=graph_from_divset(X,n); vm=vm_dp(gd['V'],gd['edges'],gd['loops'])
    return n1,D,c,vm,(n1+1)*vm-2*D

ds=all_divsets(3,3)
rows=[]
for X in ds:
    n1,D,c,vm,marg=inv(X,3)
    if D==0: continue
    if has_injection(X,3,len(X)):
        rows.append((c,len(X),n1,D,vm,marg,sorted(X)))
rows.sort(reverse=True)
print('num',len(rows))
for r in rows[:10]:
    print('c,m,n1,D,vm,marg=',r[:6])
    print(' maxs=',maxs_of(set(r[6]),3))
    print(' H=',tuple(sum(1 for u in r[6] if sum(u)==d) for d in range(4)))

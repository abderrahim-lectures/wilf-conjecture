import sys,itertools,collections,random
sys.path.insert(0,'.')
from lattice_standard import standard_downset
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp

def corners(X):
    return [u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]
def boundary_out(X):
    # minimal outside monomials: v=w+e_i with w in X, v not in X
    out=set()
    for w in X:
        for i in range(3):
            v=tuple(w[j]+(1 if j==i else 0) for j in range(3))
            if v not in X:
                # all immediate divisors of v in X? since v=w+e_i, need v-e_k in X for all k with v[k]>0
                if all(tuple(v[j]-(1 if j==k else 0) for j in range(3)) in X for k in range(3) if v[k]>0):
                    out.add(v)
    return out

def flips(X,a,m):
    # return list (u,v,newX) replacing corner u by boundary v with same residue
    res={}
    for v in boundary_out(X):
        r=sum(a[i]*v[i] for i in range(3))%m
        res.setdefault(r,[]).append(v)
    cs=corners(X)
    out=[]
    for u in cs:
        r=sum(a[i]*u[i] for i in range(3))%m
        for v in res.get(r,[]):
            if v==u: continue
            Xn=frozenset((set(X)-{u})|{v})
            # verify downset
            ok=all(tuple(w[j]-(1 if j==k else 0) for j in range(3)) in Xn for w in Xn for k in range(3) if w[k]>0)
            if ok: out.append((u,v,Xn))
    return out

if __name__=='__main__':
    # test reachability for m=6,7 from all standard shapes of all slopes
    for m in [6,7]:
        std=set()
        for a in itertools.product(range(m),repeat=3):
            import math
            if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
            X=standard_downset(a,m)
            if X is not None: std.add(X)
        # BFS union over slopes? flips use same slopes; group by slopes
        reach=set(std)
        for a in itertools.product(range(m),repeat=3):
            import math
            if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
            X0=standard_downset(a,m)
            if X0 is None: continue
            q=[X0]; seen={X0}
            while q:
                X=q.pop()
                for u,v,Xn in flips(X,a,m):
                    if Xn not in seen:
                        seen.add(Xn); q.append(Xn)
            reach |= seen
        print('m',m,'std',len(std),'reach_flat',len(reach))
        # compare with all injective downsets in deg<=3
        from lib import all_divsets
        from verify_divset_residue import has_injection
        inj=set()
        for X in all_divsets(3,3):
            if len(X)==m and has_injection(X,3,m): inj.add(X)
        print('inj_deg3',len(inj),'missing from reach',len(inj-reach),'extra not inj?',len(reach-inj))

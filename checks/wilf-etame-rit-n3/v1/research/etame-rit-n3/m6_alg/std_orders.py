import itertools, math, collections, sys
sys.path.insert(0,'.')
from lattice_standard import standard_downset

def standard_downset_order(a,m,perm=(0,1,2)):
    """degree-lex then lex priority perm (first coordinate in perm most significant, prefer smaller).
    Implement by permuting a and coordinates."""
    aa=tuple(a[perm[k]] for k in range(3))
    X=standard_downset(aa,m)
    if X is None: return None
    # map back: tuple in permuted coords v -> original u with u[perm[k]]=v[k]
    inv=[0]*3
    for k in range(3): inv[perm[k]]=k
    # v[k]=u[perm[k]] => u[j]=v[inv[j]]
    return frozenset(tuple(v[inv[j]] for j in range(3)) for v in X)

if __name__=='__main__':
    # test cover injective D<=3
    sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
    sys.path.insert(0,'../../../research/etame-matching')
    from lib import all_divsets
    from verify_divset_residue import has_injection
    inj=collections.defaultdict(set)
    for X in all_divsets(3,3):
        if sum(1 for u in X if sum(u)==1)==3 and has_injection(X,3,len(X)):
            inj[len(X)].add(X)
    perms=list(itertools.permutations(range(3)))
    for m in range(4,17):
        shapes=set()
        for a in itertools.product(range(m),repeat=3):
            if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
            for p in perms:
                X=standard_downset_order(a,m,p)
                if X is not None: shapes.add(X)
        print('m',m,'std6',len(shapes),'inj_deg3',len(inj.get(m,[])),'covered',len(set(inj.get(m,[]))&shapes),'missing',len(set(inj.get(m,[]))-shapes))

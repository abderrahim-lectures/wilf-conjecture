import random, sys
from cluster import invariants_cluster, Bq

def try_semigroup(q, prims, m):
    c = q*m
    # all prims must be < c and >= m+1
    inv = invariants_cluster(m, prims, c)
    assert inv['q'] == q
    return inv

def search(q, a, b, trials=2000, mmin=30, mmax=120, seed=1, only_support12=True):
    rng = random.Random(seed)
    best = None
    for t in range(trials):
        m = rng.randint(mmin, mmax)
        # a extra level-1 primitives: offsets in [1,m-1]
        # b level-2 primitives: offsets in [0,m-1]
        us = rng.sample(range(1, m), a) if a <= m-1 else []
        vs = rng.sample(range(0, m), b) if b <= m else []
        prims = [m+u for u in us] + [2*m+v for v in vs]
        if not prims: continue
        try:
            inv = invariants_cluster(m, sorted(prims), q*m)
        except AssertionError:
            continue
        prof = inv['profile']
        if only_support12:
            if any(prof[i] != 0 for i in range(2, len(prof))): continue
            if prof[1] == 0: continue
        key = inv['W0']
        if best is None or key < best[0]:
            best = (key, m, us, vs, inv)
            print("q",q,"a,b",a,b,"new best",best[0],"m",m,"us",us,"vs",vs,"profile",prof,"W0",inv['W0'],"alpha",inv['alpha'],"ell",inv['ell'],"Bq",Bq(q,inv['n']))
    return best

if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv)>1 else 5
    a = int(sys.argv[2]) if len(sys.argv)>2 else 1
    b = int(sys.argv[3]) if len(sys.argv)>3 else 1
    trials = int(sys.argv[4]) if len(sys.argv)>4 else 500
    search(q,a,b,trials=trials)

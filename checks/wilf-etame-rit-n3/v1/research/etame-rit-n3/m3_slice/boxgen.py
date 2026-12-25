import itertools

def _setup(dims):
    A,B,C = dims
    mons = [t for t in itertools.product(range(A),range(B),range(C))]
    mons.sort(key=lambda t:(sum(t),t))
    idx = {t:i for i,t in enumerate(mons)}
    preds = []
    for t in mons:
        ps=[]
        for j in range(3):
            if t[j]>0:
                u=list(t); u[j]-=1; ps.append(idx[tuple(u)])
        preds.append(ps)
    return mons, preds

def all_divsets_box(dims):
    mons, preds = _setup(dims)
    n=len(mons); out=[]
    def rec(i, chosen):
        if i==n:
            out.append(frozenset(mons[j] for j in chosen)); return
        if all(p in chosen for p in preds[i]):
            chosen.add(i); rec(i+1, chosen); chosen.remove(i)
        if i!=0:
            rec(i+1, chosen)
    rec(0,set())
    return out

def all_divsets_box_iter(dims):
    mons, preds = _setup(dims)
    n=len(mons); chosen=set()
    def rec(i):
        if i==n:
            yield frozenset(mons[j] for j in chosen); return
        if all(p in chosen for p in preds[i]):
            chosen.add(i)
            yield from rec(i+1)
            chosen.remove(i)
        if i!=0:
            yield from rec(i+1)
    yield from rec(0)

def all_divsets_degree(n, D):
    """All divisor-closed monomial sets in n variables of max total degree <= D.
    Includes the empty product tuple (0,...,0). Local copy (integer-only)."""
    mons = [t for t in itertools.product(range(D + 1), repeat=n) if sum(t) <= D]
    layers = [[t for t in mons if sum(t) == d] for d in range(D + 1)]
    X = {tuple([0] * n)}
    out = []
    def rec(d):
        if d > D:
            out.append(frozenset(X)); return
        cand = [t for t in layers[d]
                if all(tuple(t[:i] + (t[i] - 1,) + t[i + 1:]) in X
                       for i in range(n) if t[i] > 0)]
        for mask in range(1 << len(cand)):
            add = [cand[i] for i in range(len(cand)) if mask >> i & 1]
            X.update(add)
            rec(d + 1)
            for t in add:
                X.remove(t)
    rec(1)
    return out

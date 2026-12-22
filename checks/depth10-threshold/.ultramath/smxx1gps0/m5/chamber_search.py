#!/usr/bin/env python3
"""Fast integer generic-chamber search for profiles with B elements at levels u_i.

Chamber parameters: alpha = rho/m = a/D, delta_i/m = d_i/D (0<=d_i<D),
with d_i>a when u_i=1 (level-1 primitive >m implies delta>rho).

Level of multiset counts r_i (total r):
  j = floor( ( sum_i r_i*(u_i*D + d_i) - (r-1)*a ) / D ).
Generic assumption: all multiset sums are distinct and Apery whenever j<=q.
"""
from math import comb
import random, sys, time

def multiset_types(b, q):
    out = []
    for r in range(2, q + 1):
        def gen(i, rem, cur):
            if i == b - 1:
                yield tuple(cur + [rem])
            else:
                for v in range(rem + 1):
                    yield from gen(i + 1, rem - v, cur + [v])
        for t in gen(0, r, []):
            out.append((t, r))
    return out

def eval_int(q, nlist, D, a, d, types=None):
    b = len(nlist); n = b + 1
    Lp = sum(u - 1 for u in nlist)
    if types is None:
        types = multiset_types(b, q)
    ud = [nlist[i] * D + d[i] for i in range(b)]
    counts = {}
    for t, r in types:
        num = -((r - 1) * a)
        for i in range(b):
            if t[i]:
                num += t[i] * ud[i]
        j = num // D
        if j <= q:
            counts[j] = counts.get(j, 0) + 1
    C0 = n * (n - 1) * (q - 1) - n * Lp
    obj = C0
    for j, c in counts.items():
        obj += (n * (q - j) - q) * c
    return obj, counts, Lp

def random_search(q, nlist, D=200, Nsamp=20000, seed=0, topk=5):
    rng = random.Random(seed)
    b = len(nlist)
    types = multiset_types(b, q)
    results = []
    best = None
    for _ in range(Nsamp):
        a = rng.randrange(D)
        d = []
        ok = True
        for u in nlist:
            if u == 1:
                if a + 1 >= D:
                    ok = False; break
                d.append(rng.randrange(a + 1, D))
            else:
                d.append(rng.randrange(D))
        if not ok: continue
        obj, counts, Lp = eval_int(q, nlist, D, a, d, types)
        if len(results) < topk:
            results.append((obj, a, tuple(d))); results.sort()
        elif obj < results[-1][0]:
            results[-1] = (obj, a, tuple(d)); results.sort()
        if best is None or obj < best[0]:
            best = (obj, a, tuple(d), counts, Lp)
    return results, best

def local_search(q, nlist, D, start, steps=2000, seed=0):
    """Hill climb on integer grid (a,d) moving +/-1..5."""
    rng = random.Random(seed)
    b = len(nlist)
    types = multiset_types(b, q)
    def valid(a,d):
        for i,u in enumerate(nlist):
            if u==1 and d[i] <= a: return False
        return 0 <= a < D and all(0 <= x < D for x in d)
    a, d = start
    d = list(d)
    obj = eval_int(q, nlist, D, a, d, types)[0]
    best = (obj, a, tuple(d))
    for _ in range(steps):
        na, nd = a, d[:]
        if rng.random() < 0.5:
            na = min(D-1, max(0, a + rng.choice([-3,-2,-1,1,2,3])))
        else:
            i = rng.randrange(b)
            nd[i] = min(D-1, max(0, nd[i] + rng.choice([-5,-3,-2,-1,1,2,3,5])))
        if not valid(na, nd): continue
        no = eval_int(q, nlist, D, na, nd, types)[0]
        if no <= obj:
            obj, a, d = no, na, nd
            if obj < best[0]:
                best = (obj, a, tuple(d))
    return best

if __name__ == "__main__":
    assert eval_int(10, [2, 2], 1000, 998, [1, 50])[0] == -52
    assert eval_int(10, [2, 2, 2], 1000, 998, [1, 50, 100])[0] == -216
    t0 = time.time()
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 120
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
    profiles = [[2,2],[1,2],[2,2,2],[1,2,2],[1,1,2],
                [2,2,2,2],[1,2,2,2],[1,1,2,2],[1,1,1,2]]
    for nlist in profiles:
        res, best = random_search(q, nlist, D=D, Nsamp=N, seed=1)
        # local refine top 3
        refined = []
        for obj, a, d in res[:3]:
            refined.append(local_search(q, nlist, D, (a,d), steps=1500, seed=2))
        refined.sort()
        print("q", q, "levels", nlist, "best random/local", res[0], refined[0],
              "Lp", sum(u-1 for u in nlist), "t", round(time.time()-t0,1))
        sys.stdout.flush()

#!/usr/bin/env python3
"""For each of the 148 open profiles, compute cell-wise LP minimum over
all Farey cells of order q; compare to H-1."""
import sys, os, json, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model, profile_cache, cells, solve_float

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
exc = json.load(open(os.path.join(HERE, 'work', 'exceptions_148.json')))
lim = int(sys.argv[1]) if len(sys.argv) > 1 else len(exc)
t0 = time.time()
out = []
for idx, z in enumerate(exc[:lim]):
    q, n, p = z['q'], z['n'], tuple(z['p'])
    H = z['H']
    cache = profile_cache(p, q)
    best = None; bestcell = None; nvars = None
    for (lam, mu, op) in cells(q):
        m = model(p, q, lam, mu, op, cache=cache)
        v, _ = solve_float(m)
        if v is None: continue
        if best is None or v < best:
            best = v; bestcell = (str(lam), str(mu), op); nvars = m['N']
    status = 'PROVABLE' if (best is not None and F(best) > F(H)-1) else ('close' if best is not None and best > H-2 else 'no')
    out.append(dict(q=q, n=n, p=list(p), H=H, cellmin=best, bestcell=bestcell, nvars=nvars, status=status))
    print(f"[{idx+1}/{lim}] q={q} n={n} p={p} H={H} cellmin={best:.6f} gapH={None if best is None else best-H:.4f} {status} t={time.time()-t0:.1f}", flush=True)
json.dump(out, open(os.path.join(HERE, 'work', 'cellwise_148.json'), 'w'))
from collections import Counter
print("status counts:", Counter(x['status'] for x in out))

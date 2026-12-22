#!/usr/bin/env python3
"""Test whether finer Farey partitions (order K = mult*q) of the
type-window cell relaxation close more of the remaining open profiles.
Float LP oracle only; any closure must later be re-certified exactly."""
import sys, os, json, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model, profile_cache, solve_float
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def bps(K):
    return sorted(set(F(a, b) for b in range(1, K + 1) for a in range(b + 1)))

def cells_K(K):
    B = bps(K); out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False)); out.append((a, b, True))
    return out

def best_over_cells(p, q, cl, cache):
    best = None; bestcell = None
    for (lam, mu, op) in cl:
        m = model(p, q, lam, mu, op, cache=cache)
        v, _ = solve_float(m)
        if v is None: continue
        if best is None or v < best:
            best = v; bestcell = (lam, mu, op)
    return best, bestcell

def main():
    mult = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    rem = json.load(open(os.path.join(HERE, 'certs', 'remaining_open_after_m8.json')))
    cacheK = {}
    out = []
    t0 = time.time()
    nclosed_float = 0
    for idx, z in enumerate(rem):
        q, n, p, H = z['q'], z['n'], tuple(z['p']), z['H']
        if q * mult not in cacheK:
            cacheK[q * mult] = cells_K(q * mult)
        cl = cacheK[q * mult]
        cache = profile_cache(p, q)
        best, bc = best_over_cells(p, q, cl, cache)
        status = 'PROVABLE' if (best is not None and F(best) > F(H) - 1) else 'no'
        if status == 'PROVABLE':
            nclosed_float += 1
        out.append(dict(q=q, n=n, p=list(p), H=H, K=mult*q, best=best,
                        status=status, bestcell=[str(bc[0]), str(bc[1]), bool(bc[2])] if bc else None))
        if status == 'PROVABLE':
            print(f'[{idx+1}/{len(rem)}] q={q} n={n} p={p} H={H} best={best:.6f} gap={best-H:.4f} PROVABLE t={time.time()-t0:.0f}', flush=True)
    json.dump(out, open(os.path.join(HERE, 'work', f'finer_K{mult}q_remaining.json'), 'w'))
    print(f'MULT {mult} done: {nclosed_float} of {len(rem)} PROVABLE by K={mult}q cells, elapsed {time.time()-t0:.1f}s')
    from collections import Counter
    print(Counter((x['q']) for x in out if x['status']=='PROVABLE'))

if __name__ == '__main__':
    main()

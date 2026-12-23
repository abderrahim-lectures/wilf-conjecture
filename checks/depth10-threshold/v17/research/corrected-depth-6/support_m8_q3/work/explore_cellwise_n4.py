#!/usr/bin/env python3
import sys, os, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache, solve_float as tf_solve

def prof(q, a, b, n):
    p = [0]*(q-1)
    p[0] = a+1
    p[1] = b
    assert sum(p) == n
    return tuple(p)

for q in [5,6,7]:
    for n in [4]:
        for a in range(0,n):
            b = n-1-a
            p = prof(q,a,b,n)
            cache = profile_cache(p,q)
            t0=time.time()
            best=None; bestcell=None; vals=[]
            for (lam,mu,openf) in cells(q):
                m = model(p,q,lam,mu,openf,cache=cache)
                val,_ = solve_float(m) if False else (None,None)
                from typewindow import solve_float as sf
                val,_ = sf(m)
                vals.append((val,lam,mu,openf,m['N']))
                if best is None or (val is not None and val<best):
                    best=val; bestcell=(lam,mu,openf)
            print(f'q={q} n={n} a={a} b={b} p={p} Nmax={max(v[4] for v in vals)} best_float={best} at {bestcell} cells={len(vals)} time={time.time()-t0:.2f}')
            for v in vals:
                print('   cell', v[1], v[2], 'open' if v[3] else 'pt', 'float=', v[0], 'N=', v[4])

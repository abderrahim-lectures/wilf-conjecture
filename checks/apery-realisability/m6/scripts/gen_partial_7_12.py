#!/usr/bin/env python3
"""Exact rational dual certificates for C_T(p) at
q=7 (n=2..6), q=8 (n=2..7), q=9 (n=2..8), q=10,11,12 (n=2..5)
over all non-concentrated profiles.  Records lb and whether lb>H-1."""
import sys, os, json, gzip, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model
from exact_dual_helper import solve_float, try_dual
from h_farey import farey_sequence, H_cell

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def profiles(q, n):
    res = []
    def rec(i, rem, cur):
        if i == q - 2:
            res.append(tuple(cur + [rem])); return
        for k in range(rem + 1):
            rec(i + 1, rem - k, cur + [k])
    rec(0, n, [])
    return res

RANGES = [(7, 6), (8, 7), (9, 8), (10, 5), (11, 5), (12, 5)]

def main():
    t0 = time.time()
    out = os.path.join(HERE, 'certs', 'q7_12_partial_certs.jsonl.gz')
    recs = []; exceptions = []; bad = []
    Hcache = {}
    done = 0
    tmp = out + '.tmp'
    with gzip.open(tmp, 'wt') as f:
        for q, nmax in RANGES:
            for n in range(2, nmax + 1):
                if (q, n) not in Hcache:
                    Hcache[(q, n)] = H_cell(q, n)[0]
                H = Hcache[(q, n)]
                thr = F(H) - 1
                for p in profiles(q, n):
                    if p[0] < 1: continue
                    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
                    if Lp < 1: continue
                    m = model(p, q, cellfree=True)
                    v, marg = solve_float(m)
                    y, lb = try_dual(m, marg)
                    done += 1
                    if y is None:
                        bad.append((q, n, p, v)); print("BAD", q, n, p, v, flush=True); continue
                    proved = (lb > thr)
                    rec = {"q": q, "n": n, "p": list(p), "Lp": Lp, "H": H,
                           "y": y, "lb": [lb.numerator, lb.denominator],
                           "proved_H": bool(proved)}
                    f.write(json.dumps(rec, separators=(',', ':')) + '\n')
                    if not proved:
                        exceptions.append((q, n, list(p), str(lb), H, Lp))
                print(f"finished q={q} n={n} done={done} elapsed={time.time()-t0:.1f}s", flush=True)
    os.replace(tmp, out)
    print(f"WROTE {done} records bad={len(bad)} exceptions={len(exceptions)} elapsed={time.time()-t0:.1f}s")
    for e in exceptions:
        print("  EXCEPTION", e)

if __name__ == '__main__':
    main()

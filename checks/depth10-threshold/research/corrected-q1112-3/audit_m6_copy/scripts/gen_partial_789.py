#!/usr/bin/env python3
"""Exact rational dual certificates for C_T(p) at q=7 (n=2..6),
q=8 (n=2..5), q=9 (n=2..4) over all non-concentrated profiles.
A profile is proved to satisfy W0-rho >= H(q,n) whenever the certified
rational bound lb > H(q,n)-1 (since W0-rho is an integer)."""
import sys, os, json, gzip, time
from fractions import Fraction as F
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model
from exact_dual_helper import solve_float, try_dual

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

def H_exact(q, n):
    # exact Farey minimum using script h_farey
    from h_farey import farey_sequence, H_cell
    return H_cell(q, n)[0]

def main():
    t0 = time.time()
    out = os.path.join(HERE, 'certs', 'q789_partial_certs.jsonl.gz')
    recs = []; exceptions = []; bad = []
    for q, nmax in [(7, 6), (8, 5), (9, 4)]:
        for n in range(2, nmax + 1):
            H = H_exact(q, n)
            thr = F(H) - 1
            for p in profiles(q, n):
                if p[0] < 1: continue
                Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
                if Lp < 1: continue
                m = model(p, q, cellfree=True)
                v, marg = solve_float(m)
                y, lb = try_dual(m, marg)
                if y is None:
                    bad.append((q, n, p, v)); print("BAD", q, n, p, v, flush=True); continue
                proved = (lb > thr)
                rec = {"q": q, "n": n, "p": list(p), "Lp": Lp, "H": H,
                       "y": y, "lb": [lb.numerator, lb.denominator],
                       "proved_H": bool(proved)}
                recs.append(rec)
                if not proved:
                    exceptions.append((q, n, p, str(lb), Lp))
    with gzip.open(out, 'wt') as f:
        for r in recs:
            f.write(json.dumps(r, separators=(',', ':')) + '\n')
    print(f"WROTE {len(recs)} records bad={len(bad)} exceptions={len(exceptions)} elapsed={time.time()-t0:.1f}s")
    for e in exceptions:
        print("  EXCEPTION", e)

if __name__ == '__main__':
    main()

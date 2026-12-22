#!/usr/bin/env python3
"""Generate exact rational dual certificates proving C_T(p) >= H(q,n) for
all non-concentrated profiles p at q in {4,5,6}, 2 <= n <= q-1.
Float HiGHS/scipy is only an oracle to propose duals; every dual is checked
exactly in fractions.Fraction before being written."""
import sys, os, json, gzip, time
from fractions import Fraction as F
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

def Bval(q, n):
    from math import comb
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def main():
    t0 = time.time()
    out = os.path.join(HERE, 'certs', 'q456_certs.jsonl.gz')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    recs = []
    bad = []
    for q in (4, 5, 6):
        for n in range(2, q):
            H = Bval(q, n) - n * (n - 1)
            for p in profiles(q, n):
                if p[0] < 1:
                    continue
                Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
                if Lp < 1:
                    continue
                m = model(p, q, cellfree=True)
                v, marg = solve_float(m)
                y, lb = try_dual(m, marg, target=F(H))
                if y is None:
                    bad.append((q, n, p, v))
                    print("BAD", q, n, p, v, flush=True)
                    continue
                recs.append({"q": q, "n": n, "p": list(p), "Lp": Lp, "H": H,
                             "y": y, "lb": [lb.numerator, lb.denominator]})
    with gzip.open(out, 'wt') as f:
        for r in recs:
            f.write(json.dumps(r, separators=(',', ':')) + '\n')
    print(f"WROTE {len(recs)} records bad={len(bad)} elapsed={time.time()-t0:.1f}s")

if __name__ == '__main__':
    main()

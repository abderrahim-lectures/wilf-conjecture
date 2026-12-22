#!/usr/bin/env python3
"""J_eff(q,n) extension for q=35..60 (margin propagation, only J'<J_min scanned).
Output: out/margin_jeff_35_60.json  {q: {n: [Jmin, Jeff, resid_before, resid_after]}}"""
import sys, json, hashlib, time
from fractions import Fraction as F
from math import comb
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import Jmin
from margin import margin_J

Q0, Q1 = 35, 60

def main():
    out = {}
    t0 = time.time()
    for q in range(Q0, Q1 + 1):
        out[str(q)] = {}
        for n in range(3, q - 1):
            Jm = Jmin(q, n)
            if Jm is None or Jm <= 2:
                continue
            unc = [Jp for Jp in range(2, Jm) if margin_J(q, n, Jp) < 0]
            if unc:
                assert unc == list(range(2, unc[-1] + 1)), (q, n, unc)
                Jeff = unc[-1] + 1
            else:
                Jeff = 2
            out[str(q)][str(n)] = [Jm, Jeff, comb(n + Jm - 3, Jm - 2) - 1,
                                   (comb(n + Jeff - 3, Jeff - 2) - 1) if Jeff > 2 else 0]
        print('q=%d  before=%d after=%d  (%.1fs)' % (
            q, sum(v[2] for v in out[str(q)].values()),
            sum(v[3] for v in out[str(q)].values()), time.time() - t0), flush=True)
    fn = 'out/margin_jeff_35_60.json'
    json.dump(out, open(fn, 'w'))
    print('SHA256', hashlib.sha256(open(fn, 'rb').read()).hexdigest(), fn)

if __name__ == '__main__':
    main()

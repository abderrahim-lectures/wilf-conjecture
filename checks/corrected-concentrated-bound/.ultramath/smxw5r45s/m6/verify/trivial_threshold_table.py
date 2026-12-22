#!/usr/bin/env python3
"""Exact trivial threshold M(q,n) = max(0, -min Boolean strong gap).

For every q=8..14, n=2..q, enumerate all Boolean activation paths and compute
min strong gap.  Then G_q = strong gap + rho >= rho - M(q,n), so the
unshifted bound is trivial whenever rho >= M(q,n).  Exact integers only.
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_boolean import iter_paths, entries, strong_gap

out = {}
for q in range(8, 15):
    paths = list(iter_paths(q))
    row = {}
    for n in range(2, q + 1):
        mn = 0
        negcount = 0
        for p in paths:
            g = strong_gap(q, n, entries(q, n, p))
            if g < 0:
                negcount += 1
                if g < mn:
                    mn = g
        row[n] = dict(npaths=len(paths), negcount=negcount, min_gap=mn, M=-mn)
    out[q] = row
    print(f"q={q} paths={len(paths)}: " + ", ".join(f"n={n}:M={row[n]['M']}" for n in range(2, q + 1)))
# Check the values quoted by d5
assert out[12][5]['M'] == 562, out[12][5]
assert out[14][4]['M'] == 412, out[14][4]
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'trivial_threshold_table.json'), 'w') as f:
    json.dump(out, f, indent=1)

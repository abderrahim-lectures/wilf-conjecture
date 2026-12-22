"""Characterise R_q < 0 configurations at q=8 (all n, m<=10): profiles, C, alpha_q."""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv
from math import comb
from collections import Counter

q0 = 8
bad = Counter(); tot = Counter(); examples = {}
for m in range(3, 11):
    for x in gen_kunz(m, q0, depth=q0):
        iv = inv(m, x)
        if iv['p'][q0-1] != 0: continue
        n = iv['n']
        C = sum(iv['alpha'][0:q0]); aq = iv['alpha'][q0]
        R = (n-1)*C - q0*aq + comb(n+q0-3, q0-1)
        tot[n] += 1
        if R < 0:
            prof = tuple(iv['p'][1:q0])
            bad[(n, C, aq, prof)] += 1
            examples.setdefault((n,C,aq,prof), (m, x, iv['rho'], iv['W0']))
print("q=8, m<=10: counts by n:", dict(tot))
print("bad (R<0) configurations (n, C, alpha_q, profile) -> count, example:")
for k, v in sorted(bad.items()):
    print("  ", k, v, examples[k][:2], "rho", examples[k][2], "W0", examples[k][3])

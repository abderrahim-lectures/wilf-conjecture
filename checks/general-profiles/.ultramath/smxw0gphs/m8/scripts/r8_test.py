"""Test the q=8 truncation defect R_8 = (n-1)C - 8*alpha_8 + C(n+5,7) for p_7=0."""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv
from math import comb
from collections import defaultdict

q0 = 8
best = defaultdict(lambda: (10**9, None))
cnt = 0
for m in range(3, 9):
    for xx in gen_kunz(m, q0, depth=q0):
        iv = inv(m, xx)
        if iv['p'][q0-1] != 0: continue
        cnt += 1
        n = iv['n']; C = sum(iv['alpha'][0:q0]); a8 = iv['alpha'][q0]
        R = (n-1)*C - q0*a8 + comb(n+q0-3, q0-1)
        if R < best[n][0]: best[n] = (R, (m, tuple(iv['p'][1:q0]), tuple(iv['alpha'])))
print("q=8, p_7=0, m<=8:", cnt, "semigroups")
for n in sorted(best): print("   n=%2d min R_8 = %6d  ex=%s" % (n, best[n][0], best[n][1]))

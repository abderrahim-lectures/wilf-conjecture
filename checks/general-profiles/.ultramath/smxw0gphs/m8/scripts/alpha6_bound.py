"""Test alpha_6 <= (n-1)A + C(n+3,5)  (and variants) for q=6, p_5=0."""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv
from math import comb
from collections import defaultdict

best = defaultdict(lambda: (-10**9, None))
bestA = defaultdict(lambda: (-10**9, None))
for m in range(3, 12):
    for xx in gen_kunz(m, 6, depth=6):
        iv = inv(m, xx)
        if iv['p'][5] != 0: continue
        n = iv['n']; a6 = iv['alpha'][6]; A = 1 + sum(iv['alpha'][1:6])
        v = a6 - (n-1)*A - comb(n+3,5)
        if v > best[n][0]: best[n] = (v, (m, tuple(iv['p'][1:6]), tuple(iv['alpha']), A, a6, iv['p'][6]))
        v2 = a6 - comb(n+3,5)
        if v2 > bestA[n][0]: bestA[n] = (v2, (m, tuple(iv['p'][1:6]), tuple(iv['alpha']), A, a6, iv['p'][6]))
print("max over S of [alpha_6 - (n-1)A - C(n+3,5)] by n:")
for n in sorted(best): print("   n=%2d max=%6d  ex=%s" % (n, best[n][0], best[n][1]))
print("max over S of [alpha_6 - C(n+3,5)] by n:")
for n in sorted(bestA): print("   n=%2d max=%6d  ex=%s" % (n, bestA[n][0], bestA[n][1]))

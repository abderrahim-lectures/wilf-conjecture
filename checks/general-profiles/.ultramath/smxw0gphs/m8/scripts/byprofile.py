import sys
sys.path.insert(0,'scripts')
from core import *
from collections import defaultdict
# For fixed (m,n), find min W0 and the profiles attaining it
best = {}
for m in range(3, 12):
    for x in gen_kunz(m, 6, depth=6):
        iv = inv(m, x)
        n = iv['n']; prof = tuple(iv['p'][1:6])
        key = (m, n)
        rec = (iv['W0'], prof, tuple(iv['alpha']), iv['rho'])
        if key not in best or rec[0] < best[key][0]:
            best[key] = rec
# summarize: for each n, list (m, minW0, profile)
from collections import defaultdict
byn = defaultdict(list)
for (m,n), rec in best.items():
    byn[n].append((m, rec[0], rec[1]))
for n in sorted(byn):
    print("n=",n)
    for m, w, prof in sorted(byn[n]):
        mark = " <-- pureP3" if prof==(1,0,n-1,0,0) else ""
        print(f"   m={m:2d} minW0={w:4d} prof={prof}{mark}")

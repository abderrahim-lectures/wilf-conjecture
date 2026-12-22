import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from collections import defaultdict

def truncate(m, iv):
    c = iv['c']; cm = c - m
    wS = [0]*m
    for a in iv['Ap']: wS[a % m] = a
    wT = [0]*m
    for r in range(m):
        if r == 0: wT[r] = 0
        elif wS[r] < cm: wT[r] = wS[r]
        else: wT[r] = cm + ((r - cm) % m)
    return wT

def inv_from_apery(m, w):
    return inv(m, tuple((w[r]-r)//m for r in range(1, m)))

q0 = 6
for nmin, nrep in [(2, 12), (3, 9), (4, 8)]:
    stat = defaultdict(lambda: [0,0,10**9,None])
    for m in range(3, nrep+1):
        for xx in gen_kunz(m, q0, depth=q0):
            iv = inv(m, xx)
            if iv['p'][q0-1] != 0: continue
            n = iv['n']
            if not (nmin <= n <= nrep): continue
            wT = truncate(m, iv)
            ivT = inv_from_apery(m, wT)
            if ivT is None: continue
            need = phi(q0, n) - phi(ivT['q'], ivT['n'])
            defct = iv['W0'] - ivT['W0']
            margin = defct - need
            stat[n][0] += 1
            stat[n][2] = min(stat[n][2], margin)
            if margin < 0:
                stat[n][1] += 1
                if stat[n][3] is None: stat[n][3] = (m, xx, tuple(iv['p'][1:q0]), ivT['q'])
    print(f"m<={nrep}: n -> [count, fails, min margin, example]")
    for k in sorted(stat): print("   n=%d"%k, stat[k])

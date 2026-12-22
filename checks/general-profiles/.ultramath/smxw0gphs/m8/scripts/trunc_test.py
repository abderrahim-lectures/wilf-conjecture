"""Test conductor truncation T = (S ∩ [0,c-m)) ∪ [c-m,∞) at q=6,5.

Check whether W_0(S) - W_0(T) >= Phi_q(n(S)) - Phi_{q-1}(n(T)).
"""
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

for q0, mmax in [(6, 10), (5, 10)]:
    stats = defaultdict(lambda: [0,0,10**9])
    bad = []
    for m in range(3, mmax+1):
        for xx in gen_kunz(m, q0, depth=q0):
            iv = inv(m, xx)
            if iv['p'][q0-1] != 0: continue
            wT = truncate(m, iv)
            ivT = inv_from_apery(m, wT)
            if ivT is None: continue
            key = (ivT['q'], ivT['rho'] == iv['rho'], ivT['n'] == iv['n'])
            need = phi(q0, iv['n']) - phi(ivT['q'], ivT['n'])
            defct = iv['W0'] - ivT['W0']
            margin = defct - need
            stats[key][0] += 1
            stats[key][2] = min(stats[key][2], margin)
            if margin < 0:
                stats[key][1] += 1
                if len(bad) < 5: bad.append((m, xx, iv['n'], defct, need, tuple(iv['p'][1:q0])))
    print(f"q={q0}: (q(T), rho same, n same) -> [count, failures, min margin]")
    for k in sorted(stats): print("   ", k, stats[k])
    for b in bad: print("   bad:", b)

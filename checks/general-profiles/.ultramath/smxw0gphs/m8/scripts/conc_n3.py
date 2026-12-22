"""Concentrated profile (3,0,...,0): test strong gap W_0 - rho - Phi_q(3) and ordinary gap,
for q=8..12, small m."""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from collections import defaultdict

for q0 in range(8, 13):
    best = None; bestS = None; cnt = 0
    for m in range(3, 11):
        for x in gen_kunz(m, q0, depth=q0):
            iv = inv(m, x)
            if tuple(iv['p'][1:q0]) != (3,) + (0,)*(q0-2): continue
            cnt += 1
            g = iv['W0'] - phi(q0, 3)
            gs = g - iv['rho']
            if best is None or g < best[0]: best = (g, m, x, iv['rho'], tuple(iv['alpha']), iv['W0'])
            if bestS is None or gs < bestS[0]: bestS = (gs, m, x, iv['rho'], tuple(iv['alpha']))
    print(f"q={q0}: {cnt} concentrated n=3 semigroups (m<=10); min ordinary gap {best[0] if best else None} at rho={best[3] if best else None}; min strong gap {bestS[0] if bestS else None} at rho={bestS[3] if bestS else None}")
    if bestS: print("    strong-min example: m=", bestS[1], "x=", bestS[2], "rho=", bestS[3], "alpha=", bestS[4])

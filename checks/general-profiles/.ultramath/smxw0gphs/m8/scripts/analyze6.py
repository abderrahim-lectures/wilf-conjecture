import sys
sys.path.insert(0,'scripts')
from core import *
from collections import defaultdict

def run(mmax=13):
    rows = {}
    for m in range(3, mmax+1):
        for x in gen_kunz(m, 6, depth=6):
            iv = inv(m, x)
            key = iv['n']
            prof = tuple(iv['p'][1:6])
            e = [ (iv['p'][5] if False else 0) ]
            e = [iv['alpha'][j] - iv['p'][j] for j in range(1,6)]
            e[0] = 0  # alpha_1 = p_1-1 by definition; e_1 not used
            rec = (iv['slack'], m, prof, iv['alpha'], iv['rho'], iv['Lsize'], iv['W0'], iv['d_q'])
            if key not in rows or rec[0] < rows[key][0]:
                rows[key] = rec
    return rows

rows = run(12)
for n in sorted(rows):
    s,m,prof,alpha,rho,L,W0,dq = rows[n]
    e = [alpha[j]-prof[j-1] for j in range(2,6)]
    sigman = prof[1]+2*prof[2]+3*prof[3]+4*prof[4]
    print(f"n={n:2d} minslack={s:6d} m={m:2d} prof={prof} alpha={alpha} rho={rho} |L|={L} W0={W0} dq={dq} e={e} sigma-n={sigman}")

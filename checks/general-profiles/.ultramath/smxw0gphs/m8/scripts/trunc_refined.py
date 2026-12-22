"""Refined truncation inequality with the top-layer bonus.

T = (S cap [0,c-m)) U [c-m,inf) has q=5, n(T)=n, rho same; s := p_5(T).
By the q=5 theorem + transfer:  W_0(T) >= Phi_5(n) + s(3s+1)/2.
Exact defect: W_0(S) - W_0(T) = n*A - m + 6*p_6 - 5*s,  A = |S cap I_5| = 1+alpha_1+..+alpha_5,
m = A + alpha_6 + p_6  (alpha_6 = |X_6 \\ P|).
Hence sufficient: (n-1)A - alpha_6 + 5*p_6 + 3*s*(s-3)//2 >= -C(n+3,5).
"""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from math import comb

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

rows = []
badformula = 0
for m in range(3, 12):
    for xx in gen_kunz(m, 6, depth=6):
        iv = inv(m, xx)
        if iv['p'][5] != 0: continue
        wT = truncate(m, iv)
        ivT = inv(m, tuple((wT[r]-r)//m for r in range(1, m)))
        if ivT is None or ivT['q'] != 5 or ivT['rho'] != iv['rho'] or ivT['n'] != iv['n']:
            badformula += 1; continue
        A = 1 + sum(iv['alpha'][1:6])
        s = ivT['p'][5]
        defect = iv['W0'] - ivT['W0']
        formula = iv['n']*A - m + 6*iv['p'][6] - 5*s
        if defect != formula: badformula += 1
        lhs = (iv['n']-1)*A - iv['alpha'][6] + 5*iv['p'][6] + 3*s*(s-3)//2 + comb(iv['n']+3, 5)
        rows.append((lhs, iv['n'], m, tuple(iv['p'][1:6]), tuple(iv['alpha']), A, iv['p'][6], s, defect))
print("bad formula/truncation:", badformula, "of", len(rows))
rows.sort()
print("tightest 12 (refined LHS):")
for t in rows[:12]:
    print("  lhs %5d n=%d m=%2d prof=%s alpha=%s A=%d p6=%d s=p5(T)=%d defect=%d" % t)
by_n = {}
for t in rows:
    n = t[1]
    if n not in by_n or t[0] < by_n[n][0]: by_n[n] = t
print("min lhs by n:", {n: by_n[n][0] for n in sorted(by_n)})

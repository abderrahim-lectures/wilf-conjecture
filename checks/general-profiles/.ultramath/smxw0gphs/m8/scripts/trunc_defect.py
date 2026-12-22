"""Exact defect formula for conductor truncation at q=6, p_5=0:
   T = (S cap [0,c-m)) U [c-m,inf),  q(T)=5, same m,c?  (c(T)=c-m), same rho, n.
   Claim: W_0(S) - W_0(T) = n*A - m + 6*p_6 = (n-1)*A - alpha_6 + 5*p_6,
   A = |S cap I_5| = 1 + alpha_1 + ... + alpha_5.
Check formula and print tight cases.
"""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi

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

rows = []
badformula = 0
for m in range(3, 13):
    for xx in gen_kunz(m, 6, depth=6):
        iv = inv(m, xx)
        if iv['p'][5] != 0: continue
        wT = truncate(m, iv)
        ivT = inv_from_apery(m, wT)
        if ivT is None: continue
        A = 1 + sum(iv['alpha'][1:6])
        assert A == iv['Lsize'] - (5 + 4*iv['alpha'][1] + 3*iv['alpha'][2] + 2*iv['alpha'][3] + iv['alpha'][4])
        defect = iv['W0'] - ivT['W0']
        formula = iv['n']*A - m + 6*iv['p'][6]
        if defect != formula:
            badformula += 1
            if badformula < 4: print("FORMULA MISMATCH", m, xx, defect, formula)
        need = phi(6, iv['n']) - phi(5, ivT['n'])
        rows.append((defect - need, iv['n'], m, tuple(iv['p'][1:6]), tuple(iv['alpha']), A, iv['p'][6], defect, need))
print("formula mismatches:", badformula, "of", len(rows))
rows.sort()
print("tightest 15:")
for t in rows[:15]:
    print("  margin %4d n=%d m=%2d prof=%s alpha=%s A=%d p6=%d defect=%d need=%d" % t)
# restricted to n>=4
r4 = [t for t in rows if t[1] >= 4]
r4.sort()
print("tightest 10 with n>=4:")
for t in r4[:10]:
    print("  margin %4d n=%d m=%2d prof=%s alpha=%s A=%d p6=%d defect=%d need=%d" % t)

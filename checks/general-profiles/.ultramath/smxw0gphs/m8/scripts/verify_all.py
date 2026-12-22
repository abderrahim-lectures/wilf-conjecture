"""Exact verification of the identities and sub-case theorems (integrals only)."""
import sys, itertools
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from math import comb

def level(a, m, rho):
    return (a + rho)//m

def representations(x, B, m, rho, maxr=6):
    """all multisets (as index lists) of B (list of generators with level>=1) summing to x, size<=maxr"""
    out = []
    n = len(B)
    lv = [level(b, m, rho) for b in B]
    def rec(start, remaining, chosen, s):
        if remaining == 0:
            if len(chosen) >= 2:
                out.append((tuple(chosen), s))
            return
        if len(chosen) >= maxr: return
        for i in range(start, n):
            if B[i] <= remaining:
                rec(i, remaining - B[i], chosen + [i], s + lv[i] - 1)
    rec(0, x, [], 0)
    return out

def scan(q0, mmax):
    stats = dict(total=0, ident_ok=0, ident_bad=0, le_ok=0, le_bad=0, n1=0, n2=0, pureP3=0,
                 pureP3_bad=0, n2_bad=0, negslack=0, negW0=0, minslack=None, minW0=None)
    for m in range(3, mmax+1):
        for x in gen_kunz(m, q0, depth=q0):
            iv = inv(m, x)
            stats['total'] += 1
            q, n, rho, alpha, p = iv['q'], iv['n'], iv['rho'], iv['alpha'], iv['p']
            # --- identity ---
            sigma = sum((j-1)*p[j] for j in range(2, q))
            e = {j: alpha[j] - p[j] for j in range(2, q)}
            e[q] = alpha[q]
            rhs = rho + (q-1)*n*(n-1) - n*sigma + sum((n*(q-j) - q)*e[j] for j in range(2, q+1))
            if rhs == iv['W0']: stats['ident_ok'] += 1
            else:
                stats['ident_bad'] += 1
                print("IDENT FAIL", m, x, iv['W0'], rhs)
            if iv['slack'] < 0: stats['negslack'] += 1
            if iv['W0'] < 0: stats['negW0'] += 1
            if stats['minslack'] is None or iv['slack'] < stats['minslack']: stats['minslack'] = iv['slack']
            if stats['minW0'] is None or iv['W0'] < stats['minW0']: stats['minW0'] = iv['W0']
            # --- n=1 ---
            if n == 1:
                stats['n1'] += 1
                assert iv['Lsize'] == q and iv['d_q'] == 1 and iv['W0'] == rho, (m, x, iv)
            # --- n=2 ---
            if n == 2:
                stats['n2'] += 1
                if not (iv['W0'] >= 0): stats['n2_bad'] += 1; print("n2 FAIL", m, x, iv)
            # --- pure P3 profile (q=6): p_1=1, p_3=n-1, others 0 ---
            if q == 6 and p[1] == 1 and p[3] == n-1 and p[2] == p[4] == p[5] == 0 and n >= 1:
                stats['pureP3'] += 1
                P = iv["P"]; B = [b for b in P if b != m and level(b, m, rho) <= q-1]
                assert len(B) == n-1
                assert all(level(b, m, rho) == 3 for b in B), (m,x)
                # all decomposable Apery elements are 2-sums of B, at level 5 or 6
                dec = [a for a in iv['Ap'] if a not in set(P) and a != 0]
                for a in dec:
                    lv = level(a, m, rho)
                    assert lv in (5,6), (m,x,a,lv)
                assert alpha[5] + alpha[6] == len(dec) <= comb(n,2)
                assert alpha[2] == 0 and alpha[4] == 0 and alpha[1] == 0
                # identity specialised
                assert iv['W0'] - rho == 3*n*(n-1) + (n-6)*alpha[5] - 6*alpha[6]
                if not (iv['W0'] - rho >= n*alpha[5] and iv['W0'] >= 0): stats['pureP3_bad'] += 1
            # --- level-excess lemma (check on all decomposable Apery elements) ---
            P = iv["P"]; B = [b for b in P if b != m and level(b, m, rho) <= q-1]
            for a in iv['Ap']:
                if a == 0 or a in set(P): continue
                reps = representations(a, B, m, rho, maxr=q)
                lv = level(a, m, rho)
                if not reps:
                    stats['le_bad'] += 1; print("NO REP", m, x, a); continue
                for chosen, s in reps:
                    r = len(chosen)
                    if not (max(r, 1+s) <= lv <= 2*r - 1 + s and s <= q-1):
                        stats['le_bad'] += 1
                        print("LEVEL-EXCESS FAIL", m, x, a, lv, r, s)
                        break
                else:
                    stats['le_ok'] += 1
    return stats

for q0, mmax in [(4, 8), (5, 8), (6, 8), (7, 8)]:
    s = scan(q0, mmax)
    print(f"q={q0} m<={mmax}:", s)

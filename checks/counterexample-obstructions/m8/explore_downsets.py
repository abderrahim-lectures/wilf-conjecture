#!/usr/bin/env python3
"""Exact exploration of the combinatorial walk inequality Phi_J(M)>=1 for n=5.

J subset N^4 finite downset containing 0,e1,..,e4, residues rho(x)=sum x_i r_i mod m
injective on J.  Levels a_i>=1, weight w(x)=m*sum x_i a_i + sum x_i r_i,
kappa(x)=floor(sum_i [x_i r_i]_m / m).
Checks Phi_J(M) = sum_{x in J, w(x)<=M} (floor((M-w(x))/m) - kappa(x)) >= 1
at all critical M = w(x) >= m and M = m.
"""
import sys, itertools
from collections import defaultdict

def gen_downsets(m):
    """all downsets J in N^4 containing 0,e1..e4 with |J|<=m, as frozensets of tuples"""
    base = frozenset({(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)})
    seen = set()
    out = []
    def rec(J):
        if J in seen: return
        seen.add(J); out.append(J)
        if len(J) >= m: return
        cand = set()
        for x in J:
            for i in range(4):
                y = list(x); y[i]+=1; y=tuple(y)
                if y in J: continue
                ok = True
                for j in range(4):
                    if y[j]>0:
                        z=list(y); z[j]-=1; z=tuple(z)
                        if z not in J: ok=False; break
                if ok: cand.add(y)
        for y in sorted(cand):
            rec(J | {y})
    rec(base)
    return out

def test(m, maxlevel=2, verbose=False):
    downs = gen_downsets(m)
    rtuples = list(itertools.combinations(range(1,m),4))
    worst = (10**9, None)
    bad = []
    nJ_res = 0
    for r in rtuples:
        for J in downs:
            # injective residues
            res = set()
            ok = True
            for x in J:
                rr = sum(x[i]*r[i] for i in range(4)) % m
                if rr in res: ok=False; break
                res.add(rr)
            if not ok: continue
            nJ_res += 1
            # precompute kappa
            kap = {}
            for x in J:
                kap[x] = sum((x[i]*r[i]) % m for i in range(4)) // m
            for lv in itertools.product(range(1,maxlevel+1), repeat=4):
                w = {}
                for x in J:
                    w[x] = m*sum(x[i]*lv[i] for i in range(4)) + sum(x[i]*r[i] for i in range(4))
                crit = set([m])
                for x in J:
                    if w[x] >= m: crit.add(w[x])
                for M in sorted(crit):
                    val = 0
                    for x in J:
                        if w[x] <= M:
                            val += (M - w[x])//m - kap[x]
                    if val < worst[0]:
                        worst = (val, (m,r,tuple(lv),J,M))
                    if val < 1:
                        bad.append((m,r,tuple(lv),J,M,val))
                        if verbose:
                            print('BAD', m, r, lv, M, val, sorted(J))
                        return worst, bad, nJ_res
    return worst, bad, nJ_res

if __name__ == '__main__':
    mmax = int(sys.argv[1]) if len(sys.argv)>1 else 8
    maxlevel = int(sys.argv[2]) if len(sys.argv)>2 else 2
    for m in range(5, mmax+1):
        worst, bad, n = test(m, maxlevel)
        print(f'm={m} admissible_J_times_r={n} worst={worst[0]} bad={len(bad)}', flush=True)
        if bad:
            print('first bad:', bad[0]); break

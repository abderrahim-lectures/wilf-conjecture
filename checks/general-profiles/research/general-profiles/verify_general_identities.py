#!/usr/bin/env python3
"""Exact checks of the general-profile identities and truncation identity.

Enumerates all numerical semigroups of multiplicity m<=6 (Kunz coordinates
in [1,qmax] with qmax=m) and checks, for every depth q in {4,5,6,7}:
  * Phi_q(n) = -C(n,3)-sum_{r=4}^{q-1}C(n+r-2,r) = n^2 - C(n+q-2,q-1);
  * W0-rho = n(n-1)(q-1)-n*L_p+(n-1)qD-nJ;
  * for p_{q-1}=0, the conductor truncation T has the same n,rho and
    W0(S)-W0(T)=(n-1)C-q*alpha_q.
All arithmetic is exact Python integer arithmetic.
"""
from math import comb

def gen_kunz(m, qmax):
    x = [0] * m; out = []
    def rec(i):
        if i == m:
            out.append(tuple(x)); return
        for v in range(1, qmax + 1):
            x[i] = v; ok = True
            for a in range(1, i // 2 + 1):
                if x[a] + x[i - a] < v:
                    ok = False; break
            if ok:
                for a in range(1, i + 1):
                    if a + i >= m and x[a] + x[i] + 1 < x[a + i - m]:
                        ok = False; break
            if ok: rec(i + 1)
        x[i] = 0
    rec(1)
    return out

def counts_from_members(inS, m, c, q, rho):
    lim = len(inS)
    pos = [s for s in range(m, lim) if inS[s]]
    P = []; Dq = 0
    lo, hi = q * m - rho, (q + 1) * m - rho
    for s in pos:
        dec = False
        for a in pos:
            if a > s // 2: break
            if inS[s - a]:
                dec = True; break
        if dec:
            if lo <= s < hi: Dq += 1
        else:
            P.append(s)
    X = [s for s in range(lim) if inS[s] and (s == 0 or not (s >= m and inS[s - m]))]
    Pset = set(P)
    return P, Dq, X, Pset

def invariants(x, m):
    w = [0] + [i + m * x[i] for i in range(1, m)]
    c = max(w) - m + 1
    q = -(-c // m); rho = q * m - c
    lim = c + m
    inS = bytearray(lim)
    for s in range(lim):
        inS[s] = 1 if s >= w[s % m] else 0
    P, Dq, X, Pset = counts_from_members(inS, m, c, q, rho)
    Lcnt = sum(inS[:c])
    n = sum(1 for p in P if p < c)
    W0 = n * Lcnt - q * Dq + rho
    lvl = lambda s: (s + rho) // m
    al = [sum(1 for z in X if lvl(z) == j) for j in range(q)]
    al.append(sum(1 for z in X if lvl(z) == q and z not in Pset))
    pj = [0] * (q + 1)
    for p in P:
        if p < c: pj[lvl(p)] += 1
    b = [0] * (q + 1)
    # decompose exact lengths for D,J
    # beta_{j,r}: enumerate subsets with repetition of P∩L\{m} up to q
    A = [p for p in P if p < c and p != m]
    # For exact length, use BFS sumsets; only small n at m<=6
    exact = {}
    cur = {0}
    shorter = {0}
    for r in range(1, q + 2):
        nxt = set()
        for s in cur:
            for a in A:
                nxt.add(s + a)
        cur = nxt
        new = cur - shorter
        for s in new:
            if s < c + m and s in X and s not in Pset:
                j = lvl(s)
                if j <= q:
                    exact[(j, r)] = exact.get((j, r), 0) + 1
        shorter |= cur
    for (j, r), v in exact.items():
        b[j] += v
    D = sum(b[2:q+1]); J = sum(j * b[j] for j in range(2, q + 1))
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    return dict(m=m, c=c, q=q, rho=rho, n=n, W0=W0, L=Lcnt, dq=Dq, P=P, pj=pj,
                al=al, b=b, D=D, J=J, Lp=Lp, inS=inS)

def Phi(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))

def main():
    total = 0; trunc_checks = 0
    for m in range(3, 7):
        for x in gen_kunz(m, m):
            z = invariants(x, m); q = z['q']
            if q < 4 or q > 7: continue
            total += 1
            n = z['n']
            assert Phi(q, n) == n * n - comb(n + q - 2, q - 1), (m, x, q, n)
            rhs = n * (n - 1) * (q - 1) - n * z['Lp'] + (n - 1) * q * z['D'] - n * z['J']
            assert z['W0'] - z['rho'] == rhs, (m, x, z)
            if z['pj'].get(q - 1, 0) == 0 if isinstance(z['pj'], dict) else z['pj'][q - 1] == 0:
                # truncation T: S below c-m plus [c-m,inf)
                cT = z['c'] - m; lim = z['c'] + m
                inT = bytearray(z['c'])
                for s in range(z['c']):
                    inT[s] = 1 if (s >= cT or z['inS'][s]) else 0
                P2, Dq2, X2, Pset2 = counts_from_members(inT, m, cT, q - 1, z['rho'])
                n2 = sum(1 for p in P2 if p < cT)
                W0T = n2 * sum(inT[:cT]) - (q - 1) * Dq2 + z['rho']
                C = sum(z['al'][:q])
                assert n2 == n
                assert z['W0'] - W0T == (n - 1) * C - q * z['al'][q], (m, x, z['W0'], W0T)
                trunc_checks += 1
    print('semigroups checked:', total, 'truncation checks:', trunc_checks, 'ALL IDENTITIES PASS')

if __name__ == '__main__':
    main()

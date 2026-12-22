#!/usr/bin/env python3
"""Scan depth-q Kunz vectors for minimum slack W0 - Phi_q(n), recording profile/rho."""
import sys, time
from math import comb
from collections import defaultdict
from kunz import enumerate_kunz


def fast_invariants(xs, m, q):
    """W0, Phi, slack, n, profile, rho, alpha, Lp without beta DP."""
    w = [0] + [i + m * xs[i - 1] for i in range(1, m)]
    rstar = max(i for i in range(1, m) if xs[i - 1] == q)
    rho = m - 1 - rstar
    c = q * m - rho
    # primitives
    prim = []
    for r in range(1, m):
        wr = w[r]
        dec = False
        for i in range(1, m):
            if i == r:
                continue
            wi = w[i]
            if wi < wr and wr - wi >= w[(r - i) % m]:
                dec = True
                break
        if not dec:
            prim.append(wr)
    P = [m] + prim
    Pset = set(P)
    PinL = [p for p in P if p < c]
    n = len(PinL)
    pj = [0] * (q + 1)
    for x in PinL:
        pj[(x + rho) // m] += 1
    alpha = [0] * (q + 1)
    for x in w:
        j = (x + rho) // m
        if j <= q:
            alpha[j] += 1
    pq = sum(1 for x in P if c <= x < c + m)
    dq = m - pq
    Lcnt = sum((q - i) * alpha[i] for i in range(q))  # alpha_0=1 included
    W0 = n * Lcnt - q * dq + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    return dict(m=m, c=c, q=q, rho=rho, n=n, p=tuple(pj[1:q]), alpha=tuple(alpha[:q]),
                L=Lcnt, d_q=dq, W0=W0, Phi=Phi, slack=W0 - Phi, Lp=Lp,
                Delta=W0 - Phi - rho + n * Lp, xs=xs)


def scan(q, mmax, verbose=True):
    overall = None
    best = defaultdict(lambda: None)  # profile -> best (min slack)
    tot = 0
    for m in range(2, mmax + 1):
        t0 = time.time()
        vecs = enumerate_kunz(m, q, q_exact=q)
        cnt = 0
        for xs in vecs:
            # valid_kunz check inline (fast)
            ok = True
            for i in range(1, m):
                xi = xs[i - 1]
                for j in range(i, m):
                    if i + j < m:
                        if xi + xs[j - 1] < xs[i + j - 1]:
                            ok = False
                            break
                    elif i + j > m:
                        if xi + xs[j - 1] + 1 < xs[i + j - m - 1]:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                continue
            cnt += 1
            r = fast_invariants(xs, m, q)
            key = (r['n'], r['p'])
            cur = best[key]
            if cur is None or r['slack'] < cur['slack']:
                best[key] = r
            if overall is None or r['slack'] < overall['slack']:
                overall = r
        tot += cnt
        if verbose:
            print(f"q={q} m={m}: {cnt} semigroups ({time.time()-t0:.1f}s) overall min slack={overall['slack'] if overall else None}", flush=True)
    return overall, best, tot


if __name__ == '__main__':
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    mmax = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    overall, best, tot = scan(q, mmax)
    print("TOTAL", tot)
    print("overall min slack:", overall)
    # summarize by n and profile
    byn = defaultdict(list)
    for (n, p), r in best.items():
        byn[n].append(r)
    for n in sorted(byn):
        rs = sorted(byn[n], key=lambda r: r['slack'])
        print(f"n={n}: profiles={len(rs)} min slack={rs[0]['slack']} at p={rs[0]['p']} rho={rs[0]['rho']} Delta={rs[0]['Delta']} Lp={rs[0]['Lp']} W0={rs[0]['W0']}")
        for r in rs[:3]:
            print(f"     p={r['p']} slack={r['slack']} rho={r['rho']} W0={r['W0']} Phi={r['Phi']} Delta={r['Delta']} Lp={r['Lp']} m={r['m']} c={r['c']} alpha={r['alpha']}")

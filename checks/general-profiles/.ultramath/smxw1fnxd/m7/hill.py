#!/usr/bin/env python3
"""Hill-climbing search for minimum slack over (m, rho, B) at fixed q, n, levels<=q-2."""
import random
from fastinv import fast_inv


def rand_cfg(q, n, rng, mmax, lmax):
    m = rng.randint(max(q + 1, n + 1), mmax)
    rho = rng.randint(0, m - 1)
    c = q * m - rho
    B = set()
    for _ in range(n - 1):
        u = rng.randint(1, lmax)
        s = rng.randint(0, m - 1)
        b = u * m - rho + s
        if b <= m or b >= c:
            return None
        B.add(b)
    if len(B) != n - 1:
        return None
    return (m, rho, q, tuple(sorted(B)))


def climb(q, n, seed, iters=200, mmax=120, lmax=None):
    rng = random.Random(seed)
    if lmax is None:
        lmax = q - 2
    best = None
    for restart in range(30):
        cfg = None
        while cfg is None:
            cfg = rand_cfg(q, n, rng, mmax, lmax)
        r = fast_inv(*cfg)
        if r is None:
            continue
        cur = (r['slack'], cfg, r)
        for it in range(iters):
            m, rho, _, B = cur[1]
            # mutate
            m2, rho2, B2 = m, rho, list(B)
            k = rng.randint(0, 2)
            if k == 0:
                rho2 = max(0, min(m - 1, rho + rng.randint(-2, 2)))
            elif k == 1:
                m2 = max(max(q + 1, n + 1), m + rng.randint(-3, 3))
                rho2 = min(rho2, m2 - 1)
            else:
                i = rng.randrange(len(B2))
                B2[i] = max(m2 + 1, B2[i] + rng.randint(-3, 3))
            B2 = tuple(sorted(set(B2)))
            if len(B2) != n - 1:
                continue
            c2 = q * m2 - rho2
            if any(b <= m2 or b >= c2 for b in B2):
                continue
            rr = fast_inv(m2, rho2, q, B2)
            if rr is None:
                continue
            if rr['slack'] < cur[0]:
                cur = (rr['slack'], (m2, rho2, q, B2), rr)
        if best is None or cur[0] < best[0]:
            best = cur
    return best


if __name__ == '__main__':
    import sys
    q = int(sys.argv[1]); n = int(sys.argv[2])
    for seed in range(int(sys.argv[3]) if len(sys.argv) > 3 else 3):
        b = climb(q, n, seed)
        print(f"q={q} n={n} seed={seed}: slack={b[0]} cfg={b[1]} W0={b[2]['W0']} rho={b[2]['rho']} alpha={b[2]['alpha']} Lp={sum((j-1)*0 for j in [])}", flush=True)

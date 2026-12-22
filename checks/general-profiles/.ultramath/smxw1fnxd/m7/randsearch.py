#!/usr/bin/env python3
"""Random search for minimum slack W0 - Phi_q(n) over profiles at fixed q."""
import random, sys, time
from math import comb
from fastinv import fast_inv


def sample_config(q, n, rng, mmax=200, level_bias=None):
    """Random candidate (m, rho, B) with |B| = n-1."""
    m = rng.randint(max(q + 1, n + 1), mmax)
    rho = rng.randint(0, m - 1)
    c = q * m - rho
    B = []
    for _ in range(n - 1):
        u = rng.randint(1, q - 1) if level_bias is None else level_bias(rng, q)
        s = rng.randint(0, m - 1)
        b = u * m - rho + s
        if b <= m or b >= c:
            return None
        B.append(b)
    B = tuple(sorted(set(B)))
    if len(B) != n - 1:
        return None
    return (m, rho, q, B)


def search(q, n, trials, seed=1, mmax=200, level_bias=None):
    rng = random.Random(seed)
    best = None
    valid = 0
    t0 = time.time()
    for _ in range(trials):
        cfg = sample_config(q, n, rng, mmax, level_bias)
        if cfg is None:
            continue
        r = fast_inv(*cfg)
        if r is None:
            continue
        valid += 1
        if best is None or r['slack'] < best['slack']:
            best = r
    return best, valid, time.time() - t0


if __name__ == '__main__':
    q = int(sys.argv[1]); n = int(sys.argv[2]); trials = int(sys.argv[3])
    best, valid, dt = search(q, n, trials, mmax=int(sys.argv[4]) if len(sys.argv) > 4 else 200)
    print(f"q={q} n={n} trials={trials} valid={valid} ({dt:.1f}s)")
    print("  best:", best)

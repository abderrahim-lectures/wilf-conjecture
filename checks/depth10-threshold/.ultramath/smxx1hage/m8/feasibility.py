#!/usr/bin/env python3
"""Exact feasibility test for a deficit partition lambda at depth q,
multiplicity m and rho: does there exist an assignment of the multiset
lambda (+ zeros) to residues 1..m-1 with d_{r*}=0 (r*=m-1-rho) and
Kunz inequalities k_i+k_j+eps >= k_{(i+j)%m}, k_r=b_r-d_r>=1?

Exact Python integers only.
"""
from collections import Counter

def kunz_ok(d, b, m, rstar):
    for r in range(1, m):
        if b[r] - d[r] < 1:
            return False
    if d[rstar] != 0:
        return False
    k = [0] * m
    for r in range(1, m):
        k[r] = b[r] - d[r]
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[t]:
                return False
    return True

def feasible(lam, q, m, rho):
    """Return (True, assignment dict) or (False, None)."""
    h = len(lam)
    if h > m - 1:
        return (False, None)
    rstar = m - 1 - rho
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam)
    zero_count = m - 1 - h
    if zero_count < 1:
        return (False, None)
    d = {rstar: 0}
    order = [r for r in range(1, m) if r != rstar]
    remZ = [zero_count - 1]
    rem_vals = sorted(cnt.keys(), reverse=True)

    def maxrem():
        for val in rem_vals:
            if cnt[val] > 0:
                return val
        return 0

    def partial_ok():
        assigned = list(d.keys())
        for idx, i in enumerate(assigned):
            ki = b[i] - d[i]
            if ki < 1:
                return False
            t = (2 * i) % m
            if t != 0:
                eps = 1 if 2 * i >= m else 0
                if t in d:
                    if 2 * ki + eps < b[t] - d[t]:
                        return False
                else:
                    if 2 * ki + eps < b[t] - maxrem():
                        return False
            for j in assigned[idx + 1:]:
                kj = b[j] - d[j]
                t = (i + j) % m
                if t == 0:
                    continue
                eps = 1 if i + j >= m else 0
                if t in d:
                    if ki + kj + eps < b[t] - d[t]:
                        return False
                else:
                    if ki + kj + eps < b[t] - maxrem():
                        return False
        return True

    def rec(pos):
        if pos == len(order):
            if kunz_ok(d, b, m, rstar):
                return dict(d)
            return None
        r = order[pos]
        for val in rem_vals:
            c = cnt[val]
            if c <= 0:
                continue
            if val > b[r] - 1:
                continue
            d[r] = val
            cnt[val] -= 1
            if partial_ok():
                res = rec(pos + 1)
                if res is not None:
                    return res
            cnt[val] += 1
            del d[r]
        if remZ[0] > 0:
            d[r] = 0
            remZ[0] -= 1
            if partial_ok():
                res = rec(pos + 1)
                if res is not None:
                    return res
            remZ[0] += 1
            del d[r]
        return None

    res = rec(0)
    if res is None:
        return (False, None)
    return (True, res)

def feasible_any_rho(lam, q, m, verbose=False):
    out = []
    for rho in range(0, m - 1):
        ok, wit = feasible(lam, q, m, rho)
        if ok:
            out.append((rho, wit))
            if verbose:
                print("FEASIBLE q=%d m=%d rho=%d lam=%s wit=%s" % (q, m, rho, lam, wit))
    return out

if __name__ == '__main__':
    tests = [
        (26, 20, (24, 24, 2, 2, 1, 1, 1, 1, 1)),
        (26, 20, (24, 24, 3, 2, 1, 1, 1, 1, 1)),
        (26, 20, (24, 24, 2, 2, 2, 1, 1, 1, 1)),
        (26, 20, (25, 24, 2, 2, 1, 1, 1, 1, 1)),
        (27, 20, (25, 25, 2, 2, 1, 1, 1, 1, 1)),
        (26, 20, (24, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1)),
    ]
    for q, m, lam in tests:
        print("testing q=%d m=%d lam=%s" % (q, m, lam), flush=True)
        out = feasible_any_rho(lam, q, m, verbose=True)
        print("  feasible rhos: %d" % len(out), flush=True)

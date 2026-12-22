#!/usr/bin/env python3
"""Independent exact verifier for Farkas certificates of LP infeasibility.

Re-derives the constraint matrix from the definitions (types, free level
windows, capacities, degree caps, condensed Macaulay rows) and checks each
rational dual certificate in exact Fraction arithmetic.  No floating point.
"""
import gzip, json, sys, time
from fractions import Fraction as F
from math import comb
from collections import defaultdict


def multiset_count(b, k):
    if k == 0:
        return 1
    if b <= 0:
        return 0
    return comb(b + k - 1, k)


def active_levels(b):
    return sorted(u for u, v in b.items() if v > 0)


def true_variables(q, b):
    """Return dict tau_counts_tuple -> list of admissible levels j.
    tau is a tuple of (level, multiplicity) sorted, size r>=2, levels active."""
    lv = active_levels(b)
    out = {}

    def rec(i, r, S, n1, counts):
        if i == len(lv):
            if r >= 2:
                c1 = n1 + 1 - r
                lo = max(r, S + min(0, c1), 2)
                hi = min(q, S + r - 1)
                if lo <= hi:
                    ct = tuple((u, k) for u, k in counts if k > 0)
                    out[ct] = list(range(lo, hi + 1))
            return
        u = lv[i]
        for k in range(0, q + 1):
            nS = S + u * k
            if k > 0 and nS > 2 * q:
                break
            counts.append((u, k))
            rec(i + 1, r + k, nS, n1 + (k if u == 1 else 0), counts)
            counts.pop()

    rec(0, 0, 0, 0, [])
    return out


def tau_data(q, b, tau):
    """Validate tau and return (r, S, lo, hi, cap)."""
    # tau is tuple of (u,k), k>0, sorted increasing u distinct
    if not tau:
        return None
    us = [u for u, k in tau]
    if us != sorted(set(us)):
        return None
    for u, k in tau:
        if not (isinstance(u, int) and isinstance(k, int)):
            return None
        if k <= 0 or u < 1 or u >= q:
            return None
        if b.get(u, 0) <= 0:
            return None
    r = sum(k for u, k in tau)
    if r < 2 or r > q:
        return None
    S = sum(u * k for u, k in tau)
    n1 = sum(k for u, k in tau if u == 1)
    c1 = n1 + 1 - r
    lo = max(r, S + min(0, c1), 2)
    hi = min(q, S + r - 1)
    if lo > hi:
        return None
    cap = 1
    for u, k in tau:
        cap *= multiset_count(b[u], k)
    if cap <= 0:
        return None
    return r, S, lo, hi, cap


def verify_cert(rec):
    q = rec['q']
    a = tuple(rec['alpha'])
    p = tuple(rec['p'])
    aq = rec['aq']
    if len(a) != q - 1 or len(p) != q - 1:
        return False, 'shape'
    alpha = a + (aq,)
    n = sum(p)
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    # equality RHS
    beq = []
    for j in range(2, q):
        beq.append(alpha[j - 1] - p[j - 1])
    beq.append(alpha[q - 1])
    # y
    if len(rec['y']) != q - 1:
        return False, 'y length'
    y = []
    for num, den in rec['y']:
        if den <= 0:
            return False, 'den'
        y.append(F(num, den))
    # variables
    tv = true_variables(q, b)
    # per-variable coefficient accumulators
    # Start with equality rows
    coeff = {}
    for tau, js in tv.items():
        for j in js:
            coeff[(tau, j)] = y[j - 2]  # E:j with j=2..q -> index j-2
    rhs = F(0)
    for j in range(2, q + 1):
        rhs += y[j - 2] * beq[j - 2]
    # z terms
    zlabels = rec['zlabel']
    seen = set()

    def tupleize(x):
        if isinstance(x, list):
            return tuple(tupleize(y) for y in x)
        return x

    for lab, num, den in zlabels:
        if den <= 0:
            return False, 'z den'
        z = F(num, den)
        if z < 0:
            return False, 'z negative'
        lab = tupleize(lab)
        if lab in seen:
            return False, 'duplicate label'
        seen.add(lab)
        typ = lab[0]
        if typ == 'C':
            tau = tuple((int(u), int(k)) for u, k in lab[1])
            td = tau_data(q, b, tau)
            if td is None:
                return False, ('bad tau', lab)
            r, S, lo, hi, cap = td
            if tau not in tv:
                return False, ('tau not in true vars', lab)
            # add z to variables of this type
            for j in tv[tau]:
                coeff[(tau, j)] += z
            rhs += z * cap
        elif typ == 'D':
            r = int(lab[1])
            if not (2 <= r <= q):
                return False, ('bad D', lab)
            ub = comb(n + r - 2, r)
            for tau, js in tv.items():
                rr = sum(k for u, k in tau)
                if rr == r:
                    for j in js:
                        coeff[(tau, j)] += z
            rhs += z * ub
        elif typ == 'M2':
            w = int(lab[1])
            if not (1 <= w <= q):
                return False, ('bad M2', lab)
            H1 = sum(p[j - 1] for j in range(1, min(w, q - 1) + 1)) - 1
            ub = (H1 + 1) * H1
            for tau, js in tv.items():
                rr = sum(k for u, k in tau)
                if rr == 2:
                    for j in js:
                        if j <= 2 + w - 1:
                            coeff[(tau, j)] += 2 * z
            rhs += z * ub
        elif typ == 'M':
            r = int(lab[1]); w = int(lab[2])
            if not (3 <= r <= q and 1 <= w <= q):
                return False, ('bad M', lab)
            H1 = sum(p[j - 1] for j in range(1, min(w, q - 1) + 1)) - 1
            for tau, js in tv.items():
                rr = sum(k for u, k in tau)
                if rr == r:
                    for j in js:
                        if j <= r + w - 1:
                            coeff[(tau, j)] += r * z
                if rr == r - 1:
                    for j in js:
                        if j <= (r - 1) + w - 1:
                            coeff[(tau, j)] -= (H1 + r - 1) * z
        else:
            return False, ('unknown label', lab)
    for (tau, j), c in coeff.items():
        if c < 0:
            return False, ('negative coeff', tau, j, c)
    if not (rhs < 0):
        return False, ('rhs not negative', rhs)
    return True, rhs


def main():
    fn = sys.argv[1]
    t0 = time.time()
    n = 0
    bad = 0
    for line in gzip.open(fn, 'rt'):
        line = line.strip()
        if not line:
            continue
        rec = json.loads(line)
        ok, info = verify_cert(rec)
        n += 1
        if not ok:
            bad += 1
            print('BAD', n, rec['alpha'], rec['p'], rec['aq'], info, flush=True)
            if bad > 10:
                break
        if n % 500 == 0:
            print('checked', n, 'bad', bad, 'time', round(time.time() - t0, 1), flush=True)
    print(f'DONE checked={n} bad={bad} time={time.time()-t0:.1f}s')


if __name__ == '__main__':
    main()

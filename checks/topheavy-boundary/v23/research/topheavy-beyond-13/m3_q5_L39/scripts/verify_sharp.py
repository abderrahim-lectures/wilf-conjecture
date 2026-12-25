#!/usr/bin/env python3
"""Independent exact verifier for the sharpened-window Farkas certificates.

This file deliberately does not import analytic_core.py or any generator code.
It re-derives from the definitions:
  * the sharpened level window of every type (offset lemma),
  * the type capacities c_tau,
  * the degree caps and condensed Macaulay rows,
  * the exact Fraction Farkas expression of each saved certificate.

Usage:
  python3 work/verify_sharp.py [file.jsonl.gz ...]
Without arguments verifies all data/sharp_farkas_q*_L*.jsonl.gz.
"""
import gzip
import glob
import json
import os
import sys
from fractions import Fraction as F
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
# Local copy of the accepted exact verifier (source SHA e6b23507...); only the
# input root for the LP-survivor key set is redirected to the read-only prior
# package.  All certificate arithmetic below is byte-identical to the original.
MYROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '.ultramath', 'smy1s4cae', 'm3', 'D5_q5_L39'))
DATA = os.path.join(MYROOT, 'data')


def mcount(b, k):
    if k == 0:
        return 1
    if b <= 0:
        return 0
    return comb(b + k - 1, k)


def sharp_window(q, counts, m, rho):
    r = sum(k for _, k in counts)
    if r < 2:
        return None
    S = sum(u * k for u, k in counts)
    n1 = sum(k for u, k in counts if u == 1)
    rstar = m - 1 - rho
    if n1 > 0 and rstar < 2:
        return None
    Tmin = n1 - rho * (r - n1)
    tmax = rstar - 1 if rstar >= 2 else -1
    Tmax = r * tmax
    lo = max(r, S + (Tmin + rho) // m, 2)
    hi = min(q, S + (Tmax + rho) // m)
    return (lo, hi) if lo <= hi else None


def width_bound(q, counts, m, rho, j):
    r = sum(k for _, k in counts)
    if r < 2:
        return 0
    S = sum(u * k for u, k in counts)
    n1 = sum(k for u, k in counts if u == 1)
    rstar = m - 1 - rho
    if n1 > 0 and rstar < 2:
        return 0
    Tmin = n1 - rho * (r - n1)
    tmax = rstar - 1 if rstar >= 2 else -1
    Tmax = r * tmax
    loT = max(Tmin, (j - S) * m - rho)
    hiT = min(Tmax, (j - S + 1) * m - rho - 1)
    return max(0, hiT - loT + 1)


def types_and_vars(q, alpha, p, m, rho):
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    levels = sorted(u for u, v in b.items() if v > 0)
    tys = []

    def rec(i, r, S, n1, cap, counts):
        if i == len(levels):
            if 2 <= r <= q:
                ct = tuple((u, k) for u, k in counts if k > 0)
                win = sharp_window(q, ct, m, rho)
                if win is not None and cap > 0:
                    lo, hi = win
                    if lo <= hi:
                        tys.append((ct, r, S, lo, hi, cap))
            return
        u = levels[i]
        bv = b[u]
        for k in range(0, q + 1):
            nS = S + u * k
            if k > 0 and nS > 2 * q:
                break
            w = mcount(bv, k)
            counts.append((u, k))
            rec(i + 1, r + k, nS, n1 + (k if u == 1 else 0), cap * w, counts)
            counts.pop()

    rec(0, 0, 0, 0, 1, [])
    tys.sort(key=lambda x: x[0])
    type_index = {t[0]: ti for ti, t in enumerate(tys)}
    vars_ = []
    vidx = {}
    for ti, (ct, r, S, lo, hi, cap) in enumerate(tys):
        for j in range(lo, hi + 1):
            vidx[(ti, j)] = len(vars_)
            vars_.append((ti, j))
    return b, tys, type_index, vars_, vidx


def row_vector(label, q, n, pfull, tys, type_index, vars_, vidx, m, rho):
    """Return (dict var->coef, ub) for a cited row label, or raise."""
    nvars = len(vars_)
    kind = label[0]
    if kind == 'C':
        ct = tuple((int(u), int(k)) for u, k in label[1])
        if ct not in type_index:
            raise ValueError(f'invalid C type {ct}')
        ti = type_index[ct]
        _, r, S, lo, hi, cap = tys[ti]
        d = {vidx[(ti, j)]: 1 for j in range(lo, hi + 1)}
        return d, cap
    if kind == 'W':
        ct = tuple((int(u), int(k)) for u, k in label[1])
        j = int(label[2])
        if ct not in type_index:
            raise ValueError(f'invalid W type {ct}')
        ti = type_index[ct]
        _, r, S, lo, hi, cap = tys[ti]
        if not (lo <= j <= hi):
            raise ValueError(f'W level {j} outside window [{lo},{hi}]')
        w = width_bound(q, ct, m, rho, j)
        ub = w if w < cap else cap
        return {vidx[(ti, j)]: 1}, ub
    if kind == 'D':
        r = int(label[1])
        if not (2 <= r <= q):
            raise ValueError(f'invalid D r={r}')
        d = {vi: 1 for vi, (ti, j) in enumerate(vars_)
             if tys[ti][1] == r}
        return d, comb(n + r - 2, r)
    if kind == 'M2':
        w = int(label[1])
        if not (1 <= w <= q):
            raise ValueError(f'invalid M2 w={w}')
        H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            if tys[ti][1] == 2 and j <= 1 + w:
                d[vi] = 2
        return d, (H1 + 1) * H1
    if kind == 'M':
        r = int(label[1]); w = int(label[2])
        if not (3 <= r <= q and 1 <= w <= q):
            raise ValueError(f'invalid M r={r},w={w}')
        H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            rr = tys[ti][1]
            if rr == r and j <= r + w - 1:
                d[vi] = d.get(vi, 0) + r
            if rr == r - 1 and j <= r - 1 + w - 1:
                d[vi] = d.get(vi, 0) - (H1 + r - 1)
        return {k: v for k, v in d.items() if v != 0}, 0
    raise ValueError(f'unknown label {label}')


def verify_cert(rec, orig_set):
    q = rec['q']
    alpha = tuple(rec['alpha'])
    p = tuple(rec['p'])
    aq = rec['aq']; m = rec['m']; rho = rec['rho']
    key = (alpha, p, aq, m, rho)
    if key not in orig_set:
        return False, 'row not in m6 lp-surv list'
    n = sum(p)
    pfull = [0] + list(p)
    b, tys, type_index, vars_, vidx = types_and_vars(q, alpha, p, m, rho)
    N = len(vars_)
    coeff = [F(0)] * N
    # equalities j=2..q
    y = rec['y']
    if len(y) != q - 1:
        return False, 'bad y length'
    yF = [F(a, bb) for a, bb in y]
    beq = [alpha[j - 1] - p[j - 1] for j in range(2, q)] + [aq]
    for jidx in range(q - 1):
        if yF[jidx]:
            j = jidx + 2
            for vi, (ti, jj) in enumerate(vars_):
                if jj == j:
                    coeff[vi] += yF[jidx]
    rhs = sum(yF[jidx] * beq[jidx] for jidx in range(q - 1))
    for ent in rec['zlabel']:
        label = ent[0]
        num, den = ent[1], ent[2]
        z = F(num, den)
        if z < 0:
            return False, 'negative z'
        try:
            d, ub = row_vector(label, q, n, pfull, tys, type_index, vars_, vidx, m, rho)
        except Exception as e:
            return False, str(e)
        for vi, c in d.items():
            coeff[vi] += z * c
        rhs += z * ub
    for c in coeff:
        if c < 0:
            return False, 'negative coefficient'
    if not (rhs < 0):
        return False, 'rhs not negative'
    return True, str(rhs)


def load_orig_sets():
    cache = {}
    def get(q, L):
        if (q, L) not in cache:
            s = set()
            path = os.path.join(MYROOT, 'cells', f'q{q}_L{L}', f'sigs_q{q}_L{L}_lp_surv.txt')
            for ln in open(path):
                t = list(map(int, ln.split()))
                if len(t) < 2 * q + 6:
                    continue
                a = tuple(t[1:q]); ps = tuple(t[q:2 * q - 2])
                idx = 2 * q - 2
                aq = t[idx + 3]; m = t[idx + 5]; rho = t[idx + 7]
                p = (a[0] + 1,) + ps
                s.add((a, p, aq, m, rho))
            cache[(q, L)] = s
        return cache[(q, L)]
    return get


def main():
    files = sys.argv[1:]
    if not files:
        files = sorted(glob.glob(os.path.join(DATA, 'sharp_farkas_q*_L*.jsonl.gz')))
    get = load_orig_sets()
    total = bad = 0
    for f in files:
        base = os.path.basename(f)
        # extract L from filename
        tok = base.split('_')
        q = int(tok[2][1:]); L = int(tok[3][1:].split('.')[0])
        orig = get(q, L)
        n = nbad = 0
        seen = set()
        with gzip.open(f, 'rt') as fh:
            for ln in fh:
                rec = json.loads(ln)
                n += 1
                ok, info = verify_cert(rec, orig)
                if not ok:
                    nbad += 1
                    if nbad <= 5:
                        print(f'BAD {base} #{n}: {info} rec={rec}')
                key = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'],
                       rec['m'], rec['rho'])
                if key in seen:
                    nbad += 1
                    print(f'DUP {base} #{n}')
                seen.add(key)
        total += n; bad += nbad
        print(f'{base}: certs={n} bad={nbad}')
    print(f'ALL SHARP CERTS: total={total} bad={bad}')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())

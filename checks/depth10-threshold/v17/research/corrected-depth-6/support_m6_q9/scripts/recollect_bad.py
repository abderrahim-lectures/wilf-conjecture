#!/usr/bin/env python3
"""Re-run the exact CAD bad-strata collector for q=9 profile (1,2,0^6)
(1<=rho<=22, prune 22/183).  This is the exact code that produced
work/bad_q9_p2_smallrho.jsonl (copied from the accepted m5 package,
smxz9sn7u/m5/scripts/collect_bad_q9_p2.py, with local paths and a --jobs
option).  All arithmetic Python int / Fraction.
"""
import sys, os, json, time, argparse
from fractions import Fraction as F
from math import gcd
from multiprocessing import Pool

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import cad_support_exact as CAD

Q = 9
PROF = 2
TM = F(1, 3)
RHOS = list(range(1, 23))
QS = [F(r, 183) for r in RHOS]
PRUNE = F(22, 183)
TARGET = -1

setup, run_profile, cells_fn = CAD.make_cad(Q, TM)
S = setup(PROF)
CELLS = cells_fn(S)
facets = S['facets']
H = S['H']
ah = [h for h in H if h[0] != 0]
fpos = [f for f in facets if f[0] > 0]
fneg = [f for f in facets if f[0] < 0]
fzero = [f for f in facets if f[0] == 0]
l1, l2 = S['l1'], S['l2']
baseC = 42
coef = {j: 3 * (Q - j) - Q for j in range(2, Q + 1)}
cands = [(c1, c2, c1 + c2, c1 * l1 + c2 * l2)
         for (c1, c2) in S['cand'] if c1 + c2 >= 1]


def aval(h, x, y):
    A, B, C, D = h
    return F(D - B * x - C * y, A)


def eval_eta(alpha, x, y):
    M = 1
    for z in (alpha.denominator, x.denominator, y.denominator):
        M = M * z // gcd(M, z)
    A = alpha.numerator * (M // alpha.denominator)
    X = x.numerator * (M // x.denominator)
    Y = y.numerator * (M // y.denominator)
    best = {0: (0, 0)}
    for (c1, c2, r, lc) in cands:
        num = lc * M + c1 * X + c2 * Y + A
        lev = num // M
        if lev <= Q:
            res = (c1 * X + c2 * Y) % M
            cur = best.get(res)
            if cur is None or (lev, r) < cur:
                best[res] = (lev, r)
    eta = [0] * (Q + 1)
    for res, (lev, sz) in best.items():
        if res != 0 and sz >= 2 and 2 <= lev <= Q:
            eta[lev] += 1
    return eta


def proc(chunk):
    bad = []
    evals = 0
    for dim, (x, y), verts in chunk:
        if any(B * x + C * y > D for (A, B, C, D) in fzero):
            continue
        lo = None
        lo_h = None
        for h in fneg:
            v = aval(h, x, y)
            if lo is None or v > lo:
                lo = v
                lo_h = h
        hi = None
        hi_h = None
        for h in fpos:
            v = aval(h, x, y)
            if hi is None or v < hi:
                hi = v
                hi_h = h
        if lo is None or hi is None or lo > hi:
            continue
        crit = {}
        for h in ah:
            v = aval(h, x, y)
            if lo <= v <= hi:
                crit.setdefault(v, h)
        if lo == hi and lo not in crit:
            crit[lo] = lo_h or hi_h
        crit_vals = sorted(crit)
        samples = []
        if lo < hi:
            prev = lo
            prev_h = crit.get(lo, lo_h)
            for v in crit_vals:
                if v > prev:
                    samples.append(((prev + v) / 2, prev_h, False))
                samples.append((v, crit[v], True))
                prev = v
                prev_h = crit[v]
            if hi > prev:
                samples.append(((prev + hi) / 2, prev_h, False))
        else:
            samples = [(lo, hi_h, True)]
        for alpha, low_h, is_point in samples:
            vals_at = [aval(low_h, vx, vy) for (vx, vy) in verts]
            mnv = min(vals_at)
            mxv = max(vals_at)
            if mnv > PRUNE:
                continue
            hit_any = False
            for t in QS:
                if is_point:
                    hit = (mnv <= t) if mnv == mxv else (mnv < t)
                else:
                    hit = (mnv < t)
                if hit:
                    hit_any = True
                    break
            if not hit_any:
                continue
            eta = eval_eta(alpha, x, y)
            C = baseC + sum(coef[j] * eta[j] for j in range(2, Q + 1))
            evals += 1
            if C + 1 < -1:
                hits = []
                for rho, t in zip(RHOS, QS):
                    if is_point:
                        hit = (mnv <= t) if mnv == mxv else (mnv < t)
                    else:
                        hit = (mnv < t)
                    if hit and C + rho < -1:
                        hits.append(rho)
                if hits:
                    bad.append(dict(
                        dim=dim, x=[x.numerator, x.denominator],
                        y=[y.numerator, y.denominator],
                        alpha=[alpha.numerator, alpha.denominator],
                        verts=[[vx.numerator, vx.denominator, vy.numerator, vy.denominator]
                               for vx, vy in verts],
                        low_h=list(low_h), mnv=[mnv.numerator, mnv.denominator],
                        mxv=[mxv.numerator, mxv.denominator], is_point=is_point,
                        C=C, eta=eta, hits=hits))
    return bad, evals


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--out', default=os.path.join(HERE, 'work', 'bad_q9_p2_smallrho.jsonl'))
    args = ap.parse_args()
    n = len(CELLS)
    j = max(1, args.jobs)
    k = max(1, (n + j - 1) // j)
    chunks = [CELLS[i:i + k] for i in range(0, n, k)]
    t0 = time.time()
    print('prof2 cells', n, 'chunks', len(chunks), 'jobs', j, flush=True)
    if j == 1:
        res = [proc(c) for c in chunks]
    else:
        with Pool(j) as p:
            res = p.map(proc, chunks)
    bad = []
    evals = 0
    for b, e in res:
        bad.extend(b)
        evals += e
    qmin = {r: min([rec['C'] for rec in bad if r in rec['hits']] or [10**9]) for r in RHOS}
    print('DONE time', round(time.time() - t0, 1), 'evals', evals,
          'bad records', len(bad), 'qmin_bad', qmin, flush=True)
    with open(args.out, 'w') as f:
        for rec in bad:
            f.write(json.dumps(rec) + '\n')
    json.dump(dict(prof=PROF, cells=n, evals=evals, bad=len(bad),
                   elapsed=round(time.time() - t0, 1)),
              open(os.path.join(HERE, 'work', 'bad_q9_p2_summary.json'), 'w'), indent=1)

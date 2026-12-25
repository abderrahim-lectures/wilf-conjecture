#!/usr/bin/env python3
"""Randomised (deterministic seeds) construction of monomial downset
transversals for cyclic lattices: start X={0}; repeatedly add a boundary
monomial whose residue mod m is unused, until |X|=m.  Resulting X is a
downset of size m and phi is injective on X by construction.  Checks RIT
margins exactly when the greedy lower bound does not already certify >=0.
"""
import sys, os, itertools, math, random, time, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flip_search import quick_stats, exact_vm_from

HERE = os.path.dirname(os.path.abspath(__file__))

def random_transversal(a, m, rng):
    X = {(0,0,0)}; used = {0}
    boundary = set()
    for i in range(3):
        v = [0,0,0]; v[i] = 1; boundary.add(tuple(v))
    while len(X) < m:
        cand = []
        for v in boundary:
            r = sum(a[i]*v[i] for i in range(3)) % m
            if r not in used: cand.append((v, r))
        if not cand: return None
        v, r = cand[rng.randrange(len(cand))]
        X.add(v); used.add(r); boundary.remove(v)
        for i in range(3):
            w = list(v); w[i] += 1; w = tuple(w)
            if w in X: continue
            ok = True
            for k in range(3):
                if w[k] > 0:
                    p = list(w); p[k] -= 1; p = tuple(p)
                    if p not in X: ok = False; break
            if ok: boundary.add(w)
    return frozenset(X)

def run(mmin, mmax, trials):
    t = time.time(); out = []
    total_trials = total_ok = total_cand = total_bad = 0
    min_margin = None
    for m in range(mmin, mmax + 1):
        rng = random.Random(m * 101)
        slopes = [a for a in itertools.product(range(m), repeat=3)
                  if math.gcd(math.gcd(a[0], a[1]), math.gcd(a[2], m)) == 1]
        ok = 0; shapes = set(); cand = 0; bad = 0; qmin = None
        for _ in range(trials):
            a = rng.choice(slopes)
            X = random_transversal(a, m, rng)
            if X is None: continue
            ok += 1; shapes.add(X)
            st = quick_stats(X); m_, n1, D, c, greedy, data = st
            marg_g = (n1 + 1) * greedy - 2 * D
            if marg_g < 2:
                Lset, E = data if data is not None else (set(), [])
                vm = exact_vm_from(Lset, E)
                marg = (n1 + 1) * vm - 2 * D
                cand += 1
                if qmin is None or marg < qmin: qmin = marg
                if min_margin is None or marg < min_margin: min_margin = marg
                if marg < 0:
                    bad += 1; total_bad += 1
                    print('BAD', m, n1, D, c, vm, marg, sorted(X), flush=True)
        total_trials += trials; total_ok += ok; total_cand += cand
        out.append((m, trials, ok, len(shapes), cand, qmin, bad))
        print('m', m, 'ok', ok, 'shapes', len(shapes), 'cand', cand, 'qmin', qmin, flush=True)
    path = os.path.join(HERE, 'data', 'random_basis_scan_m20_120.txt')
    with open(path, 'w') as f:
        f.write('# deterministic-seed random monomial downset transversals, m=20..120, 500 trials each\n')
        f.write('# columns: m, trials, successful_builds, unique_shapes, exact_candidates, min_exact_margin, bad\n')
        for row in out:
            f.write(' '.join(str(x) for x in row) + '\n')
        f.write('# SUMMARY trials=%d successful=%d candidates=%d bad=%d min_exact_margin=%s time=%.2f\n' %
                (total_trials, total_ok, total_cand, total_bad, str(min_margin), time.time()-t))
    h = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    print('SUMMARY trials', total_trials, 'ok', total_ok, 'cand', total_cand,
          'bad', total_bad, 'min_margin', min_margin)
    print('wrote', path, 'sha256', h)

if __name__ == '__main__':
    run(20, 120, 500)

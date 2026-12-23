#!/usr/bin/env python3
"""Fast exact dual certificates for boundary support-{1,2} profiles.

For each boundary profile p=(n-p2,p2,0,...,0), n in {q-1,q}, p2>=1, we use
the *coarse four-cell partition* of alpha = rho/m in [0,1):

    {0},  (0,1/2),  {1/2},  (1/2,1).

The base LP relaxation `models_Q.base_model(p, lam, mu, op, q)` is valid for
any rational cell in [0,1] (the floor/ceil window bounds are monotone in
alpha). Using only these four cells instead of all Farey cells of order q
makes exact boundary certification ~100x faster.

Record format: one JSON object per line (JSONL), fields q,n,p,mode='cell',
lam,mu,op,y,lb compatible with research/corrected-q1112/verify_certs.py.

Checkpointing: results are appended per profile; completed profiles are
recorded in `<out>.done` (JSON list of p). Re-running resumes.
"""
import os, sys, json, time, argparse, heapq
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-general-q10/q11_q12'))
sys.path.insert(0, os.path.join(REPO, 'research/homology-resolutions-3'))
sys.path.insert(0, os.path.join(REPO, '.ultramath/smxy1oera/m5'))

import model_free as MF
import models_Q as MQ
import m1_gen_certs as G
import gen_q as Q

COARSE_CELLS = [
    (F(0), F(0), False),
    (F(0), F(1, 2), True),
    (F(1, 2), F(1, 2), False),
    (F(1, 2), F(1), True),
]
COARSE_KEYS = [(str(a), str(b), int(c)) for a, b, c in COARSE_CELLS]


def boundary_profiles(q):
    out = []
    for n in (q - 1, q):
        for p2 in range(1, n):
            out.append((n, (n - p2, p2) + (0,) * (q - 4)))
    return out



def repair_from_marginals(cm, mg, target):
    """Exact rational dual repair starting from float marginals mg (z=-y>=0).

    Maintains the set of violated coordinates in a lazy min-heap, so each of
    the greedy repair steps touches only the updated row's support.
    """
    rows = cm['rows']; N = cm['N']; M = len(rows)
    c = cm['c']; const = F(cm['const'])
    ubf = [F(u) for d, u in rows]
    zf = [max(0.0, -float(x)) for x in mg]
    posrows = [[] for _ in range(N)]
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            if a > 0:
                posrows[k].append((i, a))
    for D0 in (10**6, 10**8, 10**10, 10**12):
        zrat = [F(0)] * M
        for i, vv in enumerate(zf):
            if vv > 1e-12:
                fv = F(float(vv)).limit_denominator(D0)
                if fv > 0:
                    zrat[i] = fv
        slack = [F(x) for x in c]
        obj = F(0)
        for i, zi in enumerate(zrat):
            if zi == 0:
                continue
            obj += zi * ubf[i]
            for k, a in rows[i][0].items():
                slack[k] += zi * F(a)
        heap = [(slack[k], k) for k in range(N) if slack[k] < 0]
        heapq.heapify(heap)
        nit = 0
        ok = True
        while heap:
            val, k = heapq.heappop(heap)
            if slack[k] != val or val >= 0:
                continue
            if not posrows[k]:
                ok = False
                break
            best = None
            for i, a in posrows[k]:
                delta = (-val) / F(a)
                cost = delta * ubf[i]
                if best is None or cost < best[0]:
                    best = (cost, i, delta)
            _, i, delta = best
            zrat[i] += delta
            for kk, aa in rows[i][0].items():
                new = slack[kk] + delta * F(aa)
                slack[kk] = new
                if new < 0:
                    heapq.heappush(heap, (new, kk))
            obj += delta * ubf[i]
            nit += 1
            if nit > 20000:
                ok = False
                break
        if not ok or any(s < 0 for s in slack):
            continue
        if const - obj <= target:
            continue
        y = []
        for i, zi in enumerate(zrat):
            if zi != 0:
                f = -zi
                y.append([i, int(f.numerator), int(f.denominator)])
        try:
            lb = G.verify_cell_dual(cm, y)
        except AssertionError:
            continue
        if lb > target:
            return y, lb
    return None

def make_record(q, n, p, lam, mu, op, target, shift):
    cm = MQ.base_model(p, lam, mu, op, q)
    v, mg = MQ.solve_float(cm)
    res = None
    if mg is not None:
        if q <= 16:
            res = G.try_cell_dual(cm, mg, target)
        if res is None:
            res = repair_from_marginals(cm, mg, target)
    if res is None:
        res = Q.dual_repair_cell(cm, target)
        if res is None:
            raise RuntimeError(('no exact dual found', q, n, p, lam, mu, op))
    y, lb0 = res
    lb = lb0 + shift
    if not lb > -1:
        raise RuntimeError(('lb not > -1', q, n, p, lam, mu, op, lb))
    return dict(q=q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                op=int(op), y=y, lb=[int(lb.numerator), int(lb.denominator)])


def work_profile(task):
    q, n, p = task
    t0 = time.time()
    shift = F(MF.Phi(q, n) - MF.Bfun(q, n))
    target = F(-1) - shift
    recs = []
    for lam, mu, op in COARSE_CELLS:
        recs.append(make_record(q, n, p, lam, mu, op, target, shift))
    return q, n, p, recs, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=1)
    ap.add_argument('--progress', type=int, default=1)
    a = ap.parse_args()
    q = a.q
    profiles = boundary_profiles(q)
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    done = set()
    if os.path.exists(a.out + '.done'):
        with open(a.out + '.done') as f:
            for line in f:
                if line.strip():
                    done.add(tuple(json.loads(line)))
    todo = [(q, n, p) for (n, p) in profiles if p not in done]
    print('q=%d total_boundary=%d already_done=%d todo=%d procs=%d'
          % (q, len(profiles), len(profiles) - len(todo), len(todo), a.procs), flush=True)
    t0 = time.time()
    if a.procs > 1 and len(todo) > 1:
        from multiprocessing import Pool
        with Pool(a.procs) as pool:
            it = pool.imap_unordered(work_profile, todo)
            for k, (qq, n, p, recs, dt) in enumerate(it, 1):
                with open(a.out, 'a') as fout:
                    for r in recs:
                        fout.write(json.dumps(r, separators=(',', ':')) + '\n')
                with open(a.out + '.done', 'a') as fdone:
                    fdone.write(json.dumps(list(p)) + '\n')
                if k % a.progress == 0 or k == len(todo):
                    print('  done %d/%d n=%d p2=%d dt=%.2f elapsed=%.1f'
                          % (k, len(todo), n, p[1], dt, time.time() - t0), flush=True)
    else:
        with open(a.out, 'a') as fout, open(a.out + '.done', 'a') as fdone:
            for k, task in enumerate(todo, 1):
                qq, n, p, recs, dt = work_profile(task)
                for r in recs:
                    fout.write(json.dumps(r, separators=(',', ':')) + '\n')
                fout.flush()
                fdone.write(json.dumps(list(p)) + '\n')
                fdone.flush()
                if k % a.progress == 0 or k == len(todo):
                    print('  done %d/%d n=%d p2=%d dt=%.2f elapsed=%.1f'
                          % (k, len(todo), n, p[1], dt, time.time() - t0), flush=True)
    print('FAST_BOUNDARY_COMPLETE q=%d profiles=%d elapsed=%.1f'
          % (q, len(profiles), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()

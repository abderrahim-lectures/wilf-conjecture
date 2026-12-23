#!/usr/bin/env python3
"""Closed-form type-cap / degree-row duals for the q=28 open residual profiles.

For a profile p, the free model has:
  * one row per surviving type tau with ub cap_tau, coefficient 1 on its variables
    (all levels j in [lo_tau, hi_tau], single row-parameter r);
  * one degree row per r with ub C(n+r-2,r), coefficient 1 on all size-r vars;
  * zero-ub H rows (not used here).
Objective coefficient c_j = n*(q-j)-q decreases in j, so on a type the strongest
negative c is at j=hi_tau.  With y=-z, z>=0, feasibility on every variable is
z_tau + z_r >= d_tau := max(0, -c_{hi_tau}), and the dual objective is
-sum z_tau cap_tau - sum z_r C(n+r-2,r).
For each r the best integer z_r is at a breakpoint (0 or some d_tau); we try all
breakpoints and pick the minimum cost exactly.  Everything is exact Python int.
Every emitted record is D=1, integer y<=0 and is rechecked separately by
verify_certs.check_free.
"""
import os, sys, json, time, argparse
from math import comb
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'research', 'corrected-q1112'))
import model_free as MF

Q = 28

def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def one(p0):
    p = tuple(p0); q = Q; n = sum(p)
    cache = MF.profile_cache(p, q)
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        lo = max(r, S + min(0, c1), 2)
        hi = min(q, S + r - 1)
        if lo <= hi:
            types.append((r, cap, lo, hi))
    byr = {}
    for ti, (r, cap, lo, hi) in enumerate(types):
        c_hi = n * (q - hi) - q
        d = -c_hi if c_hi < 0 else 0
        byr.setdefault(r, []).append((ti, cap, d))
    z_type = [0] * len(types)
    z_r = {}
    cost = 0
    for r, lst in byr.items():
        Cr = comb(n + r - 2, r)
        dvals = sorted(set(d for ti, cap, d in lst if d > 0))
        best = None; best_s = 0
        for s in [0] + dvals:
            c = Cr * s + sum(cap * max(0, d - s) for ti, cap, d in lst)
            if best is None or c < best:
                best = c; best_s = s
        cost += best
        z_r[r] = best_s
        if best_s:
            for ti, cap, d in lst:
                z_type[ti] = max(0, d - best_s)
        else:
            for ti, cap, d in lst:
                z_type[ti] = d
    const = MF.Kfun(q, n) - n * cache['Lp']
    shift = Phi(q, n) - Bfun(q, n)
    LB = const - cost + shift
    # row indices: type cap rows are 0..len(types)-1; degree rows follow in
    # ascending r among those with at least one variable.
    r_order = [r for r in range(2, q + 1) if r in byr]
    r_index = {r: len(types) + i for i, r in enumerate(r_order)}
    y = []
    for ti, z in enumerate(z_type):
        if z:
            y.append([ti, -int(z)])
    for r in r_order:
        s = z_r[r]
        if s:
            y.append([r_index[r], -int(s)])
    rec = dict(q=q, n=n, p=list(p), mode='free', D=1, y=y,
               lb=[int(LB), 1], dual_kind='type_degree')
    return p, LB, cost, const, shift, len(types), y, rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--open-json', default=os.path.join(HERE, '..', '..', '..',
                    'research', 'corrected-depth-6', 'depth28',
                    'q28_open_residual_v2.json'))
    ap.add_argument('--out', default=os.path.join(HERE, 'certs', 'q28_type_dual.jsonl'))
    ap.add_argument('--progress', type=int, default=25)
    a = ap.parse_args()
    progs = [tuple(p) for p in json.load(open(a.open_json))]
    t0 = time.time()
    ok = []; fail = []; stats = {}
    with Pool(a.procs) as pool:
        for i, res in enumerate(pool.imap_unordered(one, progs, chunksize=1), 1):
            p, LB, cost, const, shift, nt, y, rec = res
            n = sum(p)
            st = stats.setdefault(n, dict(total=0, ok=0, minLB=None, maxCost=0, maxTypes=0))
            st['total'] += 1
            st['maxCost'] = max(st['maxCost'], cost)
            st['maxTypes'] = max(st['maxTypes'], nt)
            if LB > -1:
                st['ok'] += 1
                if st['minLB'] is None or LB < st['minLB']:
                    st['minLB'] = LB
                ok.append(rec)
            else:
                fail.append(dict(q=Q, n=n, p=list(p), lb=str(LB), cost=cost,
                                 const=const, shift=shift, ntypes=nt))
            if i % a.progress == 0:
                print('progress %d/%d ok=%d fail=%d stats=%s elapsed=%.1f' % (
                    i, len(progs), len(ok), len(fail), stats, time.time() - t0), flush=True)
    with open(a.out, 'w') as fo:
        for r in ok:
            fo.write(json.dumps(r, separators=(',', ':')) + '\n')
    with open(a.out.replace('.jsonl', '_fail.json'), 'w') as fo:
        json.dump(fail, fo, indent=1)
    print('DONE ok=%d fail=%d stats=%s elapsed=%.1f' % (
        len(ok), len(fail), stats, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Exact Delta=43/44 SAT sweep with FIXED fixed-point reflection-duality
clauses (m1's correction), shared unary-counter allocation gates, and the
accepted PT primitive-witness carry-form CNF. Exact integers only.
Args: --delta 43|44 --shard <jsonl> --out <jsonl> [--solver glucose42]
"""
import os, sys, json, time, argparse, resource
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
CC6 = os.path.join(ROOT, 'research', 'counterexample-construction-6')
sys.path.insert(0, os.path.join(CC6, 'lib'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath', 'smxym6ggh', 'm2'))
import scan_pq1_hits as sph, pairbound as pb, sat_realise as sr
import engine_fast as ef, engine_opt as eo, engine as eng_pt
from pysat.solvers import Solver
import gc
try:
    import ctypes
    _libc = ctypes.CDLL('libc.so.6')
except Exception:
    _libc = None

def cpu():
    r = resource.getrusage(resource.RUSAGE_SELF)
    return r.ru_utime + r.ru_stime

def reflection_affected(h, rho, q=9):
    """True iff the buggy CC6 fixed-point loop adds extra unit clauses."""
    m = h['m']
    lm = Counter({q - d: mult for d, mult in h['lam'].items()})
    lm[q] += m - 1 - h['h']
    levels = sorted(lm)
    rstar = m - 1 - rho
    for r in range(1, m):
        if r == rstar: continue
        rp = (rstar - r) % m
        if rp == 0 or rp != r: continue
        need = q if (r <= rstar and rp <= rstar) else q + 1
        eps = 1 if r > rstar else 0
        dom = [v for v in levels if 1 + eps <= v <= q]
        if not dom: continue
        mn = min(dom)
        if any(u + mn < need and 2 * u >= need for u in dom):
            return True
    return False

def add_reflection_correct(clauses, X, dom, rstar, m, q=9):
    """Sound reflection duality: l_r + l_{r'} >= need, with fixed point
    r==r' handled as the single-variable bound 2*l_r >= need (unit only
    when 2u < need)."""
    seen = set()
    for r in range(1, m):
        if r == rstar: continue
        rp = (rstar - r) % m
        if rp == 0: continue
        key = (min(r, rp), max(r, rp))
        if key in seen: continue
        seen.add(key)
        need = q if (r <= rstar and rp <= rstar) else q + 1
        if r == rp:
            for u in dom[r]:
                if 2 * u < need:
                    clauses.append([-X[(r, u)]])
        else:
            dr = dom[r]; drp = dom[rp]
            for u in dr:
                xu = -X[(r, u)]
                for v in drp:
                    if u + v < need:
                        clauses.append([xu, -X[(rp, v)]])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--delta', type=int, required=True, choices=[43, 44])
    ap.add_argument('--shard', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--solver', default='glucose42')
    args = ap.parse_args()
    delta = args.delta
    cnt, hits = sph.partition_hits(9, delta)
    if delta == 43:
        assert cnt == 14008 and len(hits) == 26460
    else:
        assert cnt == 15761 and len(hits) == 33947
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            if line.strip():
                r = json.loads(line)
                done.add((int(r['idx']), int(r['rho'])))
    tasks = [json.loads(x) for x in open(args.shard) if x.strip()]
    out = open(args.out, 'a', buffering=1)
    proc = 0; counts = Counter()
    for rec in tasks:
        idx, rho = int(rec['idx']), int(rec['rho'])
        if (idx, rho) in done: continue
        h = hits[idx]; m = int(h['m'])
        assert m == int(rec['m'])
        lm = Counter({9 - d: mult for d, mult in h['lam'].items()})
        lm[9] += m - 1 - h['h']
        allocs = [{1:0,2:a[0],3:a[1],4:a[2],5:a[3],6:a[4],7:a[5],8:a[6],9:a[7]}
                  for a in rec['allocs']]
        aff = reflection_affected(h, rho, 9)
        t0 = cpu()
        built = eng_pt.build_cnf_pt(m, 9, rho, lm, h['n'], pq=1)
        if built is None:
            status = 'E'; meta = {}
        else:
            cnf, X, dom, rstar, eps = built
            clauses = list(cnf.clauses); nv = cnf.nv
            add_reflection_correct(clauses, X, dom, rstar, m, q=9)
            sels, nv = eo.add_shared_alloc_gates(clauses, X, lm, rstar, m, allocs, nv)
            tb = cpu() - t0
            t1 = cpu()
            with Solver(name=args.solver, bootstrap_with=clauses) as s:
                sat = s.solve()
                model = s.get_model() if sat else None
            ts = cpu() - t1
            meta = dict(nvars=int(nv), nclauses=len(clauses), nallocs=len(allocs),
                        build_cpu=round(tb, 6), solve_cpu=round(ts, 6),
                        solver=args.solver, engine='pt_correct_reflection',
                        reflection='correct', bug_reflection_affected=bool(aff))
            if not sat:
                status = 'U'
            else:
                status = 'S'
                lev = sr.decode(model, X, dom, m)
                chk = sr.check_semigroup(m, 9, rho, lev)
                p = chk.get('prim_by_level', {})
                e = sum(p.values()) + 1
                ell = 9 + sum(9 - lev[r] for r in range(1, m))
                W = e * ell - (9 * m - rho)
                Hcnt = Counter(lev[r] for r in range(rstar + 1, m))
                match = any(all(Hcnt.get(v, 0) == hd.get(v, 0) for v in range(1, 10))
                            for hd in allocs)
                meta.update(check=chk, W=W, e=e, ell=ell, alloc_match=match,
                            lev=[lev[r] for r in range(m)])
                print(f'SAT delta={delta} idx={idx} rho={rho} m={m} e={e} ell={ell} W={W} match={match}', flush=True)
        outrec = dict(Delta=delta, idx=idx, rho=rho, m=m, status=status, **meta)
        out.write(json.dumps(outrec, sort_keys=True) + '\n')
        counts[status] += 1; proc += 1
        if _libc is not None:
            _libc.malloc_trim(0)
        if proc % 100 == 0:
            gc.collect()
        if proc % 50 == 0:
            print(f'shard progress {proc} counts={dict(counts)}', flush=True)
    out.close()
    print(f'SHARD DONE {args.shard} processed={proc} counts={dict(counts)}', flush=True)

if __name__ == '__main__':
    main()

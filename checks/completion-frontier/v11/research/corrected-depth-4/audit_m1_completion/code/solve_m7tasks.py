#!/usr/bin/env python3
"""Independent re-solve of the full-Kunz CNF tasks for the pending
small/middle-depth completion layers.  Rebuilds every CNF from
middle_lib.build_kunz_cnf, runs cadical, records status (unsat/empty/sat).
Exact integer arithmetic in the encoder; resumable JSONL output."""
import sys, os, json, time, subprocess, tempfile
from multiprocessing import Pool
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import middle_lib as M

LAYERS = [(6,23),(7,25),(8,31),(9,32),(13,51),(15,57),
          (6,24),(7,26),(8,32),(9,33),(13,52),(14,55),(15,58),
          (10,43),(11,46),(12,50),
          (10,42),(11,45),(12,49),(13,50),
          (6,22),(7,24),(8,30),(9,31)]

def solve_cnf(nvars, clauses, timeout):
    with tempfile.TemporaryDirectory(dir=os.path.join(HERE,'..','.scratch')) as td:
        fn = os.path.join(td, 'r.cnf')
        with open(fn, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nvars, len(clauses)))
            for cl in clauses:
                fh.write(" ".join(str(x) for x in cl) + " 0\n")
        try:
            p = subprocess.run(['cadical', '--quiet', fn], capture_output=True,
                               text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None, 'timeout'
    out = p.stdout
    if 's SATISFIABLE' in out:
        model = set()
        for line in out.splitlines():
            if line.startswith('v '):
                for tok in line.split()[1:]:
                    x = int(tok)
                    if x > 0: model.add(x)
        return model, 'sat'
    if 's UNSATISFIABLE' in out:
        return None, 'unsat'
    return None, 'error'

def one_task(args):
    q, L, lam, m, T, rho, timeout = args
    t0 = time.time()
    res = M.build_kunz_cnf(lam, q, m, rho, T)
    if res is None:
        return {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
                'status': 'empty', 'secs': 0}
    nv, clauses, var, y, dom, b = res
    model, st = solve_cnf(nv, clauses, timeout)
    rec = {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
           'status': st, 'nvars': nv, 'nclauses': len(clauses)}
    if st == 'sat':
        ok, D, W, d, dec, err = M.decode_and_check_kunz(model, var, dom, b, q, m, rho, lam, T)
        rec['sat_check_ok'] = ok; rec['D'] = D; rec['W'] = W; rec['err'] = err
        rec['d'] = {str(k): v for k, v in sorted(d.items())}
    return rec

def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default='certs/solve_residuals.jsonl')
    ap.add_argument('--layers', default='all')
    ap.add_argument('--timeout', type=int, default=300)
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--budget', type=int, default=3000)
    a = ap.parse_args()
    here = os.path.dirname(HERE)
    rfile = os.path.join(here, 'certs', 'all_residuals.json')
    data = json.load(open(rfile))
    layers = LAYERS if a.layers == 'all' else [tuple(map(int, s.split(','))) for s in a.layers.split(';')]
    tasks = []
    for (q, L) in layers:
        for r in data[f"{q},{L}"]:
            lam = tuple(r['lam']); m = r['m']; T = r['T']
            assert L == q + sum(lam)
            assert T == (m * sum(lam)) // L + 1
            for rho in range(m - 1):
                tasks.append((q, L, lam, m, T, rho, a.timeout))
    outfile = os.path.join(here, a.out) if not os.path.isabs(a.out) else a.out
    done = set()
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r = json.loads(line)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], t[2], t[3], t[4], t[5]) not in done]
    print("layers=%d tasks=%d done=%d todo=%d" % (len(layers), len(tasks), len(done), len(todo)), flush=True)
    t0 = time.time()
    statuses = Counter()
    with Pool(a.procs) as pool, open(outfile, 'a') as out:
        for i, rec in enumerate(pool.imap_unordered(one_task, todo, chunksize=1), 1):
            out.write(json.dumps(rec) + "\n")
            statuses[rec['status']] += 1
            if rec['status'] not in ('unsat', 'empty'):
                print("NON_UNSAT", rec, flush=True)
            if i % 200 == 0:
                out.flush()
                print("progress %d/%d %.1fs %s" % (i, len(todo), time.time() - t0, dict(statuses)), flush=True)
            if time.time() - t0 > a.budget:
                print("BUDGET: stopping early", flush=True)
                break
    print("DONE-ish statuses=%s elapsed=%.1fs" % (dict(statuses), time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

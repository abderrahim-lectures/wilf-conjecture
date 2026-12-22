#!/usr/bin/env python3
"""Exact Kunz-CNF verifier for residual (lam,m,T) pairs.

For each residual and every rho in [0,m-2], builds the full CNF encoding
(domain/exact multiplicities/d_{r*}=0/full Kunz inequalities/D>=T), calls
cadical, and records unsat/empty.  Any SAT model is independently decoded
and checked; a valid model with D>=T and W<0 is reported as a witness.
"""
import sys, os, json, time, subprocess, tempfile
from multiprocessing import Pool
import middle_lib as M

def solve_cnf(nvars, clauses, timeout=120):
    os.makedirs('.scratch', exist_ok=True)
    with tempfile.TemporaryDirectory(dir='.scratch') as td:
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
                    if x > 0:
                        model.add(x)
        return model, 'sat'
    if 's UNSATISFIABLE' in out:
        return None, 'unsat'
    return None, 'error'

def one_task(args):
    q, L, lam, m, T, rho, timeout = args
    lam = tuple(lam)
    t0 = time.time()
    res = M.build_kunz_cnf(lam, q, m, rho, T)
    if res is None:
        return {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
                'status': 'empty', 'secs': 0.0}
    nv, clauses, var, y, dom, b = res
    model, st = solve_cnf(nv, clauses, timeout=timeout)
    rec = {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
           'status': st, 'nvars': nv, 'nclauses': len(clauses),
           'secs': round(time.time() - t0, 3)}
    if st == 'sat':
        ok, D, W, d, dec, err = M.decode_and_check_kunz(model, var, dom, b, q, m, rho, lam, T)
        rec['sat_check_ok'] = ok
        rec['D'] = D
        rec['W'] = W
        rec['decode_error'] = err
        rec['d'] = {str(k): v for k, v in sorted(d.items())}
        rec['decomposable'] = sorted(dec) if dec else []
    return rec

def main():
    infile = sys.argv[1]
    outfile = sys.argv[2]
    timeout = int(sys.argv[3]) if len(sys.argv) > 3 else 120
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    resids = [json.loads(l) for l in open(infile) if l.strip()]
    tasks = []
    for r in resids:
        q = r['q']; L = r['L']; lam = tuple(r['lam']); m = r['m']; T = r['T']
        Delta = sum(lam)
        assert L == q + Delta
        assert T == (m * Delta) // L + 1
        for rho in range(0, m - 1):
            tasks.append((q, L, lam, m, T, rho, timeout))
    done = set()
    recs = []
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r = json.loads(line)
                recs.append(r)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], t[2], t[3], t[4], t[5]) not in done]
    print("residual_pairs=%d rho_tasks=%d done=%d todo=%d" % (
        len(resids), len(tasks), len(done), len(todo)), flush=True)
    t0 = time.time()
    with Pool(procs) as pool, open(outfile, 'a') as out:
        for i, rec in enumerate(pool.imap_unordered(one_task, todo, chunksize=1), 1):
            recs.append(rec)
            out.write(json.dumps(rec) + "\n")
            if rec['status'] not in ('unsat', 'empty'):
                print("NON_UNSAT", rec, flush=True)
            if i % 50 == 0 or i == len(todo):
                out.flush()
                print("progress %d/%d %.1fs" % (i, len(todo), time.time() - t0), flush=True)
    from collections import Counter
    c = Counter(r['status'] for r in recs)
    satvalid = [r for r in recs if r['status'] == 'sat' and r.get('sat_check_ok')
                and r.get('D', 0) >= r['T'] and r.get('W', 0) < 0]
    print("DONE records=%d statuses=%s valid_counterexample_witnesses=%d elapsed=%.1fs" % (
        len(recs), dict(c), len(satvalid), time.time() - t0), flush=True)
    for r in satvalid[:5]:
        print("WITNESS", r, flush=True)
    sys.exit(0 if all(r['status'] in ('unsat', 'empty') for r in recs) else 1)

if __name__ == '__main__':
    main()

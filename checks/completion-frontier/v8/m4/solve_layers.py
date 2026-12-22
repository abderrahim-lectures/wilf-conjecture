#!/usr/bin/env python3
"""Exact cadical verification of residual (lambda,m,rho) tasks.

Usage:
  python3 solve_layers.py OUT.jsonl [--procs P] [--timeout S] q:L q:L ...

For each layer (q,L), the residual list is recomputed by the independent
scanner in lib_indep.scan_layer and cross-checked against certs/scan_summary.json.
Every rho in [0,m-2] is built by kunz_indep.build_kunz_cnf and solved by
cadical.  Records are appended incrementally (resumable).  Any SAT model is
independently decoded and checked; a valid W<0 witness is reported.
"""
import json, os, sys, time
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_indep as LI
import kunz_indep as KI

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SCRATCH = os.path.join(ROOT, '.scratch')


def one_task(args):
    q, L, lam, m, T, rho, timeout = args
    t0 = time.time()
    built = KI.build_kunz_cnf(lam, q, m, rho, T)
    if built[0] == 'empty':
        return {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
                'status': 'empty', 'reason': built[1], 'secs': round(time.time() - t0, 4)}
    _, nvars, clauses, meta = built
    status, model = KI.solve_cnf_text(nvars, clauses, timeout=timeout, tmpbase=SCRATCH)
    rec = {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
           'status': status, 'nvars': nvars, 'nclauses': len(clauses),
           'secs': round(time.time() - t0, 4)}
    if status == 'sat':
        ok, D, W, d, err = KI.decode_and_check(model, meta, q, m, rho, lam, T)
        rec.update({'sat_check_ok': ok, 'D': D, 'W': W, 'decode_error': err,
                    'd': {str(k): v for k, v in sorted(d.items())}})
        rec['witness_valid'] = bool(ok and D is not None and D >= T and W is not None and W < 0)
    return rec


def main():
    args = sys.argv[1:]
    if len(args) < 2:
        print(__doc__)
        sys.exit(2)
    outfile = args[0]
    rest = args[1:]
    procs = 3
    timeout = 300
    layers = []
    i = 0
    while i < len(rest):
        a = rest[i]
        if a == '--procs':
            procs = int(rest[i + 1]); i += 2
        elif a == '--timeout':
            timeout = int(rest[i + 1]); i += 2
        else:
            q, L = map(int, a.split(':'))
            layers.append((q, L)); i += 1
    os.makedirs(os.path.dirname(os.path.abspath(outfile)), exist_ok=True)
    os.makedirs(SCRATCH, exist_ok=True)
    # recompute residuals for requested layers and check against saved summary
    summary_path = os.path.join(ROOT, 'certs', 'scan_summary.json')
    saved_summary = {}
    if os.path.exists(summary_path):
        for row in json.load(open(summary_path)):
            saved_summary[(row['q'], row['L'])] = row
    tasks = []
    for q, L in layers:
        s = LI.scan_layer(q, L)
        if (q, L) in saved_summary:
            row = saved_summary[(q, L)]
            for key in ('partitions', 'crude_negative_pairs', 'bmatch_kills',
                        'structural_kills', 'residual_pairs', 'rho_tasks'):
                assert s[key] == row[key], ("summary mismatch", q, L, key, s[key], row[key])
        for r in s['residuals']:
            lam = tuple(r['lam'])
            for rho in range(r['m'] - 1):
                tasks.append((q, L, lam, r['m'], r['T'], rho, timeout))
    done = set()
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r = json.loads(line)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], t[2], t[3], t[4], t[5]) not in done]
    print("layers=%d tasks=%d done=%d todo=%d procs=%d" % (
        len(layers), len(tasks), len(done), len(todo), procs), flush=True)
    t0 = time.time()
    counts = {}
    witnesses = []
    with Pool(procs) as pool, open(outfile, 'a') as out:
        for idx, rec in enumerate(pool.imap_unordered(one_task, todo, chunksize=1), 1):
            out.write(json.dumps(rec, separators=(',', ':')) + '\n')
            counts[rec['status']] = counts.get(rec['status'], 0) + 1
            if rec.get('witness_valid'):
                witnesses.append(rec)
                print("VALID COUNTEREXAMPLE WITNESS", rec, flush=True)
            if rec['status'] not in ('unsat', 'empty'):
                print("NON_UNSAT", rec, flush=True)
            if idx % 100 == 0 or idx == len(todo):
                out.flush()
                print("progress %d/%d %.1fs statuses=%s" % (
                    idx, len(todo), time.time() - t0, counts), flush=True)
    print("DONE todo=%d statuses=%s witnesses=%d elapsed=%.1fs" % (
        len(todo), counts, len(witnesses), time.time() - t0), flush=True)
    sys.exit(0 if all(k in ('unsat', 'empty') for k in counts) and not witnesses else 1)


if __name__ == '__main__':
    main()

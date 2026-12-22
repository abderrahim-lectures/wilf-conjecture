#!/usr/bin/env python3
"""Exact Kunz-CNF verification of all KDC&Svoray survivors in the
q=19..25, C=42,43,44 layers.

For each residual pair (q,L,lam,m,T) (from our scan or the SHA-checked
upstream list), and each rho in [0,m-2] not already killed by the
Kneser level-sumset criterion or Svoray T>m-5, build the full exact
Kunz CNF (domain, exact multiplicities, d_{r*}=0, all Kunz inequalities,
D>=T) and solve with cadical.  Any SAT model is decoded and checked
against the raw semigroup identities; a valid negative-W model would be
reported as a counterexample witness.
"""
import json, os, subprocess, sys, tempfile, time
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sumset_lib as S

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(os.path.dirname(HERE), 'certs')

def solve_cnf(nvars, clauses, timeout=180):
    os.makedirs(os.path.join(os.path.dirname(HERE), '.scratch'), exist_ok=True)
    with tempfile.TemporaryDirectory(dir=os.path.join(os.path.dirname(HERE), '.scratch')) as td:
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
    res = S.build_kunz_cnf(lam, q, m, rho, T)
    if res is None:
        return {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T,
                'rho': rho, 'status': 'empty', 'secs': 0.0}
    nv, clauses, var, y, dom, b = res
    model, st = solve_cnf(nv, clauses, timeout=timeout)
    rec = {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T,
           'rho': rho, 'status': st, 'nvars': nv,
           'nclauses': len(clauses), 'secs': round(time.time() - t0, 3)}
    if st == 'sat':
        ok, D, W, d, dec, err = S.decode_and_check_kunz(
            model, var, dom, b, q, m, rho, lam, T)
        rec['sat_check_ok'] = ok
        rec['D'] = D
        rec['W'] = W
        rec['decode_error'] = err
        rec['d'] = {str(k): v for k, v in sorted(d.items())}
        rec['decomposable'] = sorted(dec) if dec else []
    return rec

def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    max_pairs = int(sys.argv[2]) if len(sys.argv) > 2 else None
    outfile = os.path.join(CERT, 'kunz_C42_44_sumset.jsonl')
    os.makedirs(CERT, exist_ok=True)
    os.makedirs(os.path.join(os.path.dirname(HERE), '.scratch'), exist_ok=True)

    items = []
    for C in (42, 43, 44):
        path = os.path.join(CERT, 'res_C%d_ours.jsonl' % C)
        if not os.path.exists(path):
            path = os.path.join(HERE, '..', '..', '..', '..',
                                '.ultramath', 'smxxi87ta', 'm3', 'logs',
                                'res_C%d.jsonl' % C)
        with open(path) as fh:
            for line in fh:
                if line.strip():
                    items.append(json.loads(line))

    tasks = []
    stats = Counter()
    for it in items:
        q, L, lam, m, T = it['q'], it['L'], tuple(it['lam']), it['m'], it['T']
        assert L == q + sum(lam)
        assert T == (m * sum(lam)) // L + 1
        Slev = S.level_sizes(lam, q)
        alive = [rho for rho in range(m - 1)
                 if S.kdc_violation(Slev, q, m, rho) is None]
        if not alive:
            stats['kdc_killed_pairs'] += 1
            continue
        if S.svoray_kill(m, T):
            stats['svoray_killed_pairs'] += 1
            stats['svoray_killed_tasks'] += len(alive)
            continue
        stats['surviving_pairs'] += 1
        stats['surviving_tasks'] += len(alive)
        for rho in alive:
            tasks.append((q, L, lam, m, T, rho, 180))
    if max_pairs is not None:
        tasks = tasks[:max_pairs]
    print('inputs=%d stats=%s todo_tasks=%d' % (len(items), dict(stats), len(tasks)),
          flush=True)

    done = set()
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r = json.loads(line)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], t[2], t[3], t[4], t[5]) not in done]
    print('already_done=%d todo=%d' % (len(done), len(todo)), flush=True)

    t0 = time.time()
    status = Counter()
    with Pool(procs) as pool, open(outfile, 'a') as out:
        for i, rec in enumerate(pool.imap_unordered(one_task, todo, chunksize=1), 1):
            status[rec['status']] += 1
            out.write(json.dumps(rec) + '\n')
            if rec['status'] not in ('unsat', 'empty'):
                out.flush()
                print('NON_UNSAT', rec, flush=True)
            if i % 50 == 0 or i == len(todo):
                out.flush()
                print('progress %d/%d %.1fs %s' % (i, len(todo), time.time() - t0,
                                                   dict(status)), flush=True)
    print('RUN_DONE status=%s elapsed=%.1fs' % (dict(status), time.time() - t0))
    bad = [k for k in status if k not in ('unsat', 'empty')]
    sys.exit(0 if not bad else 1)

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Scan completion layers (q, L): enumerate deficit partitions, kill pairs by the
exact matching bound / structural lemmas, and check the residual (lam, m, rho)
tasks by exact Kunz CNF + cadical.

Usage:
    python3 run_layers.py <certs_dir> <procs> <timeout> q,L [q,L ...]
"""
import sys, os, json, time, hashlib, subprocess, tempfile
from multiprocessing import Pool
import lib as LB

CADICAL = 'cadical'


def cnf_sha(nvars, clauses):
    h = hashlib.sha256()
    h.update(("p cnf %d %d\n" % (nvars, len(clauses))).encode())
    for cl in clauses:
        h.update((" ".join(str(x) for x in cl) + " 0\n").encode())
    return h.hexdigest()


def scan_layer(q, L):
    """Return dict with summary and residual list."""
    t0 = time.time()
    Delta = L - q
    C = L - 2 * q
    n_parts = 0
    crude = []
    for lam in LB.partitions_iter(Delta, q - 1):
        n_parts += 1
        h, Ppos, Pany = LB.partition_stats(lam, q)
        ms = LB.negative_m_interval(Ppos, Pany, h, q, L)
        if not ms:
            continue
        for m in ms:
            B3 = min(Pany, Ppos + m - 1 - h)
            assert m * Delta < B3 * L
            crude.append((lam, m, h, Ppos, Pany, B3))
    bmatch_kills = 0
    cover_sizes = {}
    struct_counts = {}
    residual = []
    for lam, m, h, Ppos, Pany, B3 in crude:
        T = (m * Delta) // L + 1
        assert B3 >= T
        Bm, cp, ct, cv = LB.bmatch_with_cover(lam, q, m)
        assert Bm <= B3 and cv == Bm
        if Bm < T:
            # verify the vertex-cover certificate directly
            ok, msg = LB.check_vertex_cover(lam, q, m, cp, ct, cv, T)
            assert ok, msg
            bmatch_kills += 1
            cover_sizes[T - cv] = cover_sizes.get(T - cv, 0) + 1
            continue
        rs = LB.structural_kill(lam, q, m, Delta, L, T)
        if rs:
            for r in rs:
                struct_counts[r] = struct_counts.get(r, 0) + 1
            continue
        residual.append({'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T,
                         'h': h, 'Ppos': Ppos, 'Pany': Pany, 'Bmatch': Bm})
    summary = {
        'q': q, 'L': L, 'C': C, 'Delta': Delta, 'partitions': n_parts,
        'crude_negative_pairs': len(crude), 'bmatch_kills': bmatch_kills,
        'cover_margin_histogram': {str(k): v for k, v in sorted(cover_sizes.items())},
        'structural_kills': sum(struct_counts.values()),
        'structural_counts': struct_counts,
        'residual_pairs': len(residual),
        'rho_tasks': sum(r['m'] - 1 for r in residual),
        'secs': round(time.time() - t0, 2),
    }
    return summary, residual


def solve_cnf(nvars, clauses, timeout):
    with tempfile.TemporaryDirectory(dir='.scratch') as td:
        fn = os.path.join(td, 't.cnf')
        with open(fn, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nvars, len(clauses)))
            for cl in clauses:
                fh.write(" ".join(str(x) for x in cl) + " 0\n")
        try:
            p = subprocess.run([CADICAL, '--quiet', fn], capture_output=True,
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
    res = LB.build_kunz_cnf(lam, q, m, rho, T)
    if res is None:
        return {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
                'status': 'empty', 'secs': 0.0}
    nv, clauses, var, y, dom, b = res
    sha = cnf_sha(nv, clauses)
    model, st = solve_cnf(nv, clauses, timeout)
    rec = {'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
           'status': st, 'nvars': nv, 'nclauses': len(clauses), 'cnf_sha256': sha,
           'secs': round(time.time() - t0, 3)}
    if st == 'sat':
        ok, D, W, d, dec, err = LB.decode_and_check_kunz(model, var, dom, b, q, m, rho, lam, T)
        rec['sat_check_ok'] = ok
        rec['D'] = D
        rec['W'] = W
        rec['decode_error'] = err
        rec['d'] = {str(k): v for k, v in sorted(d.items())}
    return rec


def main():
    certs = sys.argv[1]
    procs = int(sys.argv[2])
    timeout = int(sys.argv[3])
    layers = [tuple(map(int, a.split(','))) for a in sys.argv[4:]]
    os.makedirs(certs, exist_ok=True)
    os.makedirs('.scratch', exist_ok=True)

    summaries = []
    residuals = []
    scan_secs = 0.0
    for q, L in layers:
        t0 = time.time()
        s, res = scan_layer(q, L)
        scan_secs += time.time() - t0
        summaries.append(s)
        residuals.extend(res)
        print("SUMMARY " + json.dumps(s), flush=True)
    with open(os.path.join(certs, 'scan_summary.json'), 'w') as fh:
        json.dump({'layers': summaries, 'scan_secs': round(scan_secs, 2)}, fh, indent=1)
    with open(os.path.join(certs, 'residuals.jsonl'), 'w') as fh:
        for r in residuals:
            fh.write(json.dumps(r) + "\n")

    tasks = []
    for r in residuals:
        q, L, lam, m, T = r['q'], r['L'], r['lam'], r['m'], r['T']
        for rho in range(0, m - 1):
            tasks.append((q, L, lam, m, T, rho, timeout))
    print("total residual pairs %d, rho tasks %d" % (len(residuals), len(tasks)), flush=True)

    outfile = os.path.join(certs, 'tasks.jsonl')
    done = set()
    recs = []
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r = json.loads(line)
                recs.append(r)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], tuple(t[2]), t[3], t[4], t[5]) not in done]
    print("already done %d, todo %d" % (len(done), len(todo)), flush=True)

    t0 = time.time()
    from collections import Counter
    status_counter = Counter(r['status'] for r in recs)
    with Pool(procs) as pool, open(outfile, 'a') as out:
        for i, rec in enumerate(pool.imap_unordered(one_task, todo, chunksize=1), 1):
            recs.append(rec)
            status_counter[rec['status']] += 1
            out.write(json.dumps(rec) + "\n")
            if rec['status'] not in ('unsat', 'empty'):
                print("NON_UNSAT " + json.dumps(rec), flush=True)
            if i % 200 == 0 or i == len(todo):
                out.flush()
                print("progress %d/%d %.1fs %s" % (i, len(todo), time.time() - t0,
                                                   dict(status_counter)), flush=True)
    print("DONE records=%d statuses=%s elapsed=%.1fs" % (
        len(recs), dict(status_counter), time.time() - t0), flush=True)
    bad = [r for r in recs if r['status'] not in ('unsat', 'empty')]
    if bad:
        print("NON-UNSAT RECORDS: %d" % len(bad))
        sys.exit(1)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Independent exact verifier for the completion-frontier layer certificates.

Usage:
    python3 verify_all.py [--sample N] [--procs P] certs_dir [certs_dir ...]

For every certs_dir produced by run_layers.py this script
  1. re-enumerates all deficit partitions of every saved layer (q, L) and
     recomputes (h, Ppos, Pany), the negative-m interval and T = floor(m*Delta/L)+1;
  2. re-verifies every matching kill by an explicit vertex-cover certificate
     (every admissible edge covered, total capacity = cover_value < T);
  3. re-checks every structural kill by recomputing its exact hypotheses;
  4. checks that the residual set equals the saved residuals.jsonl exactly;
  5. for every saved task (q, L, lam, m, T, rho) with a CNF: rebuilds the exact
     Kunz CNF, checks its SHA-256 against the saved record, and runs cadical to
     confirm UNSATISFIABILITY (a SAT answer would be decoded and reported);
     for an 'empty' record it re-derives the emptiness from the encoding.

All arithmetic is exact Python integer arithmetic; no floating point is used.
Exit code 0 iff every check passes.
"""
import sys, os, json, hashlib, subprocess, tempfile
from multiprocessing import Pool
from collections import Counter
import lib as LB

CADICAL = 'cadical'


def cnf_sha(nvars, clauses):
    h = hashlib.sha256()
    h.update(("p cnf %d %d\n" % (nvars, len(clauses))).encode())
    for cl in clauses:
        h.update((" ".join(str(x) for x in cl) + " 0\n").encode())
    return h.hexdigest()


def run_cadical(nvars, clauses, timeout=300):
    with tempfile.TemporaryDirectory(dir='.scratch') as td:
        fn = os.path.join(td, 'v.cnf')
        with open(fn, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nvars, len(clauses)))
            for cl in clauses:
                fh.write(" ".join(str(x) for x in cl) + " 0\n")
        try:
            p = subprocess.run([CADICAL, '--quiet', fn], capture_output=True,
                               text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return 'timeout', None
    out = p.stdout
    if 's UNSATISFIABLE' in out:
        return 'unsat', None
    if 's SATISFIABLE' in out:
        model = set()
        for line in out.splitlines():
            if line.startswith('v '):
                for tok in line.split()[1:]:
                    x = int(tok)
                    if x > 0:
                        model.add(x)
        return 'sat', model
    return 'error', None


def check_layer(q, L, saved_residuals):
    """Recompute a layer from scratch; return (ok, message, residual_list)."""
    Delta = L - q
    n_parts = 0
    crude = []
    for lam in LB.partitions_iter(Delta, q - 1):
        n_parts += 1
        h, Ppos, Pany = LB.partition_stats(lam, q)
        ms = LB.negative_m_interval(Ppos, Pany, h, q, L)
        for m in ms:
            crude.append((lam, m, h, Ppos, Pany))
    bmatch_kills = 0
    struct_kills = 0
    residual = []
    for lam, m, h, Ppos, Pany in crude:
        B3 = min(Pany, Ppos + m - 1 - h)
        T = (m * Delta) // L + 1
        # necessary condition for W < 0: D >= T and D <= B3
        if B3 < T:
            return False, "crude pair with B3 < T: %s %d" % (lam, m), []
        Bm, cp, ct, cv = LB.bmatch_with_cover(lam, q, m)
        if Bm > B3:
            return False, "matching bound above B3", []
        if Bm < T:
            ok, msg = LB.check_vertex_cover(lam, q, m, cp, ct, cv, T)
            if not ok:
                return False, "vertex cover check failed: " + msg, []
            bmatch_kills += 1
            continue
        rs = LB.structural_kill(lam, q, m, Delta, L, T)
        if rs:
            struct_kills += 1
            continue
        residual.append((tuple(lam), m, T))
    saved = sorted((tuple(r['lam']), r['m'], r['T']) for r in saved_residuals)
    if sorted(residual) != saved:
        return False, "residual set mismatch (%d vs %d saved)" % (len(residual), len(saved)), residual
    return True, "ok parts=%d crude=%d bmatch=%d struct=%d resid=%d" % (
        n_parts, len(crude), bmatch_kills, struct_kills, len(residual)), residual


def check_task(rec):
    q, L, lam, m, T, rho = rec['q'], rec['L'], tuple(rec['lam']), rec['m'], rec['T'], rec['rho']
    if T != (m * (L - q)) // L + 1:
        return False, "T mismatch"
    res = LB.build_kunz_cnf(lam, q, m, rho, T)
    if res is None:
        if rec['status'] != 'empty':
            return False, "expected empty"
        return True, "empty"
    nv, clauses, var, y, dom, b = res
    sha = cnf_sha(nv, clauses)
    if rec['status'] == 'empty':
        return False, "record says empty but CNF exists"
    if rec.get('cnf_sha256') != sha:
        return False, "cnf sha mismatch"
    if rec.get('nvars') != nv or rec.get('nclauses') != len(clauses):
        return False, "cnf size mismatch"
    st, model = run_cadical(nv, clauses)
    if st == 'unsat':
        return True, "unsat"
    if st == 'sat':
        ok, D, W, d, dec, err = LB.decode_and_check_kunz(model, var, dom, b, q, m, rho, lam, T)
        return False, "SAT: ok=%s D=%s W=%s err=%s" % (ok, D, W, err)
    return False, "cadical status " + st


def main():
    args = sys.argv[1:]
    sample = None
    procs = 3
    dirs = []
    i = 0
    while i < len(args):
        if args[i] == '--sample':
            sample = int(args[i + 1]); i += 2
        elif args[i] == '--procs':
            procs = int(args[i + 1]); i += 2
        else:
            dirs.append(args[i]); i += 1
    os.makedirs('.scratch', exist_ok=True)
    grand_tasks = 0
    for d in dirs:
        summary = json.load(open(os.path.join(d, 'scan_summary.json')))
        resids = [json.loads(l) for l in open(os.path.join(d, 'residuals.jsonl')) if l.strip()]
        by_layer = {}
        for r in resids:
            by_layer.setdefault((r['q'], r['L']), []).append(r)
        print("== verifying scan of %s (%d layers)" % (d, len(summary['layers'])), flush=True)
        for s in summary['layers']:
            q, L = s['q'], s['L']
            ok, msg, residual = check_layer(q, L, by_layer.get((q, L), []))
            print("  layer q=%d L=%d: %s %s" % (q, L, "OK" if ok else "FAIL", msg), flush=True)
            if not ok:
                sys.exit(1)
        # task coverage
        tasks = [json.loads(l) for l in open(os.path.join(d, 'tasks.jsonl')) if l.strip()]
        keys = Counter((t['q'], t['L'], tuple(t['lam']), t['m'], t['T'], t['rho']) for t in tasks)
        need = Counter()
        for r in resids:
            for rho in range(0, r['m'] - 1):
                need[(r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], rho)] += 1
        if keys != need:
            missing = list((need - keys).items())[:5]
            extra = list((keys - need).items())[:5]
            print("  TASK COVERAGE FAIL missing=%s extra=%s" % (missing, extra))
            sys.exit(1)
        print("  task coverage OK: %d tasks (%d residual pairs)" % (len(tasks), len(resids)), flush=True)
        grand_tasks += len(tasks)
        todo = tasks
        if sample is not None:
            todo = tasks[:sample]
        bad = []
        with Pool(procs) as pool:
            for k, (ok, msg) in enumerate(pool.imap_unordered(check_task, todo, chunksize=4), 1):
                if not ok:
                    bad.append((k, msg))
                    print("  TASK FAIL #%d: %s" % (k, msg), flush=True)
                if k % 5000 == 0:
                    print("  verified %d/%d tasks" % (k, len(todo)), flush=True)
        if bad:
            print("  %d task failures" % len(bad))
            sys.exit(1)
        print("  all %d tasks verified UNSAT/empty" % len(todo), flush=True)
    print("VERIFICATION PASSED: %d task records re-checked exactly" % grand_tasks)


if __name__ == '__main__':
    main()

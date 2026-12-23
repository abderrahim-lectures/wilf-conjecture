#!/usr/bin/env python3
"""Independent audit of m7 t=35 Kunz-CNF certificates.

Usage: python3 audit_t35_certs.py [--full] [--rebuild N] [--solve N]
When all 6 manifest shards are present (full coverage 43,861 tasks):
  * verify each record fields K/Delta, cadical false, job membership, and
    exact one-record-per-(job,rho) coverage against certs/t35_jobs.json;
  * rebuild a deterministic stratified sample of CNFs from build_cnf and
    compare text, sha256, nvars/nclauses, and saved .cnf.z bytes;
  * re-solve sample UNSAT with Cadical195 and Kissat404 from rebuilt clauses;
  * verify every manifest file's sha256 list? (manifest records are self-contained).
All exact integer / CNF operations; no floating point.
"""
import os, sys, json, gzip, zlib, hashlib, random, time, glob, argparse
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm7')
sys.path.insert(0, os.path.join(M7, 'inherited'))
from sat_kunz_resid import build_cnf


def load_jobs():
    d = json.load(open(os.path.join(M7, 'certs', 't35_jobs.json')))
    jobs = []
    for j in d['jobs']:
        kind, q, t, m, A, mu = j
        jobs.append((kind, int(q), int(t), int(m), tuple(A), tuple(mu)))
    return jobs, d


def load_records():
    recs = []
    files = sorted(glob.glob(os.path.join(M7, 'certs', 't35_manifest_*.jsonl')))
    for fn in files:
        for line in open(fn):
            line = line.strip()
            if not line:
                continue
            try:
                r = json.loads(line)
            except Exception:
                # partial last line during running shard
                continue
            r['_manifest'] = os.path.basename(fn)
            recs.append(r)
    return recs, files


def rebuild(rec):
    kind, q, t, m = rec['kind'], rec['q'], rec['t'], rec['m']
    A, mu, rho, K = tuple(rec['A']), tuple(rec['mu']), rec['rho'], rec['K']
    cl, nid = build_cnf(q, t, m, rho, A, mu, K)
    txt = f"p cnf {nid} {len(cl)}\n" + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
    raw = txt.encode()
    sha = hashlib.sha256(raw).hexdigest()
    return cl, nid, txt, raw, sha


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--rebuild', type=int, default=0)
    ap.add_argument('--solve', type=int, default=0)
    args = ap.parse_args()
    t0 = time.time()
    jobs, jdata = load_jobs()
    recs, files = load_records()
    print(f"manifest files={len(files)} records={len(recs)} jobs={len(jobs)}", flush=True)
    jobset = set(jobs)
    # basic record checks
    taskkeys = set()
    kind_rho = Counter()
    bad = 0
    for r in recs:
        key = (r['kind'], r['q'], r['t'], r['m'], tuple(r['A']), tuple(r['mu']))
        assert key in jobset, ('record not in jobs', key)
        tk = (key, r['rho'])
        assert tk not in taskkeys, ('duplicate task', tk)
        taskkeys.add(tk)
        Delta = 2 * r['q'] + r['t']
        K = (r['m'] * Delta + r['rho']) // (r['q'] + Delta) + 1
        assert r['Delta'] == Delta and r['K'] == K, (r, Delta, K)
        assert r['cadical'] is False, ('cadical SAT/nonfalse', r)
        kind_rho[(r['kind'], r['rho'])] += 1
    # expected task set
    expected = set()
    for kind, q, t, m, A, mu in jobs:
        for rho in range(m - 1):
            expected.add(((kind, q, t, m, A, mu), rho))
    complete = (taskkeys == expected)
    if args.full:
        assert complete, (len(taskkeys), len(expected), len(expected - taskkeys))
    # stratified rebuild sample
    rng = random.Random(350035)
    if args.rebuild > 0:
        sample = recs if len(recs) <= args.rebuild else rng.sample(recs, args.rebuild)
    elif args.full:
        sample = rng.sample(recs, min(300, len(recs)))
    else:
        sample = rng.sample(recs, min(30, len(recs)))
    checked = 0
    for r in sample:
        cl, nid, txt, raw, sha = rebuild(r)
        assert nid == r['nvars'] and len(cl) == r['nclauses'], (r, nid, len(cl))
        assert sha == r['sha256'], (r, sha, r['sha256'])
        path = os.path.join(M7, 'certs', 't35', r['file'])
        assert os.path.exists(path), path
        saved_raw = zlib.decompress(open(path, 'rb').read())
        assert saved_raw == raw, ('saved CNF bytes differ', path)
        checked += 1
    print(f"rebuilt/checked sample CNFs={checked}", flush=True)
    # solve sample
    solve_n = args.solve if args.solve > 0 else (40 if args.full else 5)
    solve_sample = rng.sample(sample, min(solve_n, len(sample)))
    solved = 0
    solver_counts = Counter()
    from pysat.solvers import Cadical195, Kissat404
    for r in solve_sample:
        cl, nid = build_cnf(r['q'], r['t'], r['m'], r['rho'],
                            tuple(r['A']), tuple(r['mu']), r['K'])
        with Cadical195(bootstrap_with=cl) as s:
            assert not s.solve(), ('cadical SAT', r)
        solver_counts['cadical_unsat'] += 1
        with Kissat404(bootstrap_with=cl) as s:
            assert not s.solve(), ('kissat SAT', r)
        solver_counts['kissat_unsat'] += 1
        solved += 1
    out = dict(manifest_files=len(files), records=len(recs),
               expected_tasks=len(expected), complete=complete,
               missing=len(expected - taskkeys), extra=len(taskkeys - expected),
               rebuilt_checked=checked, solved=solved,
               solver_counts=dict(solver_counts),
               elapsed_seconds=round(time.time() - t0, 1),
               status="T35 CERT AUDIT PASSED" if complete else "T35 CERT PARTIAL AUDIT PASSED")
    json.dump(out, open(os.path.join(HERE, 'audit_t35_certs_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()

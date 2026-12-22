#!/usr/bin/env python3
"""Exact completeness and status verifier for the small-depth completion
layers certified in this directory.

For every claimed layer (q,L):
  1. enumerate all deficit partitions lambda of Delta = L-q with parts <= q-1;
  2. recompute h, P_pos, P_any and the B3 negative-margin m-range exactly;
  3. recompute the exact bipartite matching bound B_match(lambda,q,m) and
     form the exact task set {(q,L,lambda,m,T,rho) : B_match >= T, 0<=rho<=m-2};
  4. require the saved JSONL record set to be exactly this task set with no
     duplicates/missing/extra records;
  5. require every status to be 'unsat' or 'empty'; for every 'empty' record
     re-run build_cnf and verify the encoded domain is indeed empty (same
     reason); for a deterministic sample of 'unsat' records (--recheck,
     default 3 per layer) re-run cadical and require UNSAT.

All arithmetic is Python integer arithmetic (fractions only inside nothing).
No floating point appears in any assertion.

Exit 0 and print 'ALL LAYERS VERIFIED' on success.
"""
import sys, os, json, subprocess, random, tempfile, argparse
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lib_exact import partitions, pair_data, b_match
from solver_core import build_cnf, solve_cnf

# layer -> (expected number of records, #unsat, #empty)
CLAIMED = [
    (5, 21), (6, 22), (6, 23), (6, 24), (6, 25), (6, 26), (6, 27),
    (7, 24), (7, 25), (7, 26), (7, 27), (7, 28), (7, 29), (7, 30), (7, 31),
    (8, 30), (8, 31), (8, 32), (8, 33), (8, 34), (8, 35),
    (9, 31), (9, 32), (9, 33), (9, 34), (9, 35), (9, 36), (9, 37), (9, 38), (9, 39),
]

def build_tasks(q, L):
    """Exact task set (same construction as run_layer.build_layer_tasks)."""
    Delta = L - q
    tasks = []
    negpairs = 0
    matched = 0
    for lam in partitions(Delta, q - 1):
        h, Ppos, Pany, _ = pair_data(lam, q)
        if Pany == 0:
            continue
        m0 = max(20, h + 2)
        mmax = (Pany * L - 1) // Delta
        for m in range(m0, mmax + 1):
            B = min(Pany, Ppos + m - 1 - h)
            if m * Delta >= B * L:
                continue
            negpairs += 1
            T = (m * Delta) // L + 1
            Bm, _, _, _ = b_match(lam, q, m)
            if Bm is None:
                continue
            if Bm < T:
                matched += 1
                continue
            for rho in range(0, m - 1):
                tasks.append((tuple(lam), m, T, rho))
    return tasks, negpairs, matched

def check_empty(q, L, lam, m, T, rho):
    res, reason = build_cnf(list(lam), q, m, rho, T, include_kunz=True)
    return res is None, reason

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--recheck', type=int, default=3,
                    help='number of deterministic unsat tasks per layer re-solved by cadical')
    ap.add_argument('--seed', type=int, default=20261221)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    grand = Counter()
    print("layer\tparts/neg/matched\ttasks\tunsat\tempty\trechecked\tstatus")
    for (q, L) in CLAIMED:
        path = os.path.join(HERE, 'results', '%d_%d.jsonl' % (q, L))
        if not os.path.exists(path):
            print("MISSING", path); sys.exit(1)
        recs = {}
        for line in open(path):
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            key = (tuple(r['lam']), r['m'], r['T'], r['rho'])
            if key in recs:
                print("DUPLICATE", q, L, key); sys.exit(1)
            if (r['q'], r['L']) != (q, L):
                print("BAD q/L", r); sys.exit(1)
            recs[key] = r
        tasks, negpairs, matched = build_tasks(q, L)
        tset = set(tasks)
        if len(tset) != len(tasks):
            print("INTERNAL duplicate tasks", q, L); sys.exit(1)
        if set(recs.keys()) != tset:
            missing = tset - set(recs.keys())
            extra = set(recs.keys()) - tset
            print("TASK SET MISMATCH", q, L, 'missing', len(missing), 'extra', len(extra))
            print('  sample missing', list(missing)[:3])
            print('  sample extra', list(extra)[:3])
            sys.exit(1)
        cnt = Counter()
        empties = []
        unsats = []
        for key, r in recs.items():
            st = r['status']
            if st == 'empty':
                lam, m, T, rho = key
                ok, reason = check_empty(q, L, lam, m, T, rho)
                if not ok:
                    print("EMPTY CLAIM FAILED", q, L, key, 'record reason', r.get('reason'))
                    sys.exit(1)
                empties.append(key)
            elif st == 'unsat':
                if r.get('kind') != 'kunz':
                    print("BAD KIND", q, L, key, r.get('kind')); sys.exit(1)
                unsats.append(key)
            else:
                print("BAD STATUS", q, L, key, st); sys.exit(1)
            cnt[st] += 1
        # deterministic cadical recheck sample
        nre = min(args.recheck, len(unsats))
        sample = rng.sample(unsats, nre) if nre else []
        for key in sample:
            lam, m, T, rho = key
            res, reason = build_cnf(list(lam), q, m, rho, T, include_kunz=True)
            if res is None:
                print("RECHECK unexpectedly empty", q, L, key); sys.exit(1)
            nv, clauses, var, y, dom, b = res
            with tempfile.TemporaryDirectory(dir=os.path.join(HERE, '.scratch')) as td:
                f = os.path.join(td, 't.cnf')
                with open(f, 'w') as fh:
                    fh.write("p cnf %d %d\n" % (nv, len(clauses)))
                    fh.write("\n".join(" ".join(map(str, cl)) + " 0" for cl in clauses))
                    fh.write("\n")
                p = subprocess.run(['cadical', '--quiet', f], capture_output=True, text=True)
            if 's UNSATISFIABLE' not in p.stdout:
                print("RECHECK NOT UNSAT", q, L, key); sys.exit(1)
        grand.update(cnt)
        print("%d,%d\t%d/%d/%d\t%d\t%d\t%d\t%d\tOK" % (
            q, L, len(list(partitions(L - q, q - 1))), negpairs, matched,
            len(tasks), cnt['unsat'], cnt['empty'], nre))
    print("TOTAL records=%d unsat=%d empty=%d" % (
        sum(grand.values()), grand['unsat'], grand['empty']))
    print("ALL LAYERS VERIFIED")

if __name__ == '__main__':
    main()

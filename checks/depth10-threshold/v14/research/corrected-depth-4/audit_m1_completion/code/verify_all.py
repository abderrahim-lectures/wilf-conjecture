#!/usr/bin/env python3
"""Self-contained exact verifier for the completion-layer certificates.

Claim: for every layer (q,L) listed in CLAIMED, every numerical semigroup S
with q(S)=q and |L(S)|=L satisfies W(S)>=0.

Pipeline checked here (exact Python integers; cadical only re-checks UNSAT):
  1. for each layer, scan_layer.scan(q,L) (middle_lib: exact exponent/interval
     arithmetic, exact B3 bound, exact Dinic bipartite matching bound B_match,
     proved structural kills) is re-run from source;
  2. the residual list (pairs (lam,m,T) not killed analytically) is compared
     with the stored residual list certs/all_residuals.json;
  3. the full-Kunz CNF task set {(lam,m,T,rho): rho in 0..m-2} of every
     residual is compared with the stored solver records;
  4. every record must be 'unsat' or 'empty' (no SAT witness, no timeout);
  5. a deterministic sample of tasks is re-solved from scratch with cadical.
Zero-residual layers (ZERO_LAYERS) are closed by the scan alone.
"""
import os, sys, json, subprocess, tempfile
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import middle_lib as M
import scan_layer

# Layers closed by a full-Kunz CNF certificate (residuals from the accepted scan)
CNF_LAYERS = [
 (6,22),(6,23),(6,24),(7,24),(7,25),(7,26),(8,30),(8,31),(8,32),(9,31),(9,32),(9,33),
 (10,42),(10,43),(11,45),(11,46),(12,49),(12,50),(13,50),(13,51),(13,52),(14,55),(15,57),(15,58),
 (5,22),(13,53),(13,54),(14,56),(14,57),(14,58),(15,59),(15,60),(15,61),
 (16,62),(16,63),(16,64),(17,65),(17,66),(18,69),
 (5,23),(13,55),(14,59),(15,62),(16,65),(17,67),(18,70),
 (15,63),(16,66),(17,68),(18,71),
 (12,51),(14,60), (11,47), (13,56), (10,44),
 (18,72),(17,69),(16,67),(14,61),(15,64),(18,73),(17,70),(16,68),(15,65),(14,62),
]
# Layers closed by the exact scan alone (zero residual pairs)
ZERO_LAYERS = [(14,54),(16,60),(16,61),(17,63),(17,64),(18,66),(18,67),(18,68)]

def solve_cnf(nvars, clauses, timeout=300):
    with tempfile.TemporaryDirectory(dir=os.path.join(PKG, '.scratch')) as td:
        fn = os.path.join(td, 'r.cnf')
        with open(fn, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nvars, len(clauses)))
            for cl in clauses:
                fh.write(" ".join(str(x) for x in cl) + " 0\n")
        p = subprocess.run(['cadical', '--quiet', fn], capture_output=True, text=True, timeout=timeout)
    if 's UNSATISFIABLE' in p.stdout:
        return 'unsat'
    if 's SATISFIABLE' in p.stdout:
        return 'sat'
    return 'error'

def main():
    full = '--full' in sys.argv
    sample_every = 0 if full else 997
    data = json.load(open(os.path.join(PKG, 'certs', 'all_residuals.json')))
    recs = {}
    for fn in ['solve_residuals.jsonl', 'solve_layer2.jsonl', 'solve_layer3.jsonl', 'solve_layer4.jsonl', 'solve_layer5.jsonl', 'solve_layer6.jsonl', 'solve_layer7.jsonl', 'solve_layer8.jsonl', 'solve_layer9.jsonl', 'solve_layer10.jsonl', 'solve_layer11.jsonl', 'solve_layer12.jsonl']:
        for line in open(os.path.join(PKG, 'certs', fn)):
            if line.strip():
                r = json.loads(line)
                key = (r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho'])
                assert key not in recs
                recs[key] = r
    print("stored solver records:", len(recs))
    tot_pairs = tot_tasks = 0
    summary = {}
    for (q, L) in CNF_LAYERS + ZERO_LAYERS:
        s = scan_layer.scan(q, L)
        res = [{'lam': r['lam'], 'm': r['m'], 'T': r['T']} for r in s['residuals']]
        saved = data.get(f"{q},{L}")
        assert saved is not None, ("missing saved residuals", q, L)
        keyf = lambda r: (tuple(r['lam']), r['m'], r['T'])
        assert sorted(map(keyf, res)) == sorted(map(keyf, saved)), ("residual mismatch", q, L)
        assert s['partitions'] > 0
        summary[(q, L)] = (s['partitions'], s['crude_negative_pairs'], s['bmatch_kills'],
                           s['structural_unique_kills'], s['residual_pairs'])
        if (q, L) in ZERO_LAYERS:
            assert s['residual_pairs'] == 0, ("expected zero residuals", q, L)
            continue
        want = Counter()
        for r in res:
            lam = tuple(r['lam']); m = r['m']; T = r['T']
            assert L == q + sum(lam) and T == (m * sum(lam)) // L + 1
            for rho in range(m - 1):
                want[(q, L, lam, m, T, rho)] += 1
        got = Counter()
        for key, rec in recs.items():
            if key[0] == q and key[1] == L:
                got[key] += 1
        assert got == want, ("task coverage mismatch", q, L, sum(got.values()), sum(want.values()))
        tot_pairs += len(res); tot_tasks += sum(want.values())
        for i, key in enumerate(sorted(want)):
            rec = recs[key]
            assert rec['status'] in ('unsat', 'empty'), ("non-unsat", q, L, key, rec['status'])
            if sample_every and i % sample_every == 0:
                lam = tuple(key[2]); m = key[3]; T = key[4]; rho = key[5]
                built = M.build_kunz_cnf(lam, q, m, rho, T)
                if built is None:
                    assert rec['status'] == 'empty'
                else:
                    nv, clauses, var, y, dom, b = built
                    assert rec['status'] == 'unsat'
                    assert nv == rec['nvars'] and len(clauses) == rec['nclauses']
                    assert solve_cnf(nv, clauses) == 'unsat'
    print(f"PASS: {len(CNF_LAYERS)} CNF layers ({tot_pairs} residual pairs, {tot_tasks} rho tasks, "
          f"{tot_tasks} records all unsat/empty) + {len(ZERO_LAYERS)} zero-residual layers")
    for (q, L) in sorted(CNF_LAYERS + ZERO_LAYERS):
        p, cr, bm, st, nr = summary[(q, L)]
        print(f"  q={q:2d} L={L:2d}: partitions={p} crude={cr} bmatch_kills={bm} "
              f"structural_kills={st} residuals={nr}")
    print("ALL COMPLETION-LAYER CHECKS PASSED")

if __name__ == '__main__':
    main()

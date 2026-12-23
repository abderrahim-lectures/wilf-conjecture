#!/usr/bin/env python3
"""Calibration of the independent q=9 census code on the closed layers
Delta=41 and Delta=42.

Re-runs the same from-definitions hit enumeration, bounds recomputation,
KDC/allocation classification used in verify_delta43_groundtruth.py on the
two prior closed layers, and compares:
  * partitions / hits / calls totals,
  * every saved per-hit record in certs/full_delta41.jsonl and
    certs/full_delta42.jsonl (lam, m, n, alpha_q, rho range, bound array,
    full status string with R->U for the residual calls solved UNSAT),
  * published B/K/A/U totals in certs/summary_delta41_42_43.json.

This is an audit calibration only; no prior file is modified.  Exact
integer arithmetic only.
"""
import os, sys, json, time, hashlib
from collections import Counter

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_delta43_groundtruth as vd

REPO = vd.REPO
M2 = vd.M2
OUT = vd.OUT


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def calibrate(D):
    t0 = time.time()
    res = {'delta': D, 'mismatches': [], 'timings': {}}
    part_count, hits = vd.independent_hits(9, D)
    res['timings']['hit_enumeration_s'] = round(time.time() - t0, 2)
    res['partitions'] = part_count
    res['hits'] = len(hits)
    calls = sum(h['rho'][1] - h['rho'][0] + 1 for h in hits)
    res['calls'] = calls
    print(f'Delta={D}: partitions={part_count} hits={len(hits)} calls={calls} '
          f'({res["timings"]["hit_enumeration_s"]}s)', flush=True)

    saved = json.load(open(os.path.join(M2, 'certs',
                                         'summary_delta41_42_43.json')))
    blk = saved[f'delta{D}']
    for k, v in (('partitions', part_count), ('hits', len(hits)),
                 ('calls', calls)):
        if blk.get(k) != v:
            res['mismatches'].append(['block_' + k, blk.get(k), v])

    full_path = os.path.join(M2, 'certs', f'full_delta{D}.jsonl')
    res['full_sha256'] = sha256_file(full_path)
    saved_recs = {}
    with open(full_path) as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                if r['idx'] in saved_recs:
                    res['mismatches'].append(['dup_idx', r['idx']])
                saved_recs[r['idx']] = r
    if set(saved_recs) != set(range(len(hits))):
        res['mismatches'].append(['idx_set', len(saved_recs), len(hits)])

    groups = {}
    for h in hits:
        n = [0] * 9
        for d, mu in h['lam'].items():
            n[(9 - d) - 1] += mu
        n[8] += h['alpha_q'] + 1
        nt = tuple(n)
        assert sum(nt) + 1 == h['m']
        groups[(nt, h['m'])] = nt
    print(f'  unique groups={len(groups)}', flush=True)

    t1 = time.time()
    bounds_by_group = {}
    status_by_group = {}
    for gi, (key, nt) in enumerate(groups.items()):
        n, m = key
        nlist = list(n)
        bys = vd.group_combos(nlist)
        pruned = {s: vd.pareto_maxima([c for _, c in lst])
                  for s, lst in bys.items()}
        b = vd.compute_bounds_from_combos(nlist, m, pruned)
        bounds_by_group[key] = b
        status_by_group[key] = vd.classify_group_from_combos(
            nlist, m, b, bys)
        if (gi + 1) % 3000 == 0:
            print(f'  groups bounds+status {gi + 1}/{len(groups)} '
                  f'({time.time() - t1:.1f}s)', flush=True)
    res['timings']['groups_bounds_status_s'] = round(time.time() - t1, 2)

    counts = Counter()
    rec_diffs = 0
    for idx, h in enumerate(hits):
        n = [0] * 9
        for d, mu in h['lam'].items():
            n[(9 - d) - 1] += mu
        n[8] += h['alpha_q'] + 1
        nt = tuple(n)
        key = (nt, h['m'])
        b = bounds_by_group[key]
        st_full = status_by_group[key]
        lo, hi = h['rho']
        st = st_full[lo:hi + 1].replace('R', 'U')
        counts.update(st)
        sr = saved_recs.get(idx)
        if sr is None:
            rec_diffs += 1
            continue
        lam_s = {str(k): v for k, v in h['lam'].items()}
        checks = [
            sr.get('Delta') == D,
            sr.get('lam') == lam_s,
            sr.get('m') == h['m'], sr.get('n') == h['n'],
            sr.get('alpha_q') == h['alpha_q'],
            sr.get('rho_lo') == lo, sr.get('rho_hi') == hi,
            sr.get('calls') == hi - lo + 1,
            sr.get('bound') == b,
            sr.get('status') == st,
        ]
        if not all(checks):
            rec_diffs += 1
            if len(res['mismatches']) < 20:
                res['mismatches'].append(['record_diff', idx, checks, st,
                                          sr.get('status')])
    res['record_diffs'] = rec_diffs
    res['counts'] = {'B': counts['B'], 'K': counts['K'], 'A': counts['A'],
                     'U': counts['U']}
    res['timings']['total_s'] = round(time.time() - t0, 2)
    for k in ('B', 'K', 'A', 'U'):
        if blk.get(k) != counts[k]:
            res['mismatches'].append(['block_' + k, blk.get(k), counts[k]])
    res['status'] = 'PASS' if not res['mismatches'] and rec_diffs == 0 else 'FAIL'
    print(f'Delta={D}: counts={res["counts"]} record_diffs={rec_diffs} '
          f'status={res["status"]} total={res["timings"]["total_s"]}s',
          flush=True)
    return res


def main():
    os.makedirs(OUT, exist_ok=True)
    t0 = time.time()
    out = {'layers': [], 'mismatches': []}
    for D in (41, 42):
        r = calibrate(D)
        out['layers'].append(r)
        out['mismatches'].extend(r['mismatches'])
    out['status'] = 'PASS' if not out['mismatches'] else 'FAIL'
    out['timings'] = {'total_s': round(time.time() - t0, 2)}
    p = os.path.join(OUT, 'calibration_delta41_42.json')
    with open(p, 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print(f'CALIBRATION {out["status"]} total={out["timings"]["total_s"]}s',
          flush=True)
    if out['status'] != 'PASS':
        for m in out['mismatches'][:20]:
            print('MISMATCH:', m, flush=True)
        sys.exit(1)


if __name__ == '__main__':
    main()

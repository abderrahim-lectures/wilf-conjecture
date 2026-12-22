#!/usr/bin/env python3
"""Independent exact scan of all claimed small-depth layers.

Writes:
  certs/scan_summary.json     list of per-layer summaries (no residuals)
  certs/residuals_all.jsonl   all residual (lambda,m,T,...) records
Prints a compact table.  Exact Python ints only.
"""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_indep as LI

# All second-next and third-next layers q=6..18 relative to completion-pq-gapj-5.
LAYERS = []
for q, Ls in [
    (4, [21]),
    (5, [22]),
    (6, [23, 24, 25]),
    (7, [25, 26, 27]),
    (8, [31, 32, 33]),
    (9, [32, 33, 34]),
    (10, [43, 44, 45]),
    (11, [46, 47, 48]),
    (12, [50, 51, 52]),
    (13, [51, 52, 53]),
    (14, [54, 55, 56]),
    (15, [57, 58, 59]),
    (16, [60, 61, 62]),
    (17, [63, 64, 65]),
    (18, [66, 67, 68]),
]:
    for L in Ls:
        LAYERS.append((q, L))

def main(outdir=None):
    if outdir is None:
        outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certs')
    os.makedirs(outdir, exist_ok=True)
    summary = []
    res_path = os.path.join(outdir, 'residuals_all.jsonl')
    t0 = time.time()
    with open(res_path, 'w') as rf:
        for q, L in LAYERS:
            s = LI.scan_layer(q, L)
            row = {k: v for k, v in s.items() if k != 'residuals'}
            summary.append(row)
            for r in s['residuals']:
                rf.write(json.dumps(r, separators=(',', ':')) + '\n')
            print("q=%2d L=%2d parts=%6d crude=%5d bmkill=%5d struct=%4d res=%4d tasks=%6d %.2fs" % (
                q, L, row['partitions'], row['crude_negative_pairs'],
                row['bmatch_kills'], row['structural_kills'],
                row['residual_pairs'], row['rho_tasks'], row['secs'] if 'secs' in row else 0),
                flush=True)
    with open(os.path.join(outdir, 'scan_summary.json'), 'w') as fh:
        json.dump(summary, fh, indent=1, sort_keys=True)
    tot_parts = sum(r['partitions'] for r in summary)
    tot_crude = sum(r['crude_negative_pairs'] for r in summary)
    tot_bm = sum(r['bmatch_kills'] for r in summary)
    tot_st = sum(r['structural_kills'] for r in summary)
    tot_res = sum(r['residual_pairs'] for r in summary)
    tot_tasks = sum(r['rho_tasks'] for r in summary)
    print("TOTAL layers=%d partitions=%d crude=%d bmatch_kills=%d structural=%d residuals=%d tasks=%d elapsed=%.1fs" % (
        len(summary), tot_parts, tot_crude, tot_bm, tot_st, tot_res, tot_tasks, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

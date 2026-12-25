#!/usr/bin/env python3
"""Generate exhaustive D<=4 data for 3-variable downsets and write data files."""
import sys, os, json, hashlib, collections
from fractions import Fraction
sys.path.insert(0, os.path.dirname(__file__))
import ritlib as R

def main():
    Dmax = 4
    allX = R.all_divsets_3(Dmax)
    cum = {}
    for D in range(Dmax + 1):
        cum[D] = len(allX) if D == Dmax else len(R.all_divsets_3(D))
    counts_by_k = collections.Counter()
    wild_by_k = collections.Counter()
    margin_hist = collections.Counter()
    wild_lines = []
    min_margin_by_k = {}
    worst_k3 = None
    min_ratio_k3 = None
    min_ratio_by_deg = {}
    cand_counts = collections.Counter()
    min_corners_wild_k3 = None
    for X in allX:
        k = R.n1(X); Dc = R.Dcount(X)
        counts_by_k[k] += 1
        V, loops, edges = R.graph_data(X)
        C = R.corners(X)
        # structural identity V = nonmax nonzero holds for every nonempty divset
        assert V == set(X) - {(0, 0, 0)} - set(C)
        if Dc == 0:
            continue
        vm = R.vm_exact(X)
        margin = (k + 1) * vm - 2 * Dc
        if k not in min_margin_by_k or margin < min_margin_by_k[k]:
            min_margin_by_k[k] = margin
        if margin < 0:
            wild_by_k[k] += 1
            if k == 3:
                margin_hist[margin] += 1
                pts = sorted(X)
                wild_lines.append(f'{len(pts)} {Dc} {vm} {margin} ' +
                                  ' '.join(f'{a},{b},{c}' for a, b, c in pts))
                if min_corners_wild_k3 is None or len(C) < min_corners_wild_k3:
                    min_corners_wild_k3 = len(C)
        if k == 3:
            rec = (margin, len(X), Dc, vm, len(V), len(loops))
            if worst_k3 is None or (margin, -len(X)) < (worst_k3[0], -worst_k3[1]):
                worst_k3 = rec
            Vn = len(V); tn = len(C); Ln = len(loops); delta = Vn - vm
            if vm * 2 < Vn: cand_counts['two_vm_lt_V'] += 1
            if delta > tn: cand_counts['delta_gt_corners'] += 1
            if delta > Ln: cand_counts['delta_gt_loops'] += 1
            if 2 * delta > Vn - Ln: cand_counts['2delta_gt_unlooped'] += 1
            if vm < 2 * Ln: cand_counts['vm_lt_twice_loops'] += 1
            if Vn > 0:
                rat = Fraction(vm, Vn)
                if min_ratio_k3 is None or rat < min_ratio_k3[0]:
                    min_ratio_k3 = (rat, len(X), Dc, vm, Vn, tn, Ln)
                md = max(u[0] + u[1] + u[2] for u in X)
                prev = min_ratio_by_deg.get(md)
                if prev is None or rat < prev[0]:
                    min_ratio_by_deg[md] = [rat, 1, len(X), Dc, vm, Vn, tn, Ln]
                elif rat == prev[0]:
                    prev[1] += 1
    os.makedirs('data', exist_ok=True)
    blob = ('\n'.join(wild_lines) + '\n').encode()
    open('data/wild_D4.txt', 'wb').write(blob)
    sha = hashlib.sha256(blob).hexdigest()
    def frac_rec(r):
        return dict(num=r[0].numerator, den=r[0].denominator,
                    **dict(zip(['m','D','vm','V','corners','loops'], r[1:])))
    summary = dict(
        Dmax=Dmax,
        cumulative_counts=cum,
        exact_max_degree_counts={str(D): cum[D] - (cum[D-1] if D > 0 else 0)
                                  for D in range(Dmax + 1)},
        counts_by_n1=dict(sorted(counts_by_k.items())),
        wild_by_n1=dict(sorted(wild_by_k.items())),
        k3_wild_count=len(wild_lines),
        k3_wild_margin_hist={str(k): v for k, v in sorted(margin_hist.items())},
        min_margin_by_n1=dict(sorted(min_margin_by_k.items())),
        worst_k3_margin_shape=dict(zip(
            ['margin','m','D','vm','V','loops'], worst_k3)),
        min_ratio_k3=frac_rec(min_ratio_k3),
        min_ratio_by_max_degree={str(d): frac_rec([v[0], v[2], v[3], v[4], v[5], v[6], v[7]]) | {'count_attaining': v[1]}
                                  for d, v in sorted(min_ratio_by_deg.items())},
        candidate_failure_counts_k3_Dgt0=dict(sorted(cand_counts.items())),
        min_corners_among_k3_wild=min_corners_wild_k3,
        wild_D4_sha256=sha,
    )
    open('data/summary_D4.json', 'w').write(json.dumps(summary, indent=2, sort_keys=True) + '\n')
    print(json.dumps(summary, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()

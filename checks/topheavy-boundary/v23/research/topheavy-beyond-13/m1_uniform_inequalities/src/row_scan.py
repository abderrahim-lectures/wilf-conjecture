#!/usr/bin/env python3
"""Stream saved full necessary-condition row lists and exact feasible subsets.

Computes exact counts of violations of the new closed-form Macaulay
inequalities I3/I4/I5, with SHA-256 pins on both the input bytes and the
canonical list of violating rows.  All arithmetic is exact Python int.
"""
import gzip
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import inequalities as ineq

PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, '..', '..', '..'))


def file_sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 22)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def scan_rows(path, q, compressed):
    """Stream a row file. Returns exact counts and SHA-256 pins."""
    if compressed:
        f = gzip.open(path, 'rb')
        # gzip bytes sha is computed separately
    else:
        f = open(path, 'rb')
    hraw = hashlib.sha256()
    hv = hashlib.sha256()
    rows = 0
    p2zero = 0
    p2p3zero = 0
    cnt = {'I3': 0, 'I4': 0, 'I5': 0}
    mask_counts = {}
    union = 0
    for line in f:
        if not line.strip():
            continue
        hraw.update(line)
        t = line.split()
        rows += 1
        if q == 4:
            a1 = int(t[1]); a2 = int(t[2]); a3 = int(t[3])
            p2 = int(t[4]); p3 = int(t[5]); aq = int(t[9])
            s3 = ineq.slack_I3(a1, a2, a3, p2, p3) < 0
            s4 = ineq.slack_I4_top4(a1, a3, aq, p2, p3) < 0
            s5 = False
            if p2 == 0:
                p2zero += 1
        elif q == 5:
            a1 = int(t[1]); a2 = int(t[2]); a3 = int(t[3]); a4 = int(t[4])
            p2 = int(t[5]); p3 = int(t[6]); p4 = int(t[7]); aq = int(t[11])
            s3 = ineq.slack_I3(a1, a2, a3, p2, p3) < 0
            s4 = ineq.slack_I4_interior(a1, a3, a4, p2, p3, p4) < 0
            s5 = ineq.slack_I5_top5(a1, a4, aq, p2, p3, p4) < 0
            if p2 == 0:
                p2zero += 1
            if p2 == 0 and p3 == 0:
                p2p3zero += 1
        elif q == 6:
            a1 = int(t[1]); a2 = int(t[2]); a3 = int(t[3])
            a4 = int(t[4]); a5 = int(t[5])
            p2 = int(t[6]); p3 = int(t[7]); p4 = int(t[8]); p5 = int(t[9])
            s3 = ineq.slack_I3(a1, a2, a3, p2, p3) < 0
            s4 = ineq.slack_I4_interior(a1, a3, a4, p2, p3, p4) < 0
            s5 = ineq.slack_I5_interior(a1, a4, a5, p2, p3, p4, p5) < 0
            if p2 == 0:
                p2zero += 1
            if p2 == 0 and p3 == 0:
                p2p3zero += 1
        else:
            raise ValueError('q must be 4, 5 or 6')
        if s3:
            cnt['I3'] += 1
        if s4:
            cnt['I4'] += 1
        if s5:
            cnt['I5'] += 1
        mask = (1 if s3 else 0) | (2 if s4 else 0) | (4 if s5 else 0)
        if mask:
            union += 1
            mask_counts[str(mask)] = mask_counts.get(str(mask), 0) + 1
            hv.update(line.rstrip(b'\r\n') + b'\n')
    f.close()
    return dict(path=path, q=q, compressed=compressed,
                file_bytes_sha256=file_sha256(path),
                row_stream_sha256=hraw.hexdigest(), rows=rows,
                p2_zero_rows=p2zero, p2p3_zero_rows=p2p3zero,
                violations=cnt, union_violations=union,
                violation_mask_counts=mask_counts,
                violating_rows_sha256=hv.hexdigest(),
                surviving_rows=rows - union)


def scan_subset_plain(path, q):
    """Scan a plain subset row file; violations must all be zero."""
    res = scan_rows(path, q, False)
    return dict(path=path, rows=res['rows'],
                rows_sha256=res['row_stream_sha256'],
                violations=res['violations'], union_violations=res['union_violations'])


def main():
    q4_gz = os.path.join(REPO, 'research/topheavy-beyond-12/D_q4_L40/data/q4_L40_sigs.txt.gz')
    q5_txt = os.path.join(REPO, '.ultramath/smy1s4cae/m3/D5_q5_L39/cells/q5_L39/sigs_q5_L39.txt')
    q6_txt = os.path.join(REPO, '.ultramath/smy1s4cae/m7/cells/q6_L42/sigs_q6_L42.txt')
    out = {}
    out['q4_L40'] = scan_rows(q4_gz, 4, True)
    out['q5_L39'] = scan_rows(q5_txt, 5, False)
    out['q6_L42'] = scan_rows(q6_txt, 6, False)
    # feasible subsets: expected zero violations (positive controls)
    q4_dir = os.path.join(REPO, 'research/topheavy-beyond-12/D_q4_L40/data')
    q5_dir = os.path.join(REPO, '.ultramath/smy1s4cae/m3/D5_q5_L39/cells/q5_L39')
    q6_dir = os.path.join(REPO, '.ultramath/smy1s4cae/m7/cells/q6_L42')
    subset_files = [
        ('q4_L40_lp_surv', os.path.join(q4_dir, 'q4_L40_lp_surv.txt'), 4),
        ('q4_L40_sharp_feasible', os.path.join(q4_dir, 'q4_L40_sharp_feasible.txt'), 4),
        ('q4_L40_width_feasible', os.path.join(q4_dir, 'q4_L40_width_feasible.txt'), 4),
        ('q5_L39_lp_surv', os.path.join(q5_dir, 'sigs_q5_L39_lp_surv.txt'), 5),
        ('q5_L39_sharp_feasible', os.path.join(q5_dir, 'sharp_feasible_q5_L39.txt'), 5),
        ('q5_L39_width_feasible', os.path.join(q5_dir, 'width_feasible_q5_L39.txt'), 5),
        ('q6_L42_lp_surv', os.path.join(q6_dir, 'sigs_q6_L42_lp_surv.txt'), 6),
        ('q6_L42_sharp_feasible', os.path.join(q6_dir, 'sharp_feasible_q6_L42.txt'), 6),
        ('q6_L42_width_feasible', os.path.join(q6_dir, 'width_feasible_q6_L42.txt'), 6),
    ]
    out['feasible_subsets'] = {}
    for name, path, q in subset_files:
        out['feasible_subsets'][name] = scan_subset_plain(path, q)
    outp = os.path.join(PKG, 'out', 'row_filter_counts.json')
    with open(outp, 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()

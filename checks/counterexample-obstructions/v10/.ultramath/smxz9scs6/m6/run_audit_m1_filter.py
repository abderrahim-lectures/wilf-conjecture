#!/usr/bin/env python3
"""Driver: generate independent residual TSV, run audit_m1_filter C++ auditor,
compare statuses/counts to m1's arith_kill.jsonl + arith_surv.jsonl."""
import os, sys, json, pickle, hashlib, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M2 = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm2')
M1 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm1')
sys.path.insert(0, M2)
import scan_pq1_hits as sph
import pairbound as pb


def build_input():
    cnt, hits = sph.partition_hits(9, 43)
    alive = pickle.load(open(os.path.join(M2, 'work', 'delta43_afterAK.pkl'), 'rb'))
    rows = []
    for idx, rho in alive:
        h = hits[idx]
        n = pb.level_counts(h['lam'], h['alpha_q'])
        aq = h['alpha_q']
        rem = h['n'] - n[1] - 1
        row = (idx, rho, h['m'], *[n[u] for u in range(1, 10)], aq, rem)
        rows.append(row)
    rows.sort()
    path = os.path.join(HERE, 'm6_alive_input.tsv')
    with open(path, 'w') as f:
        f.write('#idx\trho\tm\tn1\tn2\tn3\tn4\tn5\tn6\tn7\tn8\tn9\taq\trem\n')
        for r in rows:
            f.write('\t'.join(map(str, r)) + '\n')
    # compare against m1's exported input file row set
    m1path = os.path.join(M1, 'work', 'alive_input.tsv')
    m1rows = []
    for line in open(m1path):
        if not line.strip() or line[0] == '#':
            continue
        m1rows.append(tuple(int(x) for x in line.split()))
    assert rows == sorted(m1rows), "input row set differs from m1 alive_input.tsv"
    return path, len(rows)


def load_m1_status():
    st = {}
    killfile = os.path.join(M1, 'work', 'arith_kill.jsonl')
    survfile = os.path.join(M1, 'work', 'arith_surv.jsonl')
    for line in open(killfile):
        if not line.strip():
            continue
        r = json.loads(line)
        key = (r['idx'], r['rho'])
        assert key not in st
        st[key] = (r['status'], r.get('tested'), r.get('passP'))
    for line in open(survfile):
        if not line.strip():
            continue
        r = json.loads(line)
        key = (r['idx'], r['rho'])
        assert key not in st
        st[key] = (r['status'], None, None)
    return st


def main():
    inpath, nrows = build_input()
    outp = os.path.join(HERE, 'm6_filter_status.jsonl')
    cpp = os.path.join(HERE, 'audit_m1_filter')
    r = subprocess.run([cpp, inpath, outp, 'detail'], capture_output=True, text=True)
    sys.stderr.write(r.stderr)
    assert r.returncode == 0, r.returncode
    ours = {}
    counts = {'P': 0, 'PR': 0, 'R': 0}
    tested_total = 0
    tested_mismatch = 0
    passP_mismatch = 0
    for line in open(outp):
        rec = json.loads(line)
        key = (rec['idx'], rec['rho'])
        assert key not in ours
        ours[key] = rec
        counts[rec['status']] += 1
        tested_total += rec['tested']
    m1st = load_m1_status()
    assert set(ours) == set(m1st), (len(ours), len(m1st))
    status_mismatch = 0
    for key, rec in ours.items():
        s1, t1, p1 = m1st[key]
        if rec['status'] != s1:
            status_mismatch += 1
        if t1 is not None and rec['tested'] != t1:
            tested_mismatch += 1
        if p1 is not None and rec['passP'] != p1:
            passP_mismatch += 1
    out = dict(rows=nrows, counts=counts, tested_total=tested_total,
               status_mismatch=status_mismatch,
               tested_mismatch=tested_mismatch,
               passP_mismatch=passP_mismatch,
               status="M1 FILTER FULL RESIDUAL AUDIT PASSED" if
                      (status_mismatch == 0 and tested_mismatch == 0 and passP_mismatch == 0)
                      else "MISMATCH")
    json.dump(out, open(os.path.join(HERE, 'audit_m1_filter_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(out)


if __name__ == '__main__':
    main()

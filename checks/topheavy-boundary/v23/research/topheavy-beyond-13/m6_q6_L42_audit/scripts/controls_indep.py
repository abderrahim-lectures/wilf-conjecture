#!/usr/bin/env python3
"""Independent controls for the (q=6,L=42) package:
  1. strict pruned (search_v7) vs unpruned (unpruned_search) positive controls
     on the three inherited positive sets;
  2. search split control on the first 400 width-feasible rows;
  3. deterministic 221-row sample rerun of search_v7 across the whole
     width-feasible list compared row-by-row with the saved canonical log.
Exact integers only; timing substrings are parsed syntactically only.
"""
import os, re, subprocess, sys, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(MY, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smy1s4cae', 'm7')
CELL = os.path.join(M7, 'cells', 'q6_L42')
WORK = os.path.join(MY, 'work')
SEARCH = os.path.join(MY, 'build', 'search_v7')
UNPRUNED = os.path.join(MY, 'build', 'unpruned_search')

ROW_ORIG = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')
ROW_V7 = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')

ENV = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
def run(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True, check=True, env=ENV)
    return r.stdout

def parse_orig(txt):
    rows = {}; done = None
    for line in txt.splitlines():
        s = line.strip()
        m = ROW_ORIG.match(s)
        if m:
            rows[int(m.group(1))] = (int(m.group(5)), int(m.group(6)), int(m.group(7)))
            continue
        m = DONE.match(s)
        if m:
            done = tuple(int(m.group(i)) for i in range(1, 7))
    return rows, done

def parse_v7(txt):
    rows = {}; done = None
    for line in txt.splitlines():
        s = line.strip()
        m = ROW_V7.match(s)
        if m:
            rows[int(m.group(1))] = (int(m.group(3)), int(m.group(4)), int(m.group(5)),
                                     int(m.group(2)))
            continue
        m = DONE.match(s)
        if m:
            done = tuple(int(m.group(i)) for i in range(1, 7))
    return rows, done

def positive_control(q, fname):
    path = os.path.join(CELL, fname)
    o_out = run([UNPRUNED, str(q), path])
    v_out = run([SEARCH, str(q), path])
    orows, odone = parse_orig(o_out)
    vrows, vdone = parse_v7(v_out)
    assert odone is not None and vdone is not None
    # compare (q, rows, leaves, valid, found)
    okey = odone[:2] + odone[3:]
    vkey = vdone[:2] + vdone[3:]
    assert okey == vkey, (fname, okey, vkey)
    assert len(orows) == odone[1] == len(vrows) == vdone[1]
    for i in range(odone[1]):
        ot = orows[i]
        vt = vrows[i][:3]
        assert ot == vt, (fname, i, ot, vt)
    assert odone[5] == 0 and vdone[5] == 0
    print(f'POSITIVE_CONTROL_PASSED q={q} file={fname} rows={odone[1]} nodes_unpruned={odone[2]} nodes_v7={vdone[2]} leaves={odone[3]} valid={odone[4]} found=0')

def split_control(n=400):
    wf = os.path.join(CELL, 'width_feasible_q6_L42.txt')
    lines = [ln.rstrip('\n') for ln in open(wf) if ln.strip()][:n]
    assert len(lines) == n and n % 2 == 0
    full = os.path.join(WORK, 'split_full.txt')
    p1 = os.path.join(WORK, 'split_p1.txt')
    p2 = os.path.join(WORK, 'split_p2.txt')
    open(full, 'w').write('\n'.join(lines) + '\n')
    open(p1, 'w').write('\n'.join(lines[:n//2]) + '\n')
    open(p2, 'w').write('\n'.join(lines[n//2:]) + '\n')
    rf, df = parse_v7(run([SEARCH, '6', full]))
    r1, d1 = parse_v7(run([SEARCH, '6', p1]))
    r2, d2 = parse_v7(run([SEARCH, '6', p2]))
    for p in (full, p1, p2):
        os.remove(p)
    assert df[1] == n and d1[1] + d2[1] == n
    merged = []
    for i in range(n//2):
        merged.append(r1[i][:3])
    for i in range(n - n//2):
        merged.append(r2[i][:3])
    ref = [rf[i][:3] for i in range(n)]
    assert merged == ref
    nodes = sum(x[3] for x in merged) if False else None
    # note r tuples = (leaves,valid,found,nodes)
    total_nodes = sum(rf[i][3] for i in range(n))
    assert total_nodes == df[2] == d1[2] + d2[2]
    assert df[3] == df[4] == df[5] == 0
    print(f'SEARCH_SPLIT_CONTROL_PASSED q=6 rows={n} nodes={total_nodes}')

def sample_rerun():
    wf = os.path.join(CELL, 'width_feasible_q6_L42.txt')
    lines = [ln.rstrip('\n') for ln in open(wf) if ln.strip()]
    assert len(lines) == 88664
    canon = {}
    with open(os.path.join(CELL, 'search_v7_canonical.txt')) as f:
        for ln in f:
            t = ln.split()
            assert len(t) == 5
            canon[int(t[0])] = (int(t[1]), int(t[2]), int(t[3]), int(t[4]))
    assert len(canon) == 88664
    idxs = sorted(set(list(range(0, 88664, 443)) + list(range(10)) + list(range(88654, 88664))))
    assert len(idxs) == 220, len(idxs)
    tmp = os.path.join(WORK, 'sample_rows.txt')
    with open(tmp, 'w') as f:
        for i in idxs:
            f.write(lines[i] + '\n')
    rows, done = parse_v7(run([SEARCH, '6', tmp]))
    os.remove(tmp)
    assert done[1] == len(idxs)
    tot = 0
    for k, orig_idx in enumerate(idxs):
        lv, vv, ff, nn = rows[k]
        assert (lv, vv, ff) == (0, 0, 0), (orig_idx, rows[k])
        assert (nn, 0, 0, 0) == canon[orig_idx], (orig_idx, nn, canon[orig_idx])
        tot += nn
    assert tot == done[2]
    assert done[3] == done[4] == done[5] == 0
    print(f'SEARCH_SAMPLE_RERUN_PASSED rows={len(idxs)} nodes={tot} all_zero_leaves_valid_found=1')

def main():
    os.makedirs(WORK, exist_ok=True)
    positive_control(5, 'positive_small_q5.txt')
    positive_control(5, 'positive_random_q5.txt')
    positive_control(6, 'positive_random_q6.txt')
    split_control(400)
    sample_rerun()
    print('CONTROLS_INDEP_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())

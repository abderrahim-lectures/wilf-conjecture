#!/usr/bin/env python3
"""Extra control: strict unpruned-vs-pruned comparison on a deterministic
1,008-row sample spread across the whole width-feasible list (every 88th row
plus the last row).  Confirms pruning agreement on actual search rows:
identical (leaves,valid,found), found=0, and zero leaves/valid here."""
import os, re, subprocess, sys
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
def parse(txt, kind):
    rows = {}; done = None
    for line in txt.splitlines():
        s = line.strip()
        if kind == 'orig':
            m = ROW_ORIG.match(s)
            if m:
                rows[int(m.group(1))] = (int(m.group(5)), int(m.group(6)), int(m.group(7)), int(m.group(4)))
                continue
        else:
            m = ROW_V7.match(s)
            if m:
                rows[int(m.group(1))] = (int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(2)))
                continue
        m = DONE.match(s)
        if m:
            done = tuple(int(m.group(i)) for i in range(1, 7))
    return rows, done
def main():
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    lines = [ln for ln in open(os.path.join(CELL, 'width_feasible_q6_L42.txt')) if ln.strip()]
    assert len(lines) == 88664
    idxs = list(range(0, 88664, 88)) + [88663]
    idxs = sorted(set(idxs))
    tmp = os.path.join(WORK, 'actual_sample.txt')
    with open(tmp, 'w') as f:
        for i in idxs:
            f.write(lines[i] if lines[i].endswith('\n') else lines[i] + '\n')
    o = subprocess.run([UNPRUNED, '6', tmp], capture_output=True, text=True, check=True, env=env).stdout
    v = subprocess.run([SEARCH, '6', tmp], capture_output=True, text=True, check=True, env=env).stdout
    os.remove(tmp)
    orows, odone = parse(o, 'orig')
    vrows, vdone = parse(v, 'v7')
    n = len(idxs)
    assert odone[1] == vdone[1] == n
    assert odone[5] == vdone[5] == 0
    # DONE tuples (q,rows,nodes,leaves,valid,found): compare non-node fields
    assert (odone[0], odone[1], odone[3], odone[4], odone[5]) == (vdone[0], vdone[1], vdone[3], vdone[4], vdone[5]), (odone, vdone)
    # unpruned prints ROW only for valid>0 or found>0; compare those rows strictly
    for i, tup in orows.items():
        assert i in vrows and vrows[i][:3] == tup[:3], (i, tup, vrows.get(i))
    for i, tup in vrows.items():
        if tup[0] or tup[1] or tup[2]:
            if i not in orows:
                assert tup[0] == 0 and tup[1] == 0 and tup[2] == 0
                raise AssertionError(('extra nonzero v7 row', i, tup))
    print(f'ACTUAL_ROWS_UNPRUNED_CONTROL_PASSED rows={n} nodes_unpruned={odone[2]} nodes_v7={vdone[2]} leaves_unpruned={odone[3]} leaves_v7={vdone[3]} valid_unpruned={odone[4]} valid_v7={vdone[4]} found=0 printed_rows_unpruned={len(orows)}')
    return 0
if __name__ == '__main__':
    sys.exit(main())

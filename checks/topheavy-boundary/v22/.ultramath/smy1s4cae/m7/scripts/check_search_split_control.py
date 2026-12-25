#!/usr/bin/env python3
"""Control: running exact search_v7 on contiguous slices and merging the
reindexed ROW projections is identical to a single run on the concatenation.

Runs on the first N rows of the given row file (default 400), split in half.
Exact integers only.
"""
import os, re, subprocess, sys, tempfile

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')


def run(q, exe, path):
    out = subprocess.run([exe, str(q), path], capture_output=True, text=True, check=True).stdout
    rows = []
    done = None
    for line in out.splitlines():
        m = ROW_RE.match(line.strip())
        if m:
            assert int(m.group(1)) == len(rows)
            rows.append((int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))))
            continue
        m = DONE_RE.match(line.strip())
        if m:
            done = tuple(int(m.group(i)) for i in range(1, 7))
    assert done is not None
    return rows, done


def canonical(rows):
    return [(i, r[0], r[1], r[2], r[3]) for i, r in enumerate(rows)]


def main():
    q = int(sys.argv[1])
    exe = sys.argv[2]
    rowfile = sys.argv[3]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 400
    assert n % 2 == 0
    lines = [ln.rstrip('\n') for ln in open(rowfile) if ln.strip()][:n]
    assert len(lines) == n
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__)) + '/..') as td:
        fullp = os.path.join(td, 'full.txt')
        p1 = os.path.join(td, 'p1.txt')
        p2 = os.path.join(td, 'p2.txt')
        open(fullp, 'w').write('\n'.join(lines) + '\n')
        open(p1, 'w').write('\n'.join(lines[:n // 2]) + '\n')
        open(p2, 'w').write('\n'.join(lines[n // 2:]) + '\n')
        rf, df = run(q, exe, fullp)
        r1, d1 = run(q, exe, p1)
        r2, d2 = run(q, exe, p2)
    merged = r1 + r2
    assert len(merged) == n
    assert canonical(merged) == canonical(rf), 'canonical projection mismatch'
    assert sum(r[0] for r in merged) == df[2] == d1[2] + d2[2]
    assert all(r[1] == r[2] == r[3] == 0 for r in merged)
    assert df[1] == d1[1] + d2[1] == n
    print(f'SEARCH_SPLIT_CONTROL_PASSED q={q} rows={n} nodes={df[2]}')
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Merge exact search_v7 part logs over contiguous slices of the (q=6,L=42)
width-feasible row list into the canonical single log layout.

Verifies each part log is complete and exact (ROW indices 0..npart-1 once,
leaves=valid=found=0, sum nodes == DONE nodes, DONE rows=npart, q=6),
reindexes ROW indices to the global row position, and writes
search_v7_all.out + search_v7_canonical.txt.  Exact integers only.
"""
import hashlib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(ROOT, 'cells', 'q6_L42')
Q = 6
ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def parse_part(log_path, expected_rows):
    rows = []
    done = None
    with open(log_path) as f:
        for line in f:
            s = line.strip()
            if not s:
                continue
            m = ROW_RE.match(s)
            if m:
                idx = int(m.group(1))
                nn = int(m.group(2))
                ll = int(m.group(3))
                vv = int(m.group(4))
                ff = int(m.group(5))
                tt = m.group(6)
                assert idx == len(rows), (log_path, idx, len(rows))
                assert ll == vv == ff == 0, (log_path, idx)
                rows.append((nn, ll, vv, ff, tt))
                continue
            m = DONE_RE.match(s)
            if m:
                done = tuple(m.group(i) for i in range(1, 8))
                continue
            raise SystemExit(f'unexpected line in {log_path}: {s}')
    assert done is not None, log_path
    assert len(rows) == expected_rows, (log_path, len(rows), expected_rows)
    dq, dr, dn, dl, dv, df, dt = done
    assert int(dq) == Q and int(dr) == expected_rows, (log_path, done)
    assert int(dl) == int(dv) == int(df) == 0, (log_path, done)
    assert sum(r[0] for r in rows) == int(dn), (log_path, sum(r[0] for r in rows), dn)
    return rows, int(dn), dt


def main():
    width_path = os.path.join(CELL, 'width_feasible_q6_L42.txt')
    n_total = sum(1 for ln in open(width_path) if ln.strip())
    # contiguous part slices: (log path relative logs, part input path relative cells, offset, count)
    parts_spec = [
        ('logs/search_part1.out', 'cells/q6_L42/search_parts/part1.txt', 0, 44332),
        ('logs/search_part2a.out', 'cells/q6_L42/search_parts/part2a.txt', 44332, 22166),
        ('logs/search_part2b.out', 'cells/q6_L42/search_parts/part2b.txt', 66498, 22166),
    ]
    assert sum(p[3] for p in parts_spec) == n_total
    all_rows = []
    total_nodes = 0
    total_time = 0.0
    for rel_log, rel_part, off, cnt in parts_spec:
        lp = os.path.join(ROOT, rel_log)
        pp = os.path.join(ROOT, rel_part)
        assert sum(1 for ln in open(pp) if ln.strip()) == cnt
        rows, dn, dt = parse_part(lp, cnt)
        all_rows.extend((off + i, r[0], r[1], r[2], r[3], r[4]) for i, r in enumerate(rows))
        total_nodes += dn
        total_time += float(dt)
        print(f'part {rel_log}: rows={cnt} nodes={dn} offset={off} sha256={sha256(lp)}')
    assert len(all_rows) == n_total
    assert [r[0] for r in all_rows] == list(range(n_total))
    all_path = os.path.join(CELL, 'search_v7_all.out')
    canon_path = os.path.join(CELL, 'search_v7_canonical.txt')
    canon_lines = []
    with open(all_path, 'w') as fo:
        for gidx, nn, ll, vv, ff, tt in all_rows:
            fo.write(f'ROW {gidx} nodes={nn} leaves={ll} valid={vv} found={ff} t={tt}\n')
            canon_lines.append(f'{gidx} {nn} {ll} {vv} {ff}\n')
        fo.write(f'DONE q={Q} rows={n_total} nodes={total_nodes} leaves=0 valid=0 found=0 time={total_time:.2f}s\n')
    with open(canon_path, 'w') as fc:
        fc.writelines(canon_lines)
    print(f'MERGE_SEARCH_OK rows={n_total} nodes={total_nodes}')
    print('search_v7_all.out', os.path.getsize(all_path), sha256(all_path))
    print('search_v7_canonical.txt', os.path.getsize(canon_path), sha256(canon_path))
    return 0


if __name__ == '__main__':
    sys.exit(main())

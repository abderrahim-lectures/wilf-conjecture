#!/usr/bin/env python3
"""Strict exact comparison of an unpruned indep_search log and a pruned
search_v7 log on positive controls: DONE totals leaves/valid/found and rows
must agree exactly; every row reported by the unpruned run must appear in the
pruned log with identical (leaves,valid,found), and no extra nonzero pruned
row may exist."""
import re, sys

ROW_ORIG = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')
ROW_V7 = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_ORIG = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
DONE_V7 = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')

def load_orig(path):
    rows = {}; done = None
    for line in open(path):
        s = line.strip()
        m = ROW_ORIG.match(s)
        if m:
            rows[int(m.group(1))] = (int(m.group(5)), int(m.group(6)), int(m.group(7)))
            continue
        m = DONE_ORIG.match(s)
        if m:
            done = (int(m.group(1)), int(m.group(2)), int(m.group(4)), int(m.group(5)), int(m.group(6)))
    return rows, done

def load_v7(path):
    rows = {}; done = None
    for line in open(path):
        s = line.strip()
        m = ROW_V7.match(s)
        if m:
            rows[int(m.group(1))] = (int(m.group(3)), int(m.group(4)), int(m.group(5)))
            continue
        m = DONE_V7.match(s)
        if m:
            done = (int(m.group(1)), int(m.group(2)), int(m.group(4)), int(m.group(5)), int(m.group(6)))
    return rows, done

def main():
    orig_rows, orig_done = load_orig(sys.argv[1])
    v7_rows, v7_done = load_v7(sys.argv[2])
    if orig_done is None or v7_done is None:
        print('CHECK_POSITIVE_STRICT_FAILED: missing DONE'); return 1
    # DONE tuple = (q, rows, leaves, valid, found)
    if orig_done != v7_done:
        print('CHECK_POSITIVE_STRICT_FAILED: DONE mismatch', orig_done, v7_done); return 1
    for i, tup in orig_rows.items():
        if v7_rows.get(i) != tup:
            print('CHECK_POSITIVE_STRICT_FAILED: row mismatch', i, tup, v7_rows.get(i)); return 1
    for i, tup in v7_rows.items():
        if tup[1] or tup[2]:
            if i not in orig_rows:
                print('CHECK_POSITIVE_STRICT_FAILED: extra nonzero row', i, tup); return 1
    print(f'CHECK_POSITIVE_STRICT_PASSED q={orig_done[0]} rows={orig_done[1]} leaves={orig_done[2]} valid={orig_done[3]} found={orig_done[4]} reported_rows={len(orig_rows)}')
    return 0

if __name__ == '__main__':
    sys.exit(main())

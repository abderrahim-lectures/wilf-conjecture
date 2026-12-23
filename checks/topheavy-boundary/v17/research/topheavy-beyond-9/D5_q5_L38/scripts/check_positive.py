#!/usr/bin/env python3
"""Compare an unpruned indep_search log with a pruned search_v7 log.

The unpruned driver prints ROW lines only for rows with valid>0 or found>0.
The pruned driver prints ROW lines for every row.  For every row reported by
the unpruned run, (leaves, valid, found) must agree exactly, and the pruned
run must not report any additional row with valid>0 or found>0.
"""
import re
import sys

ROW_ORIG = re.compile(
    r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')
ROW_V7 = re.compile(
    r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')


def load_orig(path):
    out = {}
    with open(path) as f:
        for line in f:
            m = ROW_ORIG.match(line.strip())
            if m:
                i = int(m.group(1))
                out[i] = (int(m.group(5)), int(m.group(6)), int(m.group(7)))
    return out


def load_v7(path):
    all_rows = {}
    nonzero = {}
    with open(path) as f:
        for line in f:
            m = ROW_V7.match(line.strip())
            if m:
                i = int(m.group(1))
                tup = (int(m.group(3)), int(m.group(4)), int(m.group(5)))
                all_rows[i] = tup
                if tup[1] or tup[2]:
                    nonzero[i] = tup
    return all_rows, nonzero


def main():
    orig_path, v7_path = sys.argv[1], sys.argv[2]
    orig = load_orig(orig_path)
    all_rows, nonzero = load_v7(v7_path)
    if not all_rows:
        print('CHECK_POSITIVE_FAILED: no v7 rows')
        return 1
    for i, tup in orig.items():
        if all_rows.get(i) != tup:
            print('CHECK_POSITIVE_FAILED: mismatch', i, tup, all_rows.get(i))
            return 1
    for i, tup in nonzero.items():
        if i not in orig:
            print('CHECK_POSITIVE_FAILED: extra valid row', i, tup)
            return 1
    print(f'CHECK_POSITIVE_PASSED orig_valid_rows={len(orig)} v7_rows={len(all_rows)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Repair a possibly interrupted CASE12 shard output file.

- If the file does not end with a newline, drop the trailing partial line
  (recording how many bytes were removed).
- Validate every remaining line begins with 'CASE12 ' and has no duplicate key.
Exact text processing only; never changes complete valid lines.
"""
import os
import sys


def main():
    if len(sys.argv) != 2:
        print("usage: repair_shard.py OUTFILE", file=sys.stderr)
        return 2
    fn = sys.argv[1]
    if not os.path.exists(fn):
        print("repair: %s absent (nothing to do)" % fn)
        return 0
    with open(fn, "rb") as f:
        data = f.read()
    removed = 0
    if data and not data.endswith(b"\n"):
        pos = data.rfind(b"\n")
        removed = len(data) - (pos + 1)
        data = data[:pos + 1]
        with open(fn, "wb") as f:
            f.write(data)
    keys = set()
    n = 0
    for ln in data.decode("utf-8").splitlines():
        n += 1
        if not ln.startswith("CASE12 "):
            print("repair: BAD LINE %d in %s" % (n, fn), file=sys.stderr)
            return 1
        p = ln.split()
        # CASE12 a2 a3 a4 def rho p4 dmax=... nodes=... leaves=... found=... D=[...]
        if len(p) < 7:
            print("repair: SHORT LINE %d in %s" % (n, fn), file=sys.stderr)
            return 1
        key = (int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), int(p[6]))
        if key in keys:
            print("repair: DUPLICATE KEY %s in %s" % (key, fn), file=sys.stderr)
            return 1
        keys.add(key)
    print("repair: %s lines=%d unique=%d removed_partial_bytes=%d" % (fn, n, len(keys), removed))
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Lightweight exact progress summary of CASE12 shard outputs (no floats)."""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
NUM_SHARDS = 48
PAT = re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def main():
    rows = [ln for ln in open(os.path.join(PKG, "data", "k12_forced_cases_search.txt")) if ln.strip()]
    exp = [0] * NUM_SHARDS
    for i in range(len(rows)):
        exp[i % NUM_SHARDS] += 1
    seen = set()
    tot_nodes = 0
    tot_lines = 0
    complete_shards = 0
    partial_shards = 0
    untouched = 0
    total_capped = 0
    for si in range(NUM_SHARDS):
        fn = os.path.join(PKG, "outputs", "shards", "shard_%02d_of_%d.txt" % (si, NUM_SHARDS))
        n = 0
        nodes = 0
        capped = 0
        if os.path.exists(fn):
            for ln in open(fn):
                s = ln.rstrip("\n")
                if not s:
                    continue
                m = PAT.match(s)
                if not m:
                    print("BAD LINE in", fn, repr(s[:120]))
                    return 1
                k = tuple(map(int, m.groups()[:6]))
                if k in seen:
                    print("DUPLICATE KEY", k, "in", fn)
                    return 1
                seen.add(k)
                nodes += int(m.group(8))
                if m.group(9) != "0" or m.group(10) != "0":
                    print("NONZERO leaves/found", k, m.group(9), m.group(10))
                    return 1
                if "CAPPED" in m.group(12):
                    capped += 1
                    total_capped += 1
                n += 1
        tot_nodes += nodes
        tot_lines += n
        if n == exp[si]:
            complete_shards += 1
        elif n == 0:
            untouched += 1
        else:
            partial_shards += 1
    print("PROGRESS lines=%d unique=%d residual=%d shards_complete=%d/48 partial=%d untouched=%d nodes=%d capped=%d" %
          (tot_lines, len(seen), len(rows) - len(seen), complete_shards, partial_shards, untouched, tot_nodes, total_capped))
    return 0


if __name__ == "__main__":
    sys.exit(main())

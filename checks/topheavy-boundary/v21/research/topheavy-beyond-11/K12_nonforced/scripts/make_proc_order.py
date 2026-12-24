#!/usr/bin/env python3
"""Deterministic processing-order files within each fixed shard.

Shard membership remains the verified canonical contiguous split produced by
split_shards.py (order key (tau, nallow, idx)).  Processing order within a
shard is reordered cheap-first using an integer bucket priority derived from
nallow (empirical from completed K=12 shards 0-2 plus K=11 observations):
  bucket priority 0: nallow > 20
  priority 1: 11 <= nallow <= 20
  priority 2: 6 <= nallow <= 10
  priority 3: nallow <= 1
  priority 4: 3 <= nallow <= 5
  priority 5: nallow == 2
Tie-break (tau, nallow, canonical idx) ascending.
Only the processing order changes; output validity depends only on exact
search per key, not on order.  Files: work/shards/proc_XX_of_32.txt.
"""
import hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
K = 12
S = 32

def prio(na):
    if na > 20: return 0
    if na >= 11: return 1
    if na >= 6: return 2
    if na <= 1: return 3
    if na >= 3: return 4
    return 5  # na == 2

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()

def main():
    sf = os.path.join(PKG, "work", "shards")
    man = json.load(open(os.path.join(sf, "manifest.json")))
    assert man["shards"] == S
    for b in man["blocks"]:
        s = b["shard"]
        fn = os.path.join(sf, "cases_%02d_of_%d.txt" % (s, S))
        rows = []
        for ln in open(fn):
            if not ln.strip(): continue
            p = ln.split()
            a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
            m = K + 1 + a2 + a3 + a4 + p4
            tau = m - rho
            # stable tie: canonical key fields
            rows.append((prio(na), tau, na, a2, a3, a4, de, rho, p4, ln))
        rows.sort()
        out = os.path.join(sf, "proc_%02d_of_%d.txt" % (s, S))
        with open(out, "w") as f:
            for r in rows: f.write(r[-1].rstrip("\n") + "\n")
        b["proc_count"] = len(rows)
        b["proc_sha256"] = sha(out)
    with open(os.path.join(sf, "manifest.json"), "w") as f:
        json.dump(man, f, indent=1, sort_keys=True); f.write("\n")
    print("PROC_OK shards=%d" % S)
    return 0

if __name__ == "__main__":
    sys.exit(main())

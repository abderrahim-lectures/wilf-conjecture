#!/usr/bin/env python3
"""Deterministic cost-ordered contiguous shard split for K=12 nonforced cases.

Canonical cases file: data/k12_nonforced_cases.txt (348,219 rows, index idx).
Deterministic order key for a row: (tau, nallow, idx), where
  m = K+1+a2+a3+a4+p4 = 13+a2+a3+a4+p4, tau = m - rho.
Sort all rows by this key -> order[0..N-1] (list of canonical idx).
Split into NUM_SHARDS contiguous blocks; first N%S shards have ceil(N/S) rows.
Each shard file work/shards/cases_XX_of_S.txt contains its rows in sorted order.
Verifier recomputes this exact split from the canonical cases file.
"""
import hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
K = 12
N_SHARDS = 32

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()

def main():
    S = N_SHARDS
    for i, a in enumerate(sys.argv):
        if a == "--shards":
            S = int(sys.argv[i + 1])
    cf = os.path.join(PKG, "data", "k12_nonforced_cases.txt")
    lines = []
    keys = []
    with open(cf) as f:
        for idx, ln in enumerate(f):
            p = ln.split()
            if not p:
                continue
            a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
            m = K + 1 + a2 + a3 + a4 + p4
            tau = m - rho
            lines.append(ln.rstrip("\n"))
            keys.append((tau, na, idx))
    N = len(lines)
    assert N == 348219, N
    order = sorted(range(N), key=lambda i: keys[i])
    base, rem = divmod(N, S)
    outdir = os.path.join(PKG, "work", "shards")
    os.makedirs(outdir, exist_ok=True)
    manifest = {"N": N, "shards": S, "base": base, "rem": rem,
                "order_key": "(tau, nallow, idx)",
                "canonical_cases_sha256": sha(cf), "blocks": []}
    h = hashlib.sha256()
    for i in order:
        h.update((str(i) + "\n").encode())
    manifest["order_sha256"] = h.hexdigest()
    pos = 0
    for s in range(S):
        sz = base + (1 if s < rem else 0)
        block = order[pos:pos + sz]
        assert len(block) == sz
        pos += sz
        fn = os.path.join(outdir, "cases_%02d_of_%d.txt" % (s, S))
        with open(fn, "w") as f:
            for idx in block:
                f.write(lines[idx] + "\n")
        manifest["blocks"].append({"shard": s, "count": sz,
                                   "first_idx": block[0] if block else None,
                                   "last_idx": block[-1] if block else None,
                                   "cases_sha256": sha(fn)})
    assert pos == N
    with open(os.path.join(outdir, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=1, sort_keys=True)
        f.write("\n")
    print("SPLIT_OK N=%d shards=%d base=%d rem=%d order_sha256=%s" %
          (N, S, base, rem, manifest["order_sha256"]))
    return 0

if __name__ == "__main__":
    sys.exit(main())

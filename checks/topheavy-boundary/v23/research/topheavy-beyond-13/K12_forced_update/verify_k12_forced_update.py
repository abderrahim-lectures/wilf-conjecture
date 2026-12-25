#!/usr/bin/env python3
"""Exact verifier for the updated K=12 forced-both wall (106,675/116,858).

Reads the previous-swarm package .ultramath/smy1s4cae/m8/K12_forced/ in place
(read-only), pins engine/data/cases hashes, validates every CASE12 output line
(grammar, deterministic shard membership idx%48, dmax=0, D length 13, sum(D)=
nodes, leaves=found=0, no CAPPED, no duplicates/foreign keys), and writes
logs/k12_forced_update_certificate.json with exact integer counts and SHA-256.
No floating point is used.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
SRC = os.path.join(REPO, ".ultramath", "smy1s4cae", "m8", "K12_forced")
NUM_SHARDS = 48
TOTAL = 116858
EXPECTED_DONE = 106675
EXPECTED_RESIDUAL = 10183
EXPECTED_NODES = 75898331
EXPECTED_CANON = "8f200f7717421ec27ba9b278958d61b299e1c5b40464b0ddb36c7054a3b6471a"
PIN = {
 "scripts/search_k12_gen.cpp": "34734fa13b5f88e431fc68b7882f373e43b73f34cf6e0e30200b96c89c0f8c1c",
 "bin/search_k12_gen": "0a9764b4771850dfb3fe03e3ac3f062fe6a03b96c61ee103b6622396cc2adbc1",
 "data/k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
 "data/k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
 "data/k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
 "data/k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
 "data/k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
 "data/k12_forced_cases_search.txt": "3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18",
}
PAT = re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def main():
    for rel, h in PIN.items():
        got = sha(os.path.join(SRC, rel))
        if got != h: raise SystemExit(f"PIN_FAIL {rel} {got}")
    rows = [ln.split() for ln in open(os.path.join(SRC, "data/k12_forced_cases_search.txt")) if ln.strip()]
    if len(rows) != TOTAL: raise SystemExit("case count")
    keys = []; key_idx = {}
    exp = [0] * NUM_SHARDS
    for i, q in enumerate(rows):
        if len(q) != 9 or q[0] != "forced": raise SystemExit("case line shape")
        key = tuple(map(int, q[1:7]))
        if key in key_idx: raise SystemExit("duplicate case key")
        key_idx[key] = i; keys.append(key); exp[i % NUM_SHARDS] += 1
    saved = {}; seen = {}; shard_stats = []; total_nodes = 0
    for si in range(NUM_SHARDS):
        fn = os.path.join(SRC, "outputs", "shards", f"shard_{si:02d}_of_{NUM_SHARDS}.txt")
        n = nodes_s = 0
        for ln in open(fn):
            s = ln.rstrip("\n")
            if not s: continue
            m = PAT.match(s)
            if not m: raise SystemExit(f"bad grammar {fn}")
            key = tuple(map(int, m.groups()[:6]))
            dmax = int(m.group(7)); nd = int(m.group(8))
            lv = int(m.group(9)); fd = int(m.group(10))
            D = [int(x) for x in m.group(11).split(",")]
            tail = m.group(12)
            if dmax != 0 or lv != 0 or fd != 0 or "CAPPED" in tail: raise SystemExit(f"nonzero/capped {key}")
            if len(D) != 13 or D[0] != 1 or sum(D) != nd: raise SystemExit(f"D identity {key}")
            if key in seen or key not in key_idx or key_idx[key] % NUM_SHARDS != si:
                raise SystemExit(f"key/shard error {key}")
            seen[key] = si; saved[key] = s; nodes_s += nd; n += 1
        if n > exp[si]: raise SystemExit(f"shard overfull {si}")
        shard_stats.append({"shard": si, "expected": exp[si], "done": n,
                            "residual": exp[si] - n, "nodes": nodes_s,
                            "complete": n == exp[si], "sha256": sha(fn)})
        total_nodes += nodes_s
    h = hashlib.sha256()
    for key in keys:
        if key in saved: h.update((saved[key] + "\n").encode())
    canon = h.hexdigest()
    if len(seen) != EXPECTED_DONE or TOTAL - len(seen) != EXPECTED_RESIDUAL:
        raise SystemExit(f"counts {len(seen)}")
    if total_nodes != EXPECTED_NODES: raise SystemExit(f"nodes {total_nodes}")
    if canon != EXPECTED_CANON: raise SystemExit(f"canon {canon}")
    for st in shard_stats:
        if st["complete"]: raise SystemExit(f"unexpected complete shard {st['shard']}")
    cert = {
        "campaign": "K=12 forced-both updated wall",
        "total_cases": TOTAL, "num_shards": NUM_SHARDS,
        "unique_completed": len(seen), "residual": TOTAL - len(seen),
        "nodes": total_nodes, "leaves": 0, "found": 0, "capped": 0,
        "complete": False, "complete_shards": 0,
        "partial_shards": NUM_SHARDS, "untouched_shards": 0,
        "canonical_case_order_sha256": canon,
        "case_file_sha256": PIN["data/k12_forced_cases_search.txt"],
        "source_sha256": PIN["scripts/search_k12_gen.cpp"],
        "binary_sha256": PIN["bin/search_k12_gen"],
        "shards": shard_stats,
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs/k12_forced_update_certificate.json"), "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True); f.write("\n")
    print(f"K12_FORCED_UPDATE_WALL unique_completed={len(seen)} residual={TOTAL-len(seen)} "
          f"nodes={total_nodes} leaves=0 found=0 capped=0 canonical={canon}")

if __name__ == "__main__":
    main()

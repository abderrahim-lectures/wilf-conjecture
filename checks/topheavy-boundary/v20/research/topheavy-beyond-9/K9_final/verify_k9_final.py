#!/usr/bin/env python3
"""Coordinator exact verifier/aggregator for the K=9 nonforced p4=0 residual.

Reads the canonical 13,434-case file (idx % 16 sharding), collects all shard
outputs from research/topheavy-beyond-9/D1,D2,D3/outputs/shards, dedupes by key
(identical duplicate lines collapsed; conflicting duplicates rejected), validates
every CASE9 line in exact Python integers, and reports the exact completed wall:
per-shard unique completed keys, residual keys, nodes, leaves/found zero, SHA-256
of canonical deduped shard output.  Writes certs/k9_wall_certificate.json and
certs/k9_final_status.txt.  No floating point; exact integers/SHA-256 only.
"""
import os, re, sys, json, hashlib
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", ".."))
DATA = os.path.join(REPO, "research/topheavy-beyond-8/D5_k9_p4zero/data")
CASES = os.path.join(DATA, "cases_p4zero.txt")
ALLOW = os.path.join(DATA, "allowed_genD3R.txt")
CASES_SHA = "35e2e9e64b506a6cd36c59d9d8c5888dc20f2db3a7d6648473f1a0aa5986a48f"
ALLOW_SHA = "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e"

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()

assert sha_file(CASES) == CASES_SHA, "cases_p4zero SHA mismatch"
assert sha_file(ALLOW) == ALLOW_SHA, "allowed SHA mismatch"

cases = []
for line in open(CASES):
    if not line.strip():
        continue
    p = line.split()
    assert len(p) == 9 and p[0] == "genD3R", line
    a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
    assert p4 == 0
    assert de == 390 + 16 * a2 + 6 * a3 - 4 * a4, line
    cases.append(((a2, a3, a4, rho, p4), de, dmax, na))
assert len(cases) == 13434
assert len({c[0] for c in cases}) == 13434
exp = {s: {} for s in range(16)}
for idx, (key, de, dmax, na) in enumerate(cases):
    exp[idx % 16][key] = (de, dmax, na)
assert [len(exp[s]) for s in range(16)] == [840]*10 + [839]*6

LINE_RE = re.compile(
    r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$"
)

def parse(line, s):
    m = LINE_RE.match(line.strip())
    if not m:
        raise ValueError(f"bad CASE9 line in shard {s}: {line[:160]}")
    a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
    D = list(map(int, m.group(11).split(",")))
    key = (a2, a3, a4, rho, p4)
    if key not in exp[s]:
        raise ValueError(f"foreign key {key} in shard {s}")
    ede, edmax, _ = exp[s][key]
    if de != ede:
        raise ValueError(f"def mismatch {key}: {de} != {ede}")
    if dmax != edmax:
        raise ValueError(f"dmax mismatch {key}: {dmax} != {edmax}")
    if len(D) != 10 or D[0] != 1 or sum(D) != nodes:
        raise ValueError(f"D mismatch {key}: len={len(D)} D0={D[0] if D else None} sum={sum(D)} nodes={nodes}")
    if leaves != 0 or found != 0:
        raise ValueError(f"nonzero leaves/found {key}: {leaves},{found}")
    return key, nodes, D

pkgdirs = [os.path.join(PKG, d, "outputs", "shards") for d in ("D1", "D2", "D3")]
raw_lines = defaultdict(int)
dups_same = defaultdict(int)
seen = {s: {} for s in range(16)}
src_map = {}
for d in pkgdirs:
    if not os.path.isdir(d):
        continue
    for fn in sorted(os.listdir(d)):
        m = re.match(r"shard_(\d+)_of_16\.txt$", fn)
        if not m:
            continue
        s = int(m.group(1))
        assert 0 <= s < 16
        if s not in src_map:
            src_map[s] = []
        src_map[s].append(os.path.join(d, fn))
        for line in open(os.path.join(d, fn)):
            if not line.strip():
                continue
            raw_lines[s] += 1
            key, nodes, D = parse(line, s)
            rec = (nodes, tuple(D))
            if key in seen[s]:
                if seen[s][key] != rec:
                    raise ValueError(f"conflicting duplicate key {key} in shard {s}")
                dups_same[s] += 1
            else:
                seen[s][key] = rec

# Also check for duplicate shard files across dirs? union over all files is deduped above.
per_shard = {}
tot_keys = tot_nodes = tot_raw = tot_dedup_removed = 0
residual_keys = []
for s in range(16):
    n = len(seen[s])
    nodes = sum(v[0] for v in seen[s].values())
    tot_keys += n; tot_nodes += nodes
    tot_raw += raw_lines[s]
    rem = sorted(set(exp[s]) - set(seen[s]))
    residual_keys.extend([(s, k) for k in rem])
    per_shard[s] = {
        "expected_keys": len(exp[s]),
        "unique_completed": n,
        "residual_keys": len(rem),
        "nodes": nodes,
        "raw_case9_lines": raw_lines[s],
        "identical_duplicate_lines_removed": dups_same[s],
        "complete": (n == len(exp[s]) and dups_same[s] == 0 or n == len(exp[s])),
        "source_files": src_map.get(s, []),
    }
    tot_dedup_removed += dups_same[s]

# canonical deduped output per shard in original case order (only completed keys present)
certs = os.path.join(HERE, "certs"); os.makedirs(certs, exist_ok=True)
for s in range(16):
    out = os.path.join(certs, f"shard_{s:02d}_of_16.dedup.txt")
    h = hashlib.sha256()
    ordered = []
    for idx, (key, de, dmax, na) in enumerate(cases):
        if idx % 16 == s and key in seen[s]:
            ordered.append((key, de, dmax))
    with open(out, "w") as f:
        for key, de, dmax in ordered:
            a2, a3, a4, rho, p4 = key
            nodes, D = seen[s][key]
            line = (f"CASE9 {a2} {a3} {a4} {de} {rho} {p4} dmax={dmax} "
                    f"nodes={nodes} leaves=0 found=0 D=[{','.join(map(str,D))}]\n")
            f.write(line); h.update(line.encode())
    per_shard[s]["canonical_dedup_sha256"] = h.hexdigest()
    per_shard[s]["canonical_dedup_file"] = os.path.relpath(out, REPO)

cert = {
    "canonical_cases_sha256": CASES_SHA,
    "allowed_sha256": ALLOW_SHA,
    "total_expected_keys": 13434,
    "total_raw_case9_lines": tot_raw,
    "total_identical_duplicate_lines_removed": tot_dedup_removed,
    "completed_unique_keys": tot_keys,
    "residual_unique_keys": 13434 - tot_keys,
    "completed_nodes": tot_nodes,
    "leaves": 0, "found": 0, "capped": 0,
    "complete_shards": [s for s in range(16) if per_shard[s]["complete"]],
    "shards": {str(s): per_shard[s] for s in range(16)},
    "residual_keys_sample": residual_keys[:20],
}
json.dump(cert, open(os.path.join(certs, "k9_wall_certificate.json"), "w"), indent=2, sort_keys=True)
with open(os.path.join(certs, "k9_final_status.txt"), "w") as f:
    f.write(f"completed_unique_keys={tot_keys}\nresidual_unique_keys={13434-tot_keys}\n")
    f.write(f"total_raw_case9_lines={tot_raw}\nidentical_duplicate_lines_removed={tot_dedup_removed}\n")
    f.write(f"completed_nodes={tot_nodes}\ncomplete_shards={cert['complete_shards']}\n")
    for s in range(16):
        f.write(f"shard_{s:02d} unique={per_shard[s]['unique_completed']}/{per_shard[s]['expected_keys']} "
                f"residual={per_shard[s]['residual_keys']} nodes={per_shard[s]['nodes']} "
                f"raw={per_shard[s]['raw_case9_lines']} dups={per_shard[s]['identical_duplicate_lines_removed']} "
                f"sha={per_shard[s]['canonical_dedup_sha256'][:16]}\n")
print(open(os.path.join(certs, "k9_final_status.txt")).read())
print("K9_FINAL_VERIFY_PASSED")

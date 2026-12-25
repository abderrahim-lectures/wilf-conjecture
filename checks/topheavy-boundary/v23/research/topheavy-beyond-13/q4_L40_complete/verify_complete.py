#!/usr/bin/env python3
"""Exact verifier for the completed q=4, |L|=40 cell search (3343/3343 rows).

Combines:
  * the 83 already accepted shard logs (shards 01..83, rows 40..3342) from
    research/topheavy-beyond-12/D_q4_L40/results/search_shards (read-only);
  * exact single-row search logs for the 40 previously residual rows 0..39:
    rows 0..22, 24..27, 29..39 from .ultramath/smy29yzus/m8/search_residual/rows
    and rows 23,28 from research/topheavy-beyond-13/q4_L40_residual/rows
    (same exact binary build/search_q4, same width-feasible input).
It strict-parses every log (ROW/DONE grammar, ranges, sums, zero
leaves/valid/found), verifies full 3343-row coverage without overlap, and
computes the exact total node count and canonical full-row SHA-256.  No
floating point is used.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
BASE = os.path.join(REPO, "research", "topheavy-beyond-12", "D_q4_L40")
SHARDS = os.path.join(BASE, "results", "search_shards")
M8ROWS = os.path.join(REPO, ".ultramath", "smy29yzus", "m8", "search_residual", "rows")
OURROWS = os.path.join(REPO, "research", "topheavy-beyond-13", "q4_L40_residual", "rows")
OUT = os.path.join(HERE, "results")
N = 3343
ROW_RE = re.compile(r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
DONE_RE = re.compile(r"^DONE q=4 mode=1 rows=(\d+) start=(\d+) end=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")

def parse_row_log(p, i):
    rows = []; done = None
    for ln in open(p):
        s = ln.strip()
        if not s: continue
        m = ROW_RE.match(s)
        if m:
            if rows: raise SystemExit(f"multiple ROW lines in {p}")
            rows.append(tuple(map(int, m.groups())))
            continue
        m = DONE_RE.match(s)
        if m:
            if done is not None: raise SystemExit(f"multiple DONE in {p}")
            done = tuple(map(int, m.groups()))
            continue
        raise SystemExit(f"bad line in {p}: {s[:80]}")
    if len(rows) != 1 or done is None: raise SystemExit(f"row log shape {p}")
    idx, nodes, leaves, valid, found = rows[0]
    r, st, en, dn, dl, dv, df = done
    if (idx, r, st, en) != (i, 1, i, i + 1) or (nodes, leaves, valid, found) != (dn, dl, dv, df):
        raise SystemExit(f"row log mismatch {p}: {rows[0]} {done}")
    if leaves or valid or found: raise SystemExit(f"nonzero in {p}")
    return nodes

def parse_shard_log(p, si, start, end):
    rows = {}; done = None
    for ln in open(p):
        s = ln.strip()
        if not s: continue
        m = ROW_RE.match(s)
        if m:
            idx, nodes, leaves, valid, found = map(int, m.groups())
            if idx in rows: raise SystemExit(f"dup row {idx} in {p}")
            rows[idx] = (nodes, leaves, valid, found)
            continue
        m = DONE_RE.match(s)
        if m:
            if done is not None: raise SystemExit(f"dup DONE in {p}")
            done = tuple(map(int, m.groups()))
            continue
        raise SystemExit(f"bad line {p}: {s[:80]}")
    if done is None or sorted(rows) != list(range(start, end)):
        raise SystemExit(f"shard coverage {p}")
    r, st, en, nodes, leaves, valid, found = done
    if (r, st, en) != (end - start, start, end): raise SystemExit(f"shard range {p}")
    for k, pos in (("nodes", 0), ("leaves", 1), ("valid", 2), ("found", 3)):
        if sum(v[pos] for v in rows.values()) != done[3 + pos]:
            raise SystemExit(f"shard sum {k} {p}")
    if leaves or valid or found: raise SystemExit(f"nonzero shard {p}")
    for v in rows.values():
        if v[1] or v[2] or v[3]: raise SystemExit(f"nonzero row in {p}")
    return rows, nodes

def find_row_log(i):
    name = f"row_{i:03d}.log"
    for d in (OURROWS, M8ROWS):
        p = os.path.join(d, name)
        if os.path.exists(p): return p
    raise SystemExit(f"missing row log {i}")

def main():
    global_nodes = {}
    row_nodes = {}
    for i in range(40):
        p = find_row_log(i)
        nodes = parse_row_log(p, i)
        global_nodes[i] = nodes; row_nodes[i] = nodes
    shard_stats = []
    for si in range(1, 84):
        start = si * 40; end = min(N, start + 40)
        p = os.path.join(SHARDS, f"shard_{si:02d}_{start}_{end}.log")
        rows, nodes = parse_shard_log(p, si, start, end)
        for i, v in rows.items():
            if i in global_nodes: raise SystemExit(f"overlap {i}")
            global_nodes[i] = v[0]
        shard_stats.append({"shard": si, "start": start, "end": end,
                            "nodes": nodes, "sha256": hashlib.sha256(open(p,"rb").read()).hexdigest()})
    if sorted(global_nodes) != list(range(N)):
        raise SystemExit(f"coverage {len(global_nodes)}")
    total_nodes = sum(global_nodes.values())
    # canonical full row stream and SHA
    h = hashlib.sha256()
    for i in range(N):
        h.update(f"ROW {i} nodes={global_nodes[i]} leaves=0 valid=0 found=0\n".encode())
    canon_sha = h.hexdigest()
    # artifact outputs
    os.makedirs(OUT, exist_ok=True)
    sh0 = os.path.join(OUT, "shard_00_0_40.log")
    with open(sh0, "w") as f:
        for i in range(40):
            f.write(f"ROW {i} nodes={row_nodes[i]} leaves=0 valid=0 found=0\n")
        f.write(f"DONE q=4 mode=1 rows=40 start=0 end=40 nodes={sum(row_nodes.values())} leaves=0 valid=0 found=0\n")
    canonp = os.path.join(OUT, "search_canonical.log")
    with open(canonp, "w") as f:
        for i in range(N):
            f.write(f"ROW {i} nodes={global_nodes[i]} leaves=0 valid=0 found=0\n")
        f.write(f"DONE q=4 mode=1 rows={N} nodes={total_nodes} leaves=0 valid=0 found=0\n")
    cert = {"complete": True, "rows": N, "total_nodes": total_nodes,
            "leaves": 0, "valid": 0, "found": 0,
            "canonical_row_sha256": canon_sha,
            "canonical_full_log_sha256": hashlib.sha256(open(canonp,"rb").read()).hexdigest(),
            "shard00_nodes": sum(row_nodes.values()),
            "row_nodes": {str(i): row_nodes[i] for i in range(40)},
            "shards_01_83": shard_stats}
    with open(os.path.join(OUT, "search_certificate_complete.json"), "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True); f.write("\n")
    print(f"Q4_L40_COMPLETE_SEARCH rows={N} nodes={total_nodes} leaves=0 valid=0 found=0 "
          f"canonical_row_sha256={canon_sha} canonical_full_log_sha256={cert['canonical_full_log_sha256']}")

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact verifier for the q=4, |L|=40 cell search state.

Validates:
  * the pinned width-feasible input (3,343 rows) and search binary/source hashes;
  * the 83 accepted shard logs (rows 40..3342) from
    research/topheavy-beyond-12/D_q4_L40/results/search_shards;
  * exact single-row logs for residual rows 0..39 found in priority order
    (this package's m8 copy, q4_L40_residual/rows, .ultramath/smy29yzus/m8).

If all 40 residual rows are present, the search is COMPLETE (84 shards /
3,343 rows): prints Q4_L40_COMPLETE_SEARCH and writes
results/search_certificate_complete.json, search_canonical.log, shard_00_0_40.log.
If row 28 (and only row 28) is missing, prints the exact pinned partial wall
Q4_L40_PARTIAL_WALL (3,342/3,343 rows, 17,513,209,712 nodes, canonical
partial SHA 77b4752b...) and writes results/search_certificate_partial.json.

Every assertion uses exact Python int / SHA-256 only.  No floating point.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
BASE = os.path.join(REPO, "research", "topheavy-beyond-12", "D_q4_L40")
SHARDS = os.path.join(BASE, "results", "search_shards")
M8PKG = os.path.join(REPO, "research", "topheavy-beyond-13", "m8_q4_L40_K12")
M8ROWS = os.path.join(REPO, ".ultramath", "smy29yzus", "m8", "search_residual", "rows")
OURROWS = os.path.join(REPO, "research", "topheavy-beyond-13", "q4_L40_residual", "rows")
COPYROWS = os.path.join(M8PKG, "search_residual", "rows")
ROWDIRS = (COPYROWS, OURROWS, M8ROWS)
OUT = os.path.join(HERE, "results")
N = 3343
EXPECT = {
    "full_rows": 13221060,
    "full_sha": "af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2",
    "width_feas_sha": "db08f59d061acdc242390f70e2aa5ccd40e53ebc2d571ab58a20c6e2fc9685bb",
    "search_bin_sha": "70b2f5a49fab3127c5e222fee7477399a3b59225f535b61e0ca2f8cbffebf8c6",
    "search_src_sha": "105dba4832987840a6551e36c878187063dbf6a7f6875bb6411a1d98b37ba200",
    "partial_rows": 3342,
    "partial_nodes": 17513209712,
    "partial_sha": "77b4752ba0b6c0c366d0d524b8df48392d52728fc4e32499bca12d37484e6677",
    "partial_missing": [28],
    "row23_nodes": 272886119,
}
ROW_RE = re.compile(r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
DONE_RE = re.compile(r"^DONE q=4 mode=1 rows=(\d+) start=(\d+) end=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")

def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

def check_pins():
    wf = os.path.join(M8PKG, "data", "q4_L40_width_feasible.txt")
    sb = os.path.join(M8PKG, "build", "search_q4")
    ss = os.path.join(M8PKG, "src", "search_q4.cpp")
    for label, p, key in (("width_feasible", wf, "width_feas_sha"),
                          ("search_q4", sb, "search_bin_sha"),
                          ("search_q4.cpp", ss, "search_src_sha")):
        if not os.path.exists(p):
            raise SystemExit(f"missing {label}: {p}")
        got = sha_file(p)
        if got != EXPECT[key]:
            raise SystemExit(f"pin mismatch {label}: {got} != {EXPECT[key]}")
    return wf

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
    for d in ROWDIRS:
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return None

def main():
    wf = check_pins()
    row_nodes = {}; missing = []
    for i in range(40):
        p = find_row_log(i)
        if p is None:
            missing.append(i)
            continue
        row_nodes[i] = parse_row_log(p, i)
    if 23 in row_nodes and row_nodes[23] != EXPECT["row23_nodes"]:
        raise SystemExit(f"row 23 nodes {row_nodes[23]} != pinned {EXPECT['row23_nodes']}")
    global_nodes = dict(row_nodes)
    shard_stats = []
    for si in range(1, 84):
        start = si * 40; end = min(N, start + 40)
        p = os.path.join(SHARDS, f"shard_{si:02d}_{start}_{end}.log")
        rows, nodes = parse_shard_log(p, si, start, end)
        for i, v in rows.items():
            if i in global_nodes: raise SystemExit(f"overlap {i}")
            global_nodes[i] = v[0]
        shard_stats.append({"shard": si, "start": start, "end": end,
                            "nodes": nodes, "sha256": sha_file(p)})
    os.makedirs(OUT, exist_ok=True)
    canonical_partial = (len(global_nodes) == EXPECT["partial_rows"]
                         and sorted(missing) == EXPECT["partial_missing"])
    complete = (not missing and sorted(global_nodes) == list(range(N)))
    if complete:
        total_nodes = sum(global_nodes.values())
        h = hashlib.sha256()
        for i in range(N):
            h.update(f"ROW {i} nodes={global_nodes[i]} leaves=0 valid=0 found=0\n".encode())
        canon_sha = h.hexdigest()
        sh0 = os.path.join(OUT, "shard_00_0_40.log")
        with open(sh0, "w") as f:
            for i in range(40):
                f.write(f"ROW {i} nodes={row_nodes[i]} leaves=0 valid=0 found=0\n")
            f.write(f"DONE q=4 mode=1 rows=40 start=0 end=40 nodes={sum(row_nodes.values())} "
                    f"leaves=0 valid=0 found=0\n")
        canonp = os.path.join(OUT, "search_canonical.log")
        with open(canonp, "w") as f:
            for i in range(N):
                f.write(f"ROW {i} nodes={global_nodes[i]} leaves=0 valid=0 found=0\n")
            f.write(f"DONE q=4 mode=1 rows={N} nodes={total_nodes} leaves=0 valid=0 found=0\n")
        cert = {"complete": True, "rows": N, "total_nodes": total_nodes,
                "leaves": 0, "valid": 0, "found": 0,
                "canonical_row_sha256": canon_sha,
                "canonical_full_log_sha256": sha_file(canonp),
                "shard00_nodes": sum(row_nodes.values()),
                "row_nodes": {str(i): row_nodes[i] for i in range(40)},
                "shards_01_83": shard_stats,
                "pins": EXPECT}
        # optional exact branch-decomposition cross-check for row 28
        bdir = os.path.join(M8PKG, "search_residual", "row28_branches")
        bfiles = [os.path.join(bdir, f"branch_{r:02d}.json") for r in range(1, 50)]
        if all(os.path.exists(p) for p in bfiles):
            seen = set(); bnodes = 0
            for r, p in enumerate(bfiles, 1):
                rec = json.load(open(p))
                if (rec.get("row"), rec.get("r"), rec.get("rstar")) != (28, r, 49):
                    raise SystemExit(f"bad branch record {p}")
                if rec.get("leaves") or rec.get("valid") or rec.get("found"):
                    raise SystemExit(f"nonzero branch {p}")
                if r in seen: raise SystemExit("dup branch")
                seen.add(r); bnodes += int(rec["nodes"])
            if bnodes != row_nodes[28]:
                raise SystemExit(f"branch sum {bnodes} != row28 nodes {row_nodes[28]}")
            cert["row28_branch_decomposition"] = {
                "branches": 49, "nodes_sum": bnodes, "exact_match": True,
                "branch_json_sha256": sha_file(os.path.join(bdir, "branch_01.json")),
            }
        with open(os.path.join(OUT, "search_certificate_complete.json"), "w") as f:
            json.dump(cert, f, indent=1, sort_keys=True); f.write("\n")
        print(f"Q4_L40_COMPLETE_SEARCH rows={N} nodes={total_nodes} leaves=0 valid=0 found=0 "
              f"canonical_row_sha256={canon_sha} "
              f"canonical_full_log_sha256={cert['canonical_full_log_sha256']}")
        return 0
    # partial wall
    total_nodes = sum(global_nodes.values())
    h = hashlib.sha256()
    for i in sorted(global_nodes):
        h.update(f"ROW {i} nodes={global_nodes[i]} leaves=0 valid=0 found=0\n".encode())
    canon_sha = h.hexdigest()
    if not canonical_partial:
        print(f"Q4_L40_UNEXPECTED_PARTIAL present={len(global_nodes)} missing={missing} "
              f"nodes={total_nodes} sha256={canon_sha}")
        return 1
    if total_nodes != EXPECT["partial_nodes"] or canon_sha != EXPECT["partial_sha"]:
        raise SystemExit(f"partial wall mismatch nodes={total_nodes} sha={canon_sha}")
    cert = {"complete": False, "rows": EXPECT["partial_rows"], "total_rows": N,
            "residual_rows": [28], "total_nodes": total_nodes,
            "leaves": 0, "valid": 0, "found": 0,
            "partial_row_sha256": canon_sha,
            "row_nodes": {str(i): row_nodes[i] for i in range(40) if i in row_nodes},
            "shards_01_83": shard_stats,
            "pins": EXPECT}
    with open(os.path.join(OUT, "search_certificate_partial.json"), "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True); f.write("\n")
    print(f"Q4_L40_PARTIAL_WALL completed_rows={EXPECT['partial_rows']}/{N} "
          f"nodes={total_nodes} leaves=0 valid=0 found=0 "
          f"residual_rows=1 residual=[28] partial_row_sha256={canon_sha} NOT_AN_EXCLUSION")
    return 0

if __name__ == "__main__":
    sys.exit(main())

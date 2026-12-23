#!/usr/bin/env python3
"""Exact aggregate audit of the sharded (q=7,|L|=42) pruned search logs.

Reads the canonical signature list (line count, SHA-256), and every
logs/shards/search_sNNN.out DONE line.  In default full mode requires:
  - contiguous shards s000..s{N-1}, chunk size 50000 lines except last;
  - each DONE line has q=7 and rows equal to its deterministic chunk size;
  - leaves=valid=found=0 in every shard;
  - exact integer sums of rows and nodes.
With --partial (or allow_partial=True) it audits the longest completed
prefix s000..s{k-1} and reports the exact wall (completed/total shards).
All arithmetic is Python integer arithmetic (exact).
"""
import argparse, hashlib, json, os, re, sys

CHUNK = 50000
LIST_SHA = "2cc41a618fd59ae939e6d150625c91078ddf45d12f5e4cb89c8911b65639dbf2"
LIST_ROWS = 9865026
DONE_RE = re.compile(
    r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$")

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def line_count(path):
    n = 0
    with open(path, "rb") as f:
        for line in f:
            if line.strip():
                n += 1
    return n

def parse_log(path):
    rows = []
    with open(path) as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            m = DONE_RE.match(line)
            if m:
                rows.append(tuple(map(int, m.groups())))
    return rows

def audit_shards(list_path, shard_dir, chunk=CHUNK, check_sha=True, allow_partial=False):
    nrows = line_count(list_path)
    lsha = sha256_file(list_path)
    if check_sha and lsha != LIST_SHA:
        raise RuntimeError(f"list SHA mismatch: {lsha} != {LIST_SHA}")
    if check_sha and nrows != LIST_ROWS:
        raise RuntimeError(f"list row count mismatch: {nrows} != {LIST_ROWS}")
    nsh = (nrows + chunk - 1) // chunk
    total = dict(rows=0, nodes=0, leaves=0, valid=0, found=0)
    per = []
    completed = 0
    for i in range(nsh):
        name = f"s{i:03d}"
        exp_rows = min(chunk, nrows - i * chunk)
        log = os.path.join(shard_dir, f"search_{name}.out")
        if not os.path.exists(log):
            if allow_partial:
                break
            raise RuntimeError(f"missing shard log {log}")
        done = parse_log(log)
        if len(done) != 1:
            raise RuntimeError(f"shard {name}: expected one DONE line, got {len(done)}")
        q, rows, nodes, leaves, valid, found = done[0]
        if q != 7 or rows != exp_rows:
            raise RuntimeError(f"shard {name}: bad q/rows {q}/{rows} expected 7/{exp_rows}")
        if leaves != 0 or valid != 0 or found != 0:
            raise RuntimeError(f"shard {name}: nonzero leaves/valid/found {leaves}/{valid}/{found}")
        total["rows"] += rows
        total["nodes"] += nodes
        total["leaves"] += leaves
        total["valid"] += valid
        total["found"] += found
        per.append(dict(shard=name, rows=rows, nodes=nodes, leaves=leaves,
                        valid=valid, found=found))
        completed += 1
    if not allow_partial and total["rows"] != nrows:
        raise RuntimeError(f"row sum {total['rows']} != list rows {nrows}")
    return dict(list_sha256=lsha, list_rows=nrows, chunk=chunk, shards=nsh,
                completed_shards=completed, complete=(completed == nsh),
                totals=total, per_shard=per)

def main():
    ap = argparse.ArgumentParser()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    ap.add_argument("--root", default=root)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--partial", action="store_true")
    a = ap.parse_args()
    lp = os.path.join(a.root, "list", "sigs_q7_L42.txt")
    sd = os.path.join(a.root, "logs", "shards")
    res = audit_shards(lp, sd, allow_partial=a.partial)
    if res["complete"]:
        print(f"AGGREGATE PASSED rows={res['list_rows']} shards={res['shards']} "
              f"nodes={res['totals']['nodes']} leaves=0 valid=0 found=0 "
              f"list_sha256={res['list_sha256']}")
        if a.write:
            out = os.path.join(a.root, "logs", "search_shards_summary.json")
            with open(out, "w") as f:
                json.dump(res, f, indent=1, sort_keys=True)
                f.write("\n")
            print("wrote", out)
        return 0
    print(f"PARTIAL WALL completed={res['completed_shards']}/{res['shards']} "
          f"rows={res['totals']['rows']} nodes={res['totals']['nodes']} "
          f"leaves=0 valid=0 found=0 list_sha256={res['list_sha256']}")
    return 0 if a.partial else 1

if __name__ == "__main__":
    sys.exit(main())

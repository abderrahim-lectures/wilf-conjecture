#!/usr/bin/env python3
"""Compare an unpruned indep_search log and a pruned search_pruned log.

Both print one ROW line for precisely the rows with valid>0 or found>0.
The pruned search uses only sound prunings, so for every reported row the
(leaves, valid, found, m, rho) tuple must be identical, no row may be
reported by only one side, and the DONE totals of rows/leaves/valid/found
must agree (nodes are allowed to differ because pruning removes provinces
with no valid leaf).  All integer parsing is exact.
"""
import re, sys

ROW_ORIG = re.compile(
    r"^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
ROW_PR = re.compile(
    r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) m=(\d+) rho=(\d+)$")
DONE_RE = re.compile(
    r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$")

def parse(path, which):
    rows = {}
    done = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            m = ROW_ORIG.match(line) if which == "orig" else ROW_PR.match(line)
            if m:
                if which == "orig":
                    i, mm, rr, nodes, leaves, valid, found = map(int, m.groups())
                else:
                    i, nodes, leaves, valid, found, mm, rr = map(int, m.groups())
                rows[i] = (leaves, valid, found, mm, rr)
                continue
            d = DONE_RE.match(line)
            if d:
                done.append(tuple(map(int, d.groups())))
    return rows, done

def compare(orig_path, pr_path, verbose=True):
    a, da = parse(orig_path, "orig")
    b, db = parse(pr_path, "pr")
    if len(da) != 1 or len(db) != 1:
        raise RuntimeError(f"bad DONE lines: {len(da)} / {len(db)}")
    qa, rows_a, nodes_a, leaves_a, valid_a, found_a = da[0]
    qb, rows_b, nodes_b, leaves_b, valid_b, found_b = db[0]
    if qa != qb or rows_a != rows_b:
        raise RuntimeError(f"q/rows mismatch: {da[0]} vs {db[0]}")
    if (leaves_a, valid_a, found_a) != (leaves_b, valid_b, found_b):
        raise RuntimeError(f"total leaves/valid/found mismatch: {da[0]} vs {db[0]}")
    if set(a) != set(b):
        raise RuntimeError(f"reported row sets differ: only_orig={sorted(set(a)-set(b))[:5]} "
                           f"only_pruned={sorted(set(b)-set(a))[:5]}")
    for i in a:
        if a[i] != b[i]:
            raise RuntimeError(f"row {i} tuple mismatch: {a[i]} vs {b[i]}")
    out = (f"CONTROLS_PASSED rows={rows_a} reported_rows={len(a)} "
           f"leaves={leaves_a} valid={valid_a} found={found_a} "
           f"orig_nodes={nodes_a} pruned_nodes={nodes_b}")
    if verbose:
        print(out)
    return out

if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("usage: check_controls.py unpruned.log pruned.log", file=sys.stderr)
        sys.exit(2)
    compare(sys.argv[1], sys.argv[2])

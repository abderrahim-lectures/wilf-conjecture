#!/usr/bin/env python3
"""D8 independent exact aggregation/audit of the D5 (5,38) chunk logs and the
D9 (10,37) shard logs.

This script is independent of the per-package verifiers: it parses the raw
chunk/shard output files itself and checks manifest hashes, ROW/DONE
consistency, row counts, node sums, and exact completion status.  It uses
exact Python integers and SHA-256 only; timing fields in logs are never
converted to floating point (they are matched as strings and ignored).

Exit status: 0 if all present logs are internally exact and all leaves/valid/
found are zero; 3 if a nonzero leaves/valid/found is found; 1 on format or
consistency failure; --require-complete additionally fails (exit 2) if the
D5 or D9 search is not complete.
Writes D8/logs/aggregate_status.json.
"""
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
D8 = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(D8, "..", "..", ".."))
LOGDIR = os.path.join(D8, "logs")
os.makedirs(LOGDIR, exist_ok=True)

D5 = os.path.join(REPO, "research/topheavy-beyond-9/D5_q5_L38")
D5_CELL = os.path.join(D5, "cells/q5_L38")
D5_CH = os.path.join(D5_CELL, "search_chunks")
D5_WIDTH_SHA = "a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6"

D9 = os.path.join(REPO, "research/topheavy-beyond-9/D9")
D9_M = os.path.join(D9, "work/m37")
D9_LOGS = os.path.join(D9_M, "logs_rows_q10_m37")
D9_PREV8 = os.path.join(REPO, "research/topheavy-beyond-8/D10_m37_q10/work/m37/shards_rows_q10_m37")
D9_ROWS = 139661324
D9_NSH = 280
D9_CHUNK = 500000
D9_LAST = D9_ROWS - (D9_NSH - 1) * D9_CHUNK

K9_CERT = os.path.join(REPO, "research/topheavy-beyond-9/K9_final/certs/k9_wall_certificate.json")

ROW_RE = re.compile(r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$")
DONE5_RE = re.compile(r"^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$")
DONE9_RE = re.compile(r"^DONE q=10 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$")


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def audit_d5():
    manifest = {}
    for ln in open(os.path.join(D5_CH, "chunks_manifest.txt")):
        tok = ln.split()
        i = int(tok[0])
        vals = dict(x.split("=") for x in tok[1:])
        manifest[i] = (int(vals["start"]), int(vals["end"]), int(vals["rows"]), vals["sha256"])
    nch = len(manifest)
    assert sorted(manifest) == list(range(nch)), "manifest indices not 0..n-1"
    allrows = []
    for i in range(nch):
        p = os.path.join(D5_CH, "chunk_%03d.txt" % i)
        st, en, nr, h = manifest[i]
        assert sha_file(p) == h, ("chunk txt sha mismatch", i)
        lines = open(p).readlines()
        assert len(lines) == nr and st + nr == en, ("chunk row count", i)
        if i == 0:
            assert st == 0
        else:
            assert st == manifest[i - 1][1], ("chunk interval gap", i)
        allrows.extend(lines)
    wf = os.path.join(D5_CELL, "width_feasible_q5_L38.txt")
    assert sha_file(wf) == D5_WIDTH_SHA
    assert allrows == open(wf).readlines(), "concatenated chunk rows != width-feasible file"

    completed = []
    incomplete = []
    canon = hashlib.sha256()
    tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
    per_chunk_rows = {}
    for i in range(nch):
        st, en, nr, h = manifest[i]
        out = os.path.join(D5_CH, "chunk_%03d.out" % i)
        if not (os.path.exists(out) and "DONE " in open(out).read()):
            incomplete.append(i)
            continue
        completed.append(i)
        seen = 0
        cn = cl = cv = cf = 0
        done = None
        for raw in open(out):
            line = raw.strip()
            if not line:
                continue
            mm = ROW_RE.match(line)
            if mm:
                idx = int(mm.group(1))
                assert idx == seen, ("ROW index", i, idx, seen)
                gidx = st + seen
                nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
                canon.update(("%d %d %d %d %d\n" % (gidx, nn, ll, vv, ff)).encode())
                seen += 1; cn += nn; cl += ll; cv += vv; cf += ff
                continue
            md = DONE5_RE.match(line)
            if md:
                assert done is None, ("multiple DONE", i)
                done = tuple(int(md.group(j)) for j in range(1, 6))
                continue
            raise AssertionError(("unexpected line in chunk out", i, line[:120]))
        assert seen == nr, ("ROW count", i, seen, nr)
        assert done == (nr, cn, cl, cv, cf), ("DONE mismatch", i, done, (nr, cn, cl, cv, cf))
        per_chunk_rows[i] = nr
        tot_rows += nr; tot_nodes += cn; tot_leaves += cl; tot_valid += cv; tot_found += cf
    res_rows = sum(manifest[i][2] for i in incomplete)
    out = dict(nchunks=nch, completed_chunks=len(completed), residual_chunks=len(incomplete),
               completed_rows=tot_rows, residual_rows=res_rows, total_rows=sum(m[2] for m in manifest.values()),
               nodes=tot_nodes, leaves=tot_leaves, valid=tot_valid, found=tot_found,
               canonical_row_sha256=canon.hexdigest(),
               completed_chunk_first_last=(completed[0], completed[-1]) if completed else None,
               residual_chunk_first_last=(incomplete[0], incomplete[-1]) if incomplete else None,
               complete=(len(completed) == nch))
    if len(completed) == nch:
        cp = os.path.join(D5_CELL, "search_v7_canonical.txt")
        if os.path.exists(cp):
            assert sha_file(cp) == canon.hexdigest(), "official canonical file differs"
            out["official_canonical_sha256"] = sha_file(cp)
    return out


def audit_d9():
    logs = sorted(f for f in os.listdir(D9_LOGS) if re.match(r"^s_\d{4}\.out$", f)) if os.path.isdir(D9_LOGS) else []
    # strict contiguity from s_0000
    for idx, fn in enumerate(logs):
        assert fn == "s_%04d.out" % idx, ("noncontiguous D9 logs", idx, fn)
    canon = hashlib.sha256()
    tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
    for idx, fn in enumerate(logs):
        p = os.path.join(D9_LOGS, fn)
        raw = open(p, "rb").read()
        canon.update(raw)
        lines = raw.decode().rstrip("\n").split("\n")
        assert len(lines) == 1, ("D9 log extra lines", fn, len(lines))
        m = DONE9_RE.match(lines[0])
        assert m, ("bad DONE line", fn, lines[0][:120])
        rows, nodes, leaves, valid, found = map(int, m.groups()[:5])
        exp_rows = D9_CHUNK if idx < D9_NSH - 1 else D9_LAST
        assert rows == exp_rows, ("D9 DONE rows/q", fn, rows, exp_rows)
        tot_rows += rows; tot_nodes += nodes; tot_leaves += leaves; tot_valid += valid; tot_found += found
    lm = os.path.join(D9_LOGS, "SHA256SUMS_logs")
    manifest_ok = None
    manifest_entries = None
    if os.path.exists(lm):
        names = set()
        n = 0
        for ln in open(lm):
            h, name = ln.split()
            assert sha_file(os.path.join(D9_LOGS, name)) == h, ("D9 log manifest mismatch", name)
            names.add(name)
            n += 1
        present = set(logs)
        assert names <= present, ("D9 log manifest lists absent logs", sorted(names - present)[:5])
        manifest_entries = n
        manifest_ok = (n == len(logs))
    shard_files = 0
    if os.path.isdir(D9_PREV8):
        shard_files = len([f for f in os.listdir(D9_PREV8) if re.match(r"^s_\d{4}\.txt$", f)])
    return dict(shards_done=len(logs), total_shards=D9_NSH,
                rows=tot_rows, total_rows=D9_ROWS, residual_rows=D9_ROWS - tot_rows,
                nodes=tot_nodes, leaves=tot_leaves, valid=tot_valid, found=tot_found,
                canonical_log_sha256=canon.hexdigest(),
                log_manifest_checked=manifest_ok,
                log_manifest_entries=manifest_entries,
                prior8_row_shards_present=shard_files,
                complete=(len(logs) == D9_NSH))


def read_k9_summary():
    if not os.path.exists(K9_CERT):
        return None
    cert = json.load(open(K9_CERT))
    return dict(completed_unique_keys=cert["completed_unique_keys"],
                residual_unique_keys=cert["residual_unique_keys"],
                completed_nodes=cert["completed_nodes"],
                complete_shards=cert["complete_shards"],
                leaves=cert["leaves"], found=cert["found"], capped=cert["capped"],
                cert_sha256=sha_file(K9_CERT))


def main():
    require = "--require-complete" in sys.argv[1:]
    d5 = audit_d5()
    print("D5_STATUS chunks_done=%d/%d rows=%d/%d nodes=%d leaves=%d valid=%d found=%d residual_chunks=%d residual_rows=%d canonical_row_sha=%s" %
          (d5["completed_chunks"], d5["nchunks"], d5["completed_rows"], d5["total_rows"],
           d5["nodes"], d5["leaves"], d5["valid"], d5["found"],
           d5["residual_chunks"], d5["residual_rows"], d5["canonical_row_sha256"]))
    d9 = audit_d9()
    print("D9_STATUS shards_done=%d/%d rows=%d/%d nodes=%d leaves=%d valid=%d found=%d residual_rows=%d canonical_log_sha=%s" %
          (d9["shards_done"], d9["total_shards"], d9["rows"], d9["total_rows"],
           d9["nodes"], d9["leaves"], d9["valid"], d9["found"],
           d9["residual_rows"], d9["canonical_log_sha256"]))
    k9 = read_k9_summary()
    if k9:
        print("K9_CERT_SUMMARY completed_unique_keys=%d residual_unique_keys=%d nodes=%d complete_shards=%s leaves=%d found=%d capped=%d cert_sha=%s" %
              (k9["completed_unique_keys"], k9["residual_unique_keys"], k9["completed_nodes"],
               k9["complete_shards"], k9["leaves"], k9["found"], k9["capped"], k9["cert_sha256"]))
    out = dict(d5=d5, d9=d9, k9_summary=k9)
    with open(os.path.join(LOGDIR, "aggregate_status.json"), "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    nonzero = any(d[k] != 0 for d in (d5, d9) for k in ("leaves", "valid", "found"))
    if nonzero:
        print("D8_AGGREGATE_NONZERO_RESULT_FOUND")
        return 3
    if require and not (d5["complete"] and d9["complete"]):
        print("D8_AGGREGATE_INCOMPLETE")
        return 2
    print("D8_AGGREGATE_OK complete_d5=%s complete_d9=%s" % (d5["complete"], d9["complete"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())

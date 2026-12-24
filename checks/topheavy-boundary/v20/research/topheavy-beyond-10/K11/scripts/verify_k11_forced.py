#!/usr/bin/env python3
"""Independent exact verifier for the K=11 forced-both campaign.

Checks (all exact integers / SHA-256, no floating point):
  1. Source and binary audit against D10:
       scripts/search_k11_gen.cpp SHA == D10 scripts/search_k11_gen.cpp SHA
       bin/search_k11_gen SHA == D10 outputs/bin/search_k11_gen SHA
  2. Canonical data:
       data/k11_allowed_full.txt, k11_cases_full.txt, k11_survD3.txt, k11_forced.txt
       match pinned SHA-256s and D10 originals byte-for-byte.
       Rebuild the search-ready cases file from k11_cases_full.txt (format
       "forced a2 a3 a4 def rho p4 dmax=0 nallow") and byte-compare it with
       data/k11_forced_cases_search.txt.
       Verify 46,687 unique keys, def formula, sig set == k11_survD3 (1,172),
       allowed file 627,998 lines / 46,687 groups / max group 95 / every
       U + a2 == 66 (g = MAXA = 66 => loss 0 => dmax 0), group sizes == nallow.
  3. Shard outputs outputs/shards/shard_XX_of_16.txt for XX=0..15:
       every line matches the exact CASE11 grammar (no foreign keys, no
       duplicates in or across shards, no CAPPED, no trailing garbage);
       keys belong to the deterministic shard idx%16 of the case file;
       def/rho/p4/dmax agree with the case file (dmax=0);
       D has length 12, D[0]=1, sum(D)==nodes, leaves==0, found==0.
  4. Aggregate: unique completed keys, residual keys, total nodes, per-shard
       counts/nodes/SHA-256.  Prints K11_FORCED_COMPLETE iff all 46,687 keys
       are covered exactly once with leaves=found=0 and no CAPPED.
Exit status: 0 if all present data is valid (prints COMPLETE or WALL); with
--require-complete also requires full completion (exit 1 otherwise).
"""
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")

K = 11
MAXA = K * (K + 1) // 2  # 66
NUM_SHARDS = 16

SRC_SHA = "129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2"
BIN_SHA = "39655c20bae021d7cad59f8bda74a68076cb4d529fecf561e330df0f20cd0707"
SHA_PIN = {
    "k11_cases_full.txt": "7696251fad307c9cb4f7a0514b4f5c131d0195be2dea1c96b92748a89df9f673",
    "k11_allowed_full.txt": "6a17d478aab69f995ec7e7c8f2994f9a6cef8a9ea55731e982b9c4887adc95d5",
    "k11_survD3.txt": "a5e9f5f2d2ca3c1f7a5fcae44a7d92d3e22ee06354aa289c64e7cb46ad0b324b",
    "k11_forced.txt": "adcb002edada670b5c803dc4c21e2402879b4fb9cb8cc6f63ce489e0ddbd2f5a",
    "k11_forced_cases_search.txt": "857d68f8014d7c9904c623103e29b4c36b10c3fe01cc5efd931b6d3c9a61c05a",
}
LINES = []


def log(s):
    print(s)
    LINES.append(s)


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def die(msg):
    print("VERIFY_K11_FORCED_FAILED:", msg)
    sys.exit(1)


CASE_RE = re.compile(
    r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def main():
    require_complete = "--require-complete" in sys.argv
    write_cert = "--write-cert" in sys.argv

    log("== K11 forced-both verifier A: source/binary audit ==")
    src = os.path.join(PKG, "scripts", "search_k11_gen.cpp")
    d10src = os.path.join(D10, "scripts", "search_k11_gen.cpp")
    binf = os.path.join(PKG, "bin", "search_k11_gen")
    d10bin = os.path.join(D10, "outputs", "bin", "search_k11_gen")
    assert sha(src) == SRC_SHA, sha(src)
    assert sha(d10src) == SRC_SHA, sha(d10src)
    assert sha(binf) == BIN_SHA, sha(binf)
    assert sha(d10bin) == BIN_SHA, sha(d10bin)
    assert open(src, "rb").read() == open(d10src, "rb").read()
    assert open(binf, "rb").read() == open(d10bin, "rb").read()
    log("source_sha=%s binary_sha=%s" % (SRC_SHA, BIN_SHA))

    log("== K11 forced-both verifier B: canonical data audit ==")
    for fn, h in SHA_PIN.items():
        f = os.path.join(PKG, "data", fn)
        got = sha(f)
        assert got == h, (fn, got, h)
    for fn in ["k11_cases_full.txt", "k11_allowed_full.txt", "k11_survD3.txt", "k11_forced.txt"]:
        a = open(os.path.join(PKG, "data", fn), "rb").read()
        b = open(os.path.join(D10, "data", fn), "rb").read()
        assert a == b, fn
    log("data hashes pinned and byte-identical to D10 originals: %d files" % len(SHA_PIN))

    # parse cases full (8 columns) and rebuild search-ready (9 columns)
    full_rows = []
    keys = {}
    sigs = set()
    with open(os.path.join(PKG, "data", "k11_cases_full.txt")) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 8 and p[0] == "forced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, p[1:])
            assert de == 616 + 20 * a2 + 8 * a3 - 4 * a4, ln
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys[key] = (0, nallow)
            sigs.add((a2, a3, a4))
            full_rows.append((a2, a3, a4, de, rho, p4, 0, nallow))
    assert len(full_rows) == 46687, len(full_rows)
    surv = set(tuple(map(int, ln.split())) for ln in open(os.path.join(PKG, "data", "k11_survD3.txt")) if ln.strip())
    assert len(surv) == 1172 and sigs == surv
    reg_lines = "".join("forced %d %d %d %d %d %d %d %d\n" % r for r in full_rows).encode()
    reg_sha = hashlib.sha256(reg_lines).hexdigest()
    assert reg_sha == SHA_PIN["k11_forced_cases_search.txt"], reg_sha
    assert open(os.path.join(PKG, "data", "k11_forced_cases_search.txt"), "rb").read() == reg_lines
    # reload canonical search file and index rows
    rows = []
    with open(os.path.join(PKG, "data", "k11_forced_cases_search.txt")) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 9 and p[0] == "forced", ln
            a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
            assert dmax == 0, ln
            key = (a2, a3, a4, de, rho, p4)
            assert key in keys and keys[key][1] == nallow and keys[key][0] == dmax, key
            rows.append((key, dmax, nallow))
    assert len(rows) == 46687 and len(set(k for k, _, _ in rows)) == 46687

    # allowed file audit
    group = {}
    nallow_lines = 0
    maxgrp = 0
    with open(os.path.join(PKG, "data", "k11_allowed_full.txt")) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 9 and p[5] == "forced", ln
            a2, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
            assert U + a2 == MAXA, ln
            assert U >= 0 and V >= 0 and W >= 0, ln
            kk = (a2, a3, a4, rho, p4)
            group.setdefault(kk, []).append((U, V, W))
            nallow_lines += 1
    assert nallow_lines == 627998, nallow_lines
    assert len(group) == 46687, len(group)
    for key, dmax, nallow in rows:
        a2, a3, a4, de, rho, p4 = key
        kk = (a2, a3, a4, rho, p4)
        assert kk in group and len(group[kk]) == nallow, (key, nallow)
        assert len(set(group[kk])) == nallow
        maxgrp = max(maxgrp, nallow)
    assert set(group) == {(k[0], k[1], k[2], k[4], k[5]) for k, _, _ in rows}
    assert maxgrp == 95, maxgrp
    log("cases=46687 sigs=1172 allowed_lines=627998 groups=46687 max_group=95 dmax=0 all")
    log("canonical search-ready cases sha256=%s (rebuilt byte-identical)" % reg_sha)

    log("== K11 forced-both verifier C: shard outputs ==")
    exp_by_shard = [set() for _ in range(NUM_SHARDS)]
    for idx, (key, dmax, nallow) in enumerate(rows):
        exp_by_shard[idx % NUM_SHARDS].add(key)
    global_seen = {}
    saved_lines = {}
    shard_stats = []
    total_nodes = 0
    total_leaves = 0
    total_found = 0
    total_capped = 0
    foreign = 0
    dup = 0
    bad = 0
    for si in range(NUM_SHARDS):
        fn = os.path.join(PKG, "outputs", "shards", "shard_%02d_of_%d.txt" % (si, NUM_SHARDS))
        done = {}
        nodes_s = 0
        capped_s = 0
        if os.path.exists(fn):
            with open(fn) as f:
                for lineno, ln in enumerate(f, 1):
                    s = ln.rstrip("\n")
                    m = CASE_RE.match(s)
                    if not m:
                        bad += 1
                        die("bad line %s:%d: %r" % (fn, lineno, ln[:120]))
                    a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
                    D = list(map(int, m.group(11).split(",")))
                    rest = m.group(12)
                    if rest not in ("", " CAPPED"):
                        bad += 1
                        die("bad trailing text %s:%d: %r" % (fn, lineno, rest))
                    key = (a2, a3, a4, de, rho, p4)
                    if key not in exp_by_shard[si]:
                        foreign += 1
                        die("foreign/wrong-shard key %s in %s" % (key, fn))
                    if key in done or key in global_seen:
                        dup += 1
                        die("duplicate key %s in %s" % (key, fn))
                    if dmax != 0 or keys[key][0] != dmax:
                        bad += 1
                        die("dmax mismatch %s" % (key,))
                    if len(D) != 12 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nd:
                        bad += 1
                        die("D array invalid %s: %s nodes=%d" % (key, D, nd))
                    if lv != 0 or fd != 0:
                        bad += 1
                        die("nonzero leaves/found %s: %d/%d" % (key, lv, fd))
                    if nd < 1:
                        bad += 1
                        die("nonpositive nodes %s" % (key,))
                    iscap = "CAPPED" in rest
                    if iscap:
                        capped_s += 1
                        total_capped += 1
                    done[key] = (nd, lv, fd, iscap)
                    saved_lines[key] = s
                    global_seen[key] = si
                    nodes_s += nd
                    total_leaves += lv
                    total_found += fd
        resid = len(exp_by_shard[si]) - len(done)
        total_nodes += nodes_s
        st = {
            "shard": si, "expected": len(exp_by_shard[si]), "done": len(done),
            "residual": resid, "nodes": nodes_s, "capped": capped_s,
            "sha256": sha(fn) if os.path.exists(fn) else None,
        }
        shard_stats.append(st)
        log("shard %02d: %d/%d residual=%d nodes=%d capped=%d sha256=%s" %
            (si, len(done), len(exp_by_shard[si]), resid, nodes_s, capped_s, st["sha256"] or "ABSENT"))
        assert bad == 0 and foreign == 0 and dup == 0 and total_capped == 0

    n_done = len(global_seen)
    n_resid = 46687 - n_done
    complete = (n_done == 46687 and total_leaves == 0 and total_found == 0 and total_capped == 0)
    ch = hashlib.sha256()
    for key, _, _ in rows:
        if key in saved_lines:
            ch.update((saved_lines[key] + "\n").encode())
    canon_sha = ch.hexdigest()
    log("wall: unique_completed=%d residual=%d nodes=%d leaves=%d found=%d capped=%d duplicates=%d foreign=%d" %
        (n_done, n_resid, total_nodes, total_leaves, total_found, total_capped, dup, foreign))
    log("canonical_case_order_sha256=%s (completed lines in canonical case order)" % canon_sha)
    if write_cert:
        cert = {
            "campaign": "K11 forced-both",
            "total_cases": 46687, "num_shards": NUM_SHARDS,
            "unique_completed": n_done, "residual": n_resid,
            "nodes": total_nodes, "leaves": total_leaves, "found": total_found,
            "capped": total_capped, "duplicates": dup, "foreign": foreign,
            "complete": complete,
            "search_ready_cases_sha256": reg_sha,
            "canonical_case_order_sha256": canon_sha,
            "binary_sha256": BIN_SHA,
            "source_sha256": SRC_SHA,
            "shards": shard_stats,
        }
        os.makedirs(os.path.join(PKG, "logs"), exist_ok=True)
        with open(os.path.join(PKG, "logs", "k11_forced_certificate.json"), "w") as f:
            json.dump(cert, f, indent=1, sort_keys=True)
            f.write("\n")
    if complete:
        log("K11_FORCED_COMPLETE")
        rc = 0
    else:
        log("K11_FORCED_WALL")
        rc = 1 if require_complete else 0
    os.makedirs(os.path.join(PKG, "logs"), exist_ok=True)
    with open(os.path.join(PKG, "logs", "verify_k11_forced.log"), "w") as f:
        f.write("\n".join(LINES) + "\n")
    return rc


if __name__ == "__main__":
    sys.exit(main())

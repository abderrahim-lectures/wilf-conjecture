#!/usr/bin/env python3
"""Independent exact verifier for the K=11 nonforced search outputs.

Data: data/k11_nonforced_cases.txt  (129,065 rows: "nonforced a2 a3 a4 def rho p4 dmax nallow")
      data/k11_nonforced_allowed.txt (2,016,823 rows: "a2 a3 a4 rho p4 nonforced U V W")
Pinned SHAs: cases 5ea361062ff6e7182528dcc24c384df4a1879170d4385ea74e619929002cfd42
             allowed f257245778f887f1fb73f5fe5470ce640a7b3d81aaec3173c2656faf5f8e4c0b
Checks:
  - data hashes and byte equality with D10 originals;
  - def = 616 + 20*a2 + 8*a3 - 4*a4; 46,687? no: 129,065 unique keys;
  - allowed groups: group size == nallow for every key, min g = U+a2 gives
    dmax = MAXA - min(g) (MAXA=66), every tuple distinct, max group 169,
    every allowed key present in cases and vice versa;
  - shard outputs outputs/nonforced_shards/shard_XX_of_N.txt for XX=0..N-1
    (N=--shards, default 32): exact CASE11 grammar, key in deterministic shard
    idx%N, def/rho/p4/dmax consistency, unique keys, no CAPPED, D length 12,
    D[0]=1, sum(D)==nodes, leaves=0, found=0.
Prints K11_NONFORCED_COMPLETE iff all 129,065 keys completed exactly once with
leaves=found=0, otherwise K11_NONFORCED_WALL with exact counts/nodes/hashes.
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
MAXA = 66
SHA_CASES = "5ea361062ff6e7182528dcc24c384df4a1879170d4385ea74e619929002cfd42"
SHA_ALLOW = "f257245778f887f1fb73f5fe5470ce640a7b3d81aaec3173c2656faf5f8e4c0b"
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


CASE_RE = re.compile(
    r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def main():
    num_shards = 32
    require_complete = "--require-complete" in sys.argv
    write_cert = "--write-cert" in sys.argv
    for i, a in enumerate(sys.argv):
        if a == "--shards":
            num_shards = int(sys.argv[i + 1])
    cf = os.path.join(PKG, "data", "k11_nonforced_cases.txt")
    af = os.path.join(PKG, "data", "k11_nonforced_allowed.txt")
    assert sha(cf) == SHA_CASES, sha(cf)
    assert sha(af) == SHA_ALLOW, sha(af)
    d10_case_ok = os.path.exists(os.path.join(D10, "data", "k11_nonforced_cases.txt"))
    d10_allow_ok = os.path.exists(os.path.join(D10, "data", "k11_nonforced_allowed.txt"))
    if d10_case_ok:
        assert open(cf, "rb").read() == open(os.path.join(D10, "data", "k11_nonforced_cases.txt"), "rb").read()
    if d10_allow_ok:
        assert open(af, "rb").read() == open(os.path.join(D10, "data", "k11_nonforced_allowed.txt"), "rb").read()
    log("data hashes pinned: cases_sha=%s allowed_sha=%s (pinned SHA; D10 byte-compare when present)" %
        (SHA_CASES, SHA_ALLOW))

    rows = []
    keys = {}
    sigs = set()
    with open(cf) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 9 and p[0] == "nonforced", ln
            a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
            assert de == 616 + 20 * a2 + 8 * a3 - 4 * a4, ln
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys[key] = (dmax, nallow)
            sigs.add((a2, a3, a4))
            rows.append((key, dmax, nallow))
    assert len(rows) == 129065 and len(keys) == 129065, len(rows)
    # allowed groups
    allowed_keyset = {(k[0], k[1], k[2], k[4], k[5]) for k in keys}
    assert len(allowed_keyset) == 129065
    group = {}
    nlines = 0
    maxgrp = 0
    with open(af) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 9 and p[5] == "nonforced", ln
            a2, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
            g = U + a2
            assert a2 <= g <= MAXA and V >= 0 and W >= 0, ln
            kk = (a2, a3, a4, rho, p4)
            assert kk in allowed_keyset, kk
            group.setdefault(kk, []).append((U, V, W))
            nlines += 1
    assert nlines == 2016823, nlines
    assert len(group) == 129065, len(group)
    for key, dmax, nallow in rows:
        a2, a3, a4, de, rho, p4 = key
        kk = (a2, a3, a4, rho, p4)
        assert kk in group and len(group[kk]) == nallow, (key, nallow, len(group.get(kk, [])))
        assert len(set(group[kk])) == nallow
        ming = min(U + a2 for U, V, W in group[kk])
        assert dmax == MAXA - ming, (key, dmax, ming)
        maxgrp = max(maxgrp, nallow)
    assert maxgrp == 169, maxgrp
    log("cases=%d sigs=%d allowed_lines=%d groups=%d max_group=%d dmax=MAXA-min_g verified" %
        (len(rows), len(sigs), nlines, len(group), maxgrp))

    exp_by_shard = [set() for _ in range(num_shards)]
    for idx, (key, dmax, nallow) in enumerate(rows):
        exp_by_shard[idx % num_shards].add(key)
    global_seen = {}
    saved_lines = {}
    total_nodes = 0
    total_leaves = 0
    total_found = 0
    total_capped = 0
    shard_stats = []
    for si in range(num_shards):
        fn = os.path.join(PKG, "outputs", "nonforced_shards", "shard_%02d_of_%d.txt" % (si, num_shards))
        done = {}
        nodes_s = 0
        capped_s = 0
        if os.path.exists(fn):
            with open(fn) as f:
                for lineno, ln in enumerate(f, 1):
                    s = ln.rstrip("\n")
                    m = CASE_RE.match(s)
                    if not m:
                        print("VERIFY_K11_NONFORCED_FAILED bad line %s:%d %r" % (fn, lineno, ln[:120]))
                        sys.exit(1)
                    a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
                    D = list(map(int, m.group(11).split(",")))
                    rest = m.group(12)
                    if rest not in ("", " CAPPED"):
                        print("VERIFY_K11_NONFORCED_FAILED trailing %s:%d %r" % (fn, lineno, rest))
                        sys.exit(1)
                    key = (a2, a3, a4, de, rho, p4)
                    if key not in exp_by_shard[si] or key in done or key in global_seen:
                        print("VERIFY_K11_NONFORCED_FAILED key error %s in %s" % (key, fn))
                        sys.exit(1)
                    exp_dmax, exp_nallow = keys[key]
                    if dmax != exp_dmax:
                        print("VERIFY_K11_NONFORCED_FAILED dmax %s got %d exp %d" % (key, dmax, exp_dmax))
                        sys.exit(1)
                    if len(D) != 12 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nd:
                        print("VERIFY_K11_NONFORCED_FAILED D array %s %s nodes=%d" % (key, D, nd))
                        sys.exit(1)
                    if lv != 0 or fd != 0:
                        print("VERIFY_K11_NONFORCED_FAILED leaves/found %s %d/%d" % (key, lv, fd))
                        sys.exit(1)
                    if nd < 1:
                        print("VERIFY_K11_NONFORCED_FAILED nodes<=0 %s" % (key,))
                        sys.exit(1)
                    if "CAPPED" in rest:
                        capped_s += 1
                        total_capped += 1
                    done[key] = nd
                    saved_lines[key] = s
                    global_seen[key] = si
                    nodes_s += nd
                    total_leaves += lv
                    total_found += fd
        resid = len(exp_by_shard[si]) - len(done)
        total_nodes += nodes_s
        st = {"shard": si, "expected": len(exp_by_shard[si]), "done": len(done),
              "residual": resid, "nodes": nodes_s, "capped": capped_s,
              "sha256": sha(fn) if os.path.exists(fn) else None}
        shard_stats.append(st)
        log("shard %02d/%d: %d/%d residual=%d nodes=%d capped=%d sha256=%s" %
            (si, num_shards, len(done), len(exp_by_shard[si]), resid, nodes_s, capped_s,
             st["sha256"] or "ABSENT"))
    n_done = len(global_seen)
    n_resid = 129065 - n_done
    complete = (n_done == 129065 and total_leaves == 0 and total_found == 0 and total_capped == 0)
    ch = hashlib.sha256()
    for key, _, _ in rows:
        if key in saved_lines:
            ch.update((saved_lines[key] + "\n").encode())
    canon_sha = ch.hexdigest()
    log("wall: unique_completed=%d residual=%d nodes=%d leaves=%d found=%d capped=%d" %
        (n_done, n_resid, total_nodes, total_leaves, total_found, total_capped))
    log("canonical_case_order_sha256=%s (completed lines in canonical case order)" % canon_sha)
    if write_cert:
        cert = {"campaign": "K11 nonforced", "total_cases": 129065, "num_shards": num_shards,
                "unique_completed": n_done, "residual": n_resid, "nodes": total_nodes,
                "leaves": total_leaves, "found": total_found, "capped": total_capped,
                "complete": complete, "cases_sha256": SHA_CASES, "allowed_sha256": SHA_ALLOW,
                "canonical_case_order_sha256": canon_sha,
                "shards": shard_stats}
        with open(os.path.join(PKG, "logs", "k11_nonforced_certificate.json"), "w") as f:
            json.dump(cert, f, indent=1, sort_keys=True)
            f.write("\n")
    if complete:
        log("K11_NONFORCED_COMPLETE")
        rc = 0
    else:
        log("K11_NONFORCED_WALL")
        rc = 1 if require_complete else 0
    with open(os.path.join(PKG, "logs", "verify_k11_nonforced.log"), "w") as f:
        f.write("\n".join(LINES) + "\n")
    return rc


if __name__ == "__main__":
    sys.exit(main())

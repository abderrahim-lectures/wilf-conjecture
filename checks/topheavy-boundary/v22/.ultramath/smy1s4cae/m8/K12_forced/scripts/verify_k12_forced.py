#!/usr/bin/env python3
"""Independent exact verifier for the K=12 forced-both campaign.

Checks (all exact integers / SHA-256, no floating point):
  1. Source and binary audit against D10:
       scripts/search_k12_gen.cpp vs D10 scripts/search_k11_gen.cpp exact diff
       (logs/engine_diff.diff, pinned SHA); source/binary pinned SHA-256.
  2. Canonical data:
       data/k12_*.txt byte-identical to D10 originals and pinned SHA-256.
       Rebuild search-ready cases file from k12_cases_full.txt (format
       "forced a2 a3 a4 def rho p4 dmax=0 nallow") and byte-compare with
       data/k12_forced_cases_search.txt.
       Verify 116,858 unique keys, def formula R+22a2+9a3-4a4 (R=754),
       sig set == k12_survD3 (2,037), allowed file 2,122,287 lines /
       116,858 groups / max group 200 / every U + a2 == 78 (g = MAXA = 78
       => loss 0 => dmax 0), group sizes == nallow, unique tuples.
  3. Shard outputs outputs/shards/shard_XX_of_NUM_SHARDS.txt:
       every line matches exact CASE12 grammar (no foreign keys, duplicates,
       CAPPED, or trailing garbage); keys belong to deterministic shard
       idx % NUM_SHARDS of the case file; dmax agrees with case file (0);
       D has length 13, D[0]=1, sum(D)==nodes, leaves==0, found==0, nodes>=1.
  4. Aggregate: unique completed keys, residual keys, nodes, per-shard
       counts/nodes/SHA-256, shard coverage (complete/partial/untouched).
       Prints K12_FORCED_COMPLETE iff all 116,858 keys are covered exactly
       once with leaves=found=capped=0; otherwise K12_FORCED_WALL.
Exit status: 0 if all present data is valid (prints COMPLETE or WALL); with
--require-complete also requires full completion (exit 1 otherwise).
"""
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
def _find_repo(start):
    d = start
    for _ in range(12):
        if os.path.isdir(os.path.join(d, "research", "topheavy-beyond-9", "D10")):
            return d
        d = os.path.dirname(d)
    raise SystemExit("repo root with research/topheavy-beyond-9/D10 not found")

REPO = _find_repo(PKG)
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")

K = 12
MAXA = K * (K + 1) // 2  # 78
R = 3 * (K + 1) * K + (K + 1) * K * (K - 1) // 6  # 754
DMAX_BOUND = (K + 1) * K * (K - 1) // 6 - 1  # 285
assert (MAXA, R, DMAX_BOUND) == (78, 754, 285)
NUM_SHARDS = 48
TOTAL_CASES = 116858

SRC_SHA = "34734fa13b5f88e431fc68b7882f373e43b73f34cf6e0e30200b96c89c0f8c1c"
BIN_SHA = "0a9764b4771850dfb3fe03e3ac3f062fe6a03b96c61ee103b6622396cc2adbc1"
D10_SRC_SHA = "129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2"
DIFF_SHA = "74637383eb584006bcb0cd7e42ceccaddfee0d443de01792f204d78bc7e84ca5"
SHA_PIN = {
    "k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
    "k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
    "k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
    "k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
    "k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
    "k12_signatures_all.txt": "51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
    "k12_forced_cases_search.txt": "3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18",
    "shard_expected_48.txt": "9c84b3db71d01ffb4d46ada92b2e4ea26ad8e1cc70457432b9adc8589765b893",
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
    print("VERIFY_K12_FORCED_FAILED:", msg)
    sys.exit(1)


CASE_RE = re.compile(
    r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def main():
    global NUM_SHARDS
    args = sys.argv[1:]
    require_complete = "--require-complete" in args
    write_cert = "--write-cert" in args
    if "--shards" in args:
        NUM_SHARDS = int(args[args.index("--shards") + 1])

    log("== K12 forced-both verifier A: source/binary audit ==")
    src = os.path.join(PKG, "scripts", "search_k12_gen.cpp")
    d10src = os.path.join(D10, "scripts", "search_k11_gen.cpp")
    binf = os.path.join(PKG, "bin", "search_k12_gen")
    difff = os.path.join(PKG, "logs", "engine_diff.diff")
    assert sha(src) == SRC_SHA, sha(src)
    assert sha(d10src) == D10_SRC_SHA, sha(d10src)
    assert sha(binf) == BIN_SHA, sha(binf)
    assert sha(difff) == DIFF_SHA, sha(difff)
    p = subprocess.run(
        ["diff", "-u", "--label", "a/D10/scripts/search_k11_gen.cpp",
         "--label", "b/K12_forced/scripts/search_k12_gen.cpp", d10src, src],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.returncode == 1 and p.stdout == open(difff, "rb").read(), "engine diff mismatch"
    log("source_sha=%s binary_sha=%s d10_src_sha=%s diff_sha=%s" %
        (SRC_SHA, BIN_SHA, D10_SRC_SHA, DIFF_SHA))

    log("== K12 forced-both verifier B: canonical data audit ==")
    for fn, h in SHA_PIN.items():
        f = os.path.join(PKG, "data", fn)
        got = sha(f)
        assert got == h, (fn, got, h)
    for fn in ["k12_cases_full.txt", "k12_allowed_full.txt", "k12_survD3.txt",
               "k12_forced.txt", "k12_all_tuples.txt", "k12_signatures_all.txt"]:
        a = open(os.path.join(PKG, "data", fn), "rb").read()
        b = open(os.path.join(D10, "data", fn), "rb").read()
        assert a == b, fn
    log("data hashes pinned and byte-identical to D10 originals: %d files" % len(SHA_PIN))

    full_rows = []
    keys = {}
    sigs = set()
    with open(os.path.join(PKG, "data", "k12_cases_full.txt")) as f:
        for ln in f:
            q = ln.split()
            if not q:
                continue
            assert len(q) == 8 and q[0] == "forced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, q[1:])
            assert de == R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4, ln
            assert 0 <= de <= DMAX_BOUND, ln
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys[key] = (0, nallow)
            sigs.add((a2, a3, a4))
            full_rows.append((a2, a3, a4, de, rho, p4, 0, nallow))
    assert len(full_rows) == TOTAL_CASES, len(full_rows)
    surv = set(tuple(map(int, ln.split())) for ln in open(os.path.join(PKG, "data", "k12_survD3.txt")) if ln.strip())
    assert len(surv) == 2037 and sigs == surv
    forced = set(tuple(map(int, ln.split())) for ln in open(os.path.join(PKG, "data", "k12_forced.txt")) if ln.strip())
    assert len(forced) == 2247 and sigs <= forced
    reg_lines = "".join("forced %d %d %d %d %d %d %d %d\n" % r for r in full_rows).encode()
    reg_sha = hashlib.sha256(reg_lines).hexdigest()
    assert reg_sha == SHA_PIN["k12_forced_cases_search.txt"], reg_sha
    assert open(os.path.join(PKG, "data", "k12_forced_cases_search.txt"), "rb").read() == reg_lines
    rows = []
    with open(os.path.join(PKG, "data", "k12_forced_cases_search.txt")) as f:
        for ln in f:
            q = ln.split()
            if not q:
                continue
            assert len(q) == 9 and q[0] == "forced", ln
            a2, a3, a4, de, rho, p4, dmax, nallow = map(int, q[1:])
            assert dmax == 0, ln
            key = (a2, a3, a4, de, rho, p4)
            assert key in keys and keys[key][1] == nallow and keys[key][0] == dmax, key
            rows.append((key, dmax, nallow))
    assert len(rows) == TOTAL_CASES and len(set(k for k, _, _ in rows)) == TOTAL_CASES

    group = {}
    nallow_lines = 0
    maxgrp = 0
    with open(os.path.join(PKG, "data", "k12_allowed_full.txt")) as f:
        for ln in f:
            q = ln.split()
            if not q:
                continue
            assert len(q) == 9 and q[5] == "forced", ln
            a2, a3, a4, rho, p4, U, V, W = map(int, [q[0], q[1], q[2], q[3], q[4], q[6], q[7], q[8]])
            assert U + a2 == MAXA, ln
            assert U >= 0 and V >= 0 and W >= 0, ln
            kk = (a2, a3, a4, rho, p4)
            group.setdefault(kk, []).append((U, V, W))
            nallow_lines += 1
    assert nallow_lines == 2122287, nallow_lines
    assert len(group) == TOTAL_CASES, len(group)
    for key, dmax, nallow in rows:
        a2, a3, a4, de, rho, p4 = key
        kk = (a2, a3, a4, rho, p4)
        assert kk in group and len(group[kk]) == nallow, (key, nallow)
        assert len(set(group[kk])) == nallow
        maxgrp = max(maxgrp, nallow)
    assert set(group) == {(k[0], k[1], k[2], k[4], k[5]) for k, _, _ in rows}
    assert maxgrp == 200, maxgrp
    log("cases=%d sigs=%d allowed_lines=%d groups=%d max_group=%d dmax=0 all" %
        (TOTAL_CASES, len(sigs), nallow_lines, len(group), maxgrp))
    log("canonical search-ready cases sha256=%s (rebuilt byte-identical)" % reg_sha)

    log("== K12 forced-both verifier C: shard outputs ==")
    exp_by_shard = [set() for _ in range(NUM_SHARDS)]
    for idx, (key, dmax, nallow) in enumerate(rows):
        exp_by_shard[idx % NUM_SHARDS].add(key)
    # exact shard map file (only if N=48)
    if NUM_SHARDS == 48:
        exp_counts = [len(s) for s in exp_by_shard]
        got_map = []
        with open(os.path.join(PKG, "data", "shard_expected_48.txt")) as f:
            for ln in f:
                if ln.strip():
                    a, b = map(int, ln.split())
                    got_map.append((a, b))
        assert got_map == list(enumerate(exp_counts)), "shard_expected_48.txt mismatch"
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
    complete_shards = 0
    partial_shards = 0
    untouched_shards = 0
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
                    if len(D) != 13 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nd:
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
                        die("CAPPED line present %s" % (key,))
                    done[key] = (nd, lv, fd, iscap)
                    saved_lines[key] = s
                    global_seen[key] = si
                    nodes_s += nd
                    total_leaves += lv
                    total_found += fd
        expn = len(exp_by_shard[si])
        resid = expn - len(done)
        if len(done) == expn:
            complete_shards += 1
        elif len(done) == 0:
            untouched_shards += 1
        else:
            partial_shards += 1
        total_nodes += nodes_s
        st = {
            "shard": si, "expected": expn, "done": len(done),
            "residual": resid, "nodes": nodes_s, "capped": capped_s,
            "complete": len(done) == expn,
            "sha256": sha(fn) if os.path.exists(fn) else None,
        }
        shard_stats.append(st)
        log("shard %02d: %d/%d residual=%d nodes=%d capped=%d complete=%s sha256=%s" %
            (si, len(done), expn, resid, nodes_s, capped_s,
             "YES" if len(done) == expn else "NO", st["sha256"] or "ABSENT"))
        assert bad == 0 and foreign == 0 and dup == 0 and total_capped == 0

    n_done = len(global_seen)
    n_resid = TOTAL_CASES - n_done
    complete = (n_done == TOTAL_CASES and total_leaves == 0 and total_found == 0 and total_capped == 0)
    ch = hashlib.sha256()
    for key, _, _ in rows:
        if key in saved_lines:
            ch.update((saved_lines[key] + "\n").encode())
    canon_sha = ch.hexdigest()
    log("wall: unique_completed=%d residual=%d nodes=%d leaves=%d found=%d capped=%d duplicates=%d foreign=%d" %
        (n_done, n_resid, total_nodes, total_leaves, total_found, total_capped, dup, foreign))
    log("shard_coverage: num_shards=%d complete_shards=%d partial_shards=%d untouched_shards=%d" %
        (NUM_SHARDS, complete_shards, partial_shards, untouched_shards))
    log("canonical_case_order_sha256=%s (completed lines in canonical case order)" % canon_sha)
    if write_cert:
        cert = {
            "campaign": "K12 forced-both",
            "total_cases": TOTAL_CASES, "num_shards": NUM_SHARDS,
            "unique_completed": n_done, "residual": n_resid,
            "nodes": total_nodes, "leaves": total_leaves, "found": total_found,
            "capped": total_capped, "duplicates": dup, "foreign": foreign,
            "complete": complete,
            "complete_shards": complete_shards,
            "partial_shards": partial_shards,
            "untouched_shards": untouched_shards,
            "search_ready_cases_sha256": reg_sha,
            "canonical_case_order_sha256": canon_sha,
            "binary_sha256": BIN_SHA,
            "source_sha256": SRC_SHA,
            "engine_diff_sha256": DIFF_SHA,
            "shards": shard_stats,
        }
        os.makedirs(os.path.join(PKG, "logs"), exist_ok=True)
        with open(os.path.join(PKG, "logs", "k12_forced_certificate.json"), "w") as f:
            json.dump(cert, f, indent=1, sort_keys=True)
            f.write("\n")
    if complete:
        log("K12_FORCED_COMPLETE")
        rc = 0
    else:
        log("K12_FORCED_WALL")
        rc = 1 if require_complete else 0
    os.makedirs(os.path.join(PKG, "logs"), exist_ok=True)
    with open(os.path.join(PKG, "logs", "verify_k12_forced.log"), "w") as f:
        f.write("\n".join(LINES) + "\n")
    return rc


if __name__ == "__main__":
    sys.exit(main())

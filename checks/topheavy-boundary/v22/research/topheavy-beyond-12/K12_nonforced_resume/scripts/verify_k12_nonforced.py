#!/usr/bin/env python3
"""Independent exact verifier for the K=12 nonforced search outputs.

Data (canonical, pinned):
  data/k12_nonforced_cases.txt   (348,219 rows: "nonforced a2 a3 a4 def rho p4 dmax nallow")
  data/k12_nonforced_allowed.txt (12,041,709 rows: "a2 a3 a4 rho p4 nonforced U V W")
Pinned SHAs:
  cases  e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516
  allowed 36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c
Deterministic shard rule (see scripts/split_shards.py):
  canonical row idx; m=13+a2+a3+a4+p4; tau=m-rho; sort rows by (tau,nallow,idx);
  split sorted order into 32 contiguous blocks (first 27 blocks 10,882 rows,
  last 5 blocks 10,881 rows); shard s = block s. Shard output files:
  outputs/nonforced_shards/shard_XX_of_32.txt.
Checks:
  - data hashes, canonical row/def/formats, 5,421 signatures, p4 distribution;
  - allowed file 12,041,709 lines, 348,219 groups sorted by key, strict tuple
    increase per group, group size == nallow, dmax == 78 - min(a2+U);
  - every shard output line exact CASE12 grammar, key in deterministic shard,
    def/rho/p4/dmax consistency, D length 13, D[0]=1, sum(D)==nodes,
    leaves=0, found=0, no CAPPED, unique keys globally.
Prints K12_NONFORCED_COMPLETE iff all 348,219 keys completed exactly once with
leaves=found=capped=0, otherwise K12_NONFORCED_WALL with exact counts/nodes/shas.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
import sys as _sys
_sys.path.insert(0, os.path.join(PKG, "scripts"))
from find_repo import find_repo as _find_repo
REPO = _find_repo(PKG)
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
K = 12
MAXA = 78
kp1 = K + 1
R = 3 * kp1 * (kp1 - 1) + kp1 * (kp1 - 1) * (kp1 - 2) // 6
assert R == 754
SHA_CASES = "e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516"
SHA_ALLOW = "36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c"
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
    r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def main():
    num_shards = 32
    require_complete = "--require-complete" in sys.argv
    write_cert = "--write-cert" in sys.argv
    skip_allowed = "--skip-allowed-scan" in sys.argv
    for i, a in enumerate(sys.argv):
        if a == "--shards":
            num_shards = int(sys.argv[i + 1])
    cf = os.path.join(PKG, "data", "k12_nonforced_cases.txt")
    af = os.path.join(PKG, "data", "k12_nonforced_allowed.txt")
    assert sha(cf) == SHA_CASES, sha(cf)
    assert sha(af) == SHA_ALLOW, sha(af)
    log("data hashes pinned: cases_sha=%s allowed_sha=%s" % (SHA_CASES, SHA_ALLOW))

    # Optional exact equality of reduction JSON with D10 saved audit JSON
    rj = os.path.join(PKG, "work", "reduction_regen.json")
    sj = os.path.join(D10, "audit", "nonforced_k12_exact.json")
    if os.path.exists(rj) and os.path.exists(sj):
        a = json.load(open(rj)); b = json.load(open(sj))
        assert a == b, "reduction_regen.json != D10 audit/nonforced_k12_exact.json"
        log("reduction JSON equals D10 audit/nonforced_k12_exact.json")
    elif os.path.exists(rj):
        pass

    rows = []
    keys = {}
    sigs = set()
    p4hist = {}
    with open(cf) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 9 and p[0] == "nonforced", ln
            a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
            de_chk = R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4
            assert de == de_chk, (ln, de_chk)
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys[key] = (dmax, nallow)
            sigs.add((a2, a3, a4))
            p4hist[p4] = p4hist.get(p4, 0) + 1
            rows.append((key, dmax, nallow))
    assert len(rows) == 348219 and len(keys) == 348219, len(rows)
    assert len(sigs) == 5421, len(sigs)
    assert p4hist == {0: 319407, 1: 28345, 2: 467}, p4hist
    log("cases=%d sigs=%d p4=%s" % (len(rows), len(sigs), p4hist))

    # allowed verification (streaming: memory-light)
    if not skip_allowed:
        groups = {}
        nlines = 0
        maxgrp = 0
        prevkey = None
        prevt = None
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
                t = (U, V, W)
                if kk != prevkey:
                    assert kk not in groups and (prevkey is None or kk > prevkey), (ln, kk)
                    groups[kk] = [0, g]  # count, ming
                    prevkey = kk
                else:
                    assert t > prevt, (ln, prevt, t)
                prevt = t
                groups[kk][0] += 1
                if g < groups[kk][1]:
                    groups[kk][1] = g
                nlines += 1
        assert nlines == 12041709, nlines
        assert len(groups) == 348219, len(groups)
        for key, dmax, nallow in rows:
            a2, a3, a4, de, rho, p4 = key
            kk = (a2, a3, a4, rho, p4)
            st = groups[kk]
            assert st[0] == nallow, (kk, nallow, st[0])
            assert dmax == MAXA - st[1], (kk, dmax, MAXA - st[1])
            if nallow > maxgrp:
                maxgrp = nallow
        assert maxgrp == 367, maxgrp
        log("allowed_lines=%d groups=%d max_group=%d dmax=MAXA-min_g verified" %
            (nlines, len(groups), maxgrp))

    # deterministic order/shard assignment
    order = sorted(range(len(rows)), key=lambda i: (K + 1 + rows[i][0][0] + rows[i][0][1] + rows[i][0][2] + rows[i][0][5] - rows[i][0][4], rows[i][2], i))
    base, rem = divmod(len(rows), num_shards)
    exp_by_shard = [set() for _ in range(num_shards)]
    pos = 0
    for s in range(num_shards):
        sz = base + (1 if s < rem else 0)
        for idx in order[pos:pos + sz]:
            exp_by_shard[s].add(rows[idx][0])
        pos += sz
    assert pos == len(rows)

    global_seen = {}
    saved_lines = {}
    total_nodes = 0
    total_leaves = 0
    total_found = 0
    total_capped = 0
    shard_stats = []
    for si in range(num_shards):
        fn = os.path.join(PKG, "outputs", "nonforced_shards",
                          "shard_%02d_of_%d.txt" % (si, num_shards))
        done = {}
        nodes_s = 0
        capped_s = 0
        if os.path.exists(fn):
            with open(fn) as f:
                for lineno, ln in enumerate(f, 1):
                    s = ln.rstrip("\n")
                    m = CASE_RE.match(s)
                    if not m:
                        print("VERIFY_K12_NONFORCED_FAILED bad line %s:%d %r" % (fn, lineno, ln[:120]))
                        sys.exit(1)
                    a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
                    D = list(map(int, m.group(11).split(",")))
                    rest = m.group(12)
                    if rest not in ("", " CAPPED"):
                        print("VERIFY_K12_NONFORCED_FAILED trailing %s:%d %r" % (fn, lineno, rest)); sys.exit(1)
                    key = (a2, a3, a4, de, rho, p4)
                    if key not in exp_by_shard[si] or key in done or key in global_seen:
                        print("VERIFY_K12_NONFORCED_FAILED key error %s in %s" % (key, fn)); sys.exit(1)
                    exp_dmax, exp_nallow = keys[key]
                    if dmax != exp_dmax:
                        print("VERIFY_K12_NONFORCED_FAILED dmax %s got %d exp %d" % (key, dmax, exp_dmax)); sys.exit(1)
                    if len(D) != 13 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nd:
                        print("VERIFY_K12_NONFORCED_FAILED D array %s %s nodes=%d" % (key, D, nd)); sys.exit(1)
                    if lv != 0 or fd != 0:
                        print("VERIFY_K12_NONFORCED_FAILED leaves/found %s %d/%d" % (key, lv, fd)); sys.exit(1)
                    if nd < 1:
                        print("VERIFY_K12_NONFORCED_FAILED nodes<=0 %s" % (key,)); sys.exit(1)
                    if "CAPPED" in rest:
                        capped_s += 1; total_capped += 1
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
    n_resid = 348219 - n_done
    complete = (n_done == 348219 and total_leaves == 0 and total_found == 0 and total_capped == 0)
    ch = hashlib.sha256()
    for key, _, _ in rows:
        if key in saved_lines:
            ch.update((saved_lines[key] + "\n").encode())
    canon_sha = ch.hexdigest()
    log("wall: unique_completed=%d residual=%d nodes=%d leaves=%d found=%d capped=%d" %
        (n_done, n_resid, total_nodes, total_leaves, total_found, total_capped))
    log("canonical_case_order_sha256=%s (completed lines in canonical case order)" % canon_sha)
    if write_cert:
        cert = {"campaign": "K12 nonforced", "total_cases": 348219, "num_shards": num_shards,
                "unique_completed": n_done, "residual": n_resid, "nodes": total_nodes,
                "leaves": total_leaves, "found": total_found, "capped": total_capped,
                "complete": complete, "cases_sha256": SHA_CASES, "allowed_sha256": SHA_ALLOW,
                "canonical_case_order_sha256": canon_sha,
                "order_sha256": hashlib.sha256("".join(str(i) + "\n" for i in order).encode()).hexdigest(),
                "shards": shard_stats}
        with open(os.path.join(PKG, "logs", "k12_nonforced_certificate.json"), "w") as f:
            json.dump(cert, f, indent=1, sort_keys=True)
            f.write("\n")
    if complete:
        log("K12_NONFORCED_COMPLETE")
        rc = 0
    else:
        log("K12_NONFORCED_WALL")
        rc = 1 if require_complete else 0
    with open(os.path.join(PKG, "logs", "verify_k12_nonforced.log"), "w") as f:
        f.write("\n".join(LINES) + "\n")
    return rc


if __name__ == "__main__":
    sys.exit(main())

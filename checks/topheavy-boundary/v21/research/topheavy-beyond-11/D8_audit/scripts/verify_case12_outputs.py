#!/usr/bin/env python3
"""D8 independent exact parser/verifier for K=12 CASE12 search outputs.

Usage:
  verify_case12_outputs.py --kind forced --cases FILE --allowed FILE \
      --outputs-dir DIR --shards N [--pattern 'shard_{i:02d}_of_{n}.txt'] \
      [--cert-json FILE] [--require-complete] [--skip-allowed]

Checks (exact Python integers / SHA-256 only; no floating point):
  A. cases file: 9 columns "<cat> a2 a3 a4 def rho p4 dmax nallow",
     cat == kind, exact defect formula def = 754 + 22*a2 + 9*a3 - 4*a4 in
     [0,285], unique keys, expected totals (forced 116,858 / nonforced
     348,219), sig counts (2037 / 5421), p4 distributions, pins SHA-256
     for the canonical search-ready files.
  B. allowed file: 9 columns "a2 a3 a4 rho p4 <cat> U V W"; groups sorted
     and unique tuples strictly increasing; every key is a case key; group
     count == nallow; V>=1 for forced and V>=0 generally; g=a2+U<=78;
     V+W <= M_2(g); dmax == 78 - min(g) (forced dmax=0); pinned SHA-256.
  C. shard outputs: strict CASE12 grammar
       CASE12 a2 a3 a4 def rho p4 dmax=D nodes=N leaves=L found=F D=[...]
     D list length 13, D[0]==1, all entries >=0, sum(D)==nodes; no CAPPED;
     leaves==found==0; nodes>=1; key in deterministic shard idx % N of the
     cases file; def/rho/p4/dmax agree with cases file; no duplicate or
     foreign keys; key coverage and residual counts.
  D. Canonical SHA-256 over the completed lines reconstructed in cases file
     order; per-shard hashes/counts/nodes; prints
       K12_<KIND>_INDEPENDENT COMPLETE unique=... nodes=... canonical_sha=...
     or WALL with exact unique/residual/nodes/zero counts.
Exit codes: 0 saved data consistent (COMPLETE or WALL), 1 format/consistency
failure, 3 nonzero leaves/found (witness found).
"""
import argparse
import hashlib
import json
import os
import re
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
LOGDIR = os.path.join(PKG, "logs")
os.makedirs(LOGDIR, exist_ok=True)

K = 12
MAXA = 78
R = 754
DMAX = 285
C3TOT = 364

PIN = {
    "forced": {
        "cases": "3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18",
        "allowed": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
        "ncases": 116858, "nsigs": 2037,
        "p4": {0: 116345, 1: 513},
    },
    "nonforced": {
        "cases": "e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516",
        "allowed": "36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c",
        "ncases": 348219, "nsigs": 5421,
        "p4": {0: 319407, 1: 28345, 2: 467},
    },
}

CASE_RE = re.compile(
    r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def macc2(h):
    if h <= 0:
        return 0
    rem = h
    kd = 0
    from math import comb
    while comb(kd + 1, 2) <= rem:
        kd += 1
    parts = []
    dd = 2
    while rem > 0 and dd >= 1:
        while kd >= dd and comb(kd, dd) > rem:
            kd -= 1
        if kd < dd:
            break
        rem -= comb(kd, dd)
        parts.append((kd, dd))
        kd -= 1
        dd -= 1
    return sum(comb(a + 1, b + 1) for a, b in parts)


MA2 = [macc2(h) for h in range(0, 3201)]


def fail(msg):
    print("D8_CASE12_AUDIT_FAILED:", msg)
    sys.exit(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", required=True, choices=["forced", "nonforced"])
    ap.add_argument("--cases", required=True)
    ap.add_argument("--allowed", required=True)
    ap.add_argument("--outputs-dir", required=True)
    ap.add_argument("--shards", type=int, required=True)
    ap.add_argument("--pattern", default="shard_{i:02d}_of_{n}.txt")
    ap.add_argument("--cert-json", default=None)
    ap.add_argument("--require-complete", action="store_true")
    ap.add_argument("--skip-allowed", action="store_true")
    ap.add_argument("--skip-outputs", action="store_true")
    ap.add_argument("--expected-cases-sha", default=None)
    ap.add_argument("--expected-allowed-sha", default=None)
    ap.add_argument("--shard-mode", default="idxmod",
                    choices=["idxmod", "contiguous_tau_nallow"])
    ap.add_argument("--shard-cases-dir", default=None)
    ap.add_argument("--shard-manifest", default=None)
    args = ap.parse_args()
    kind = args.kind
    pin = PIN[kind]
    exp_cases_sha = args.expected_cases_sha or pin["cases"]
    exp_allowed_sha = args.expected_allowed_sha or pin["allowed"]

    lines = []

    def log(s):
        print(s)
        lines.append(s)

    log("== K12 %s independent CASE12 audit ==" % kind)
    # ---- A. cases ----
    cs = sha_file(args.cases)
    if cs != exp_cases_sha:
        fail("cases SHA mismatch: %s vs %s" % (cs, exp_cases_sha))
    cases = {}
    rows = []
    p4c = Counter()
    sigs = set()
    with open(args.cases) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            if len(p) != 9 or p[0] != kind:
                fail("bad cases line: %r" % ln[:120])
            a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
            if de != R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4:
                fail("def mismatch %r" % ln[:120])
            if not (0 <= de <= DMAX):
                fail("def out of range %r" % ln[:120])
            key = (a2, a3, a4, de, rho, p4)
            if key in cases:
                fail("duplicate case key %r" % (key,))
            if rho < 0 or p4 < 0 or dmax < 0 or nallow <= 0:
                fail("bad case ints %r" % ln[:120])
            cases[key] = (dmax, nallow)
            rows.append(key)
            p4c[p4] += 1
            sigs.add((a2, a3, a4))
    if len(rows) != pin["ncases"]:
        fail("case count %d != %d" % (len(rows), pin["ncases"]))
    if len(sigs) != pin["nsigs"]:
        fail("sig count %d != %d" % (len(sigs), pin["nsigs"]))
    if dict(sorted(p4c.items())) != pin["p4"]:
        fail("p4 dist %r != %r" % (dict(sorted(p4c.items())), pin["p4"]))
    log("cases: %d rows / %d sigs / p4=%s / sha=%s OK" %
        (len(rows), len(sigs), dict(sorted(p4c.items())), cs))

    # ---- B. allowed ----
    if not args.skip_allowed:
        asha = sha_file(args.allowed)
        if asha != exp_allowed_sha:
            fail("allowed SHA mismatch: %s vs %s" % (asha, exp_allowed_sha))
        # allowed key (a2,a3,a4,rho,p4) -> full case key (a2,a3,a4,def,rho,p4)
        short2full = {}
        for key in rows:
            a2, a3, a4, de, rho, p4 = key
            sk = (a2, a3, a4, rho, p4)
            if sk in short2full:
                fail("duplicate short key %r" % (sk,))
            short2full[sk] = key
        ngroups = 0
        nlines = 0
        curkey = None
        cnt = 0
        ming = None
        prevt = None
        maxgrp = 0
        seen_groups = set()
        with open(args.allowed) as f:
            for ln in f:
                p = ln.split()
                if not p:
                    continue
                if len(p) != 9 or p[5] != kind:
                    fail("bad allowed line: %r" % ln[:120])
                a2, a3, a4, rho, p4 = map(int, p[:5])
                U, V, W = map(int, p[6:])
                sk = (a2, a3, a4, rho, p4)
                t = (U, V, W)
                if sk != curkey:
                    if curkey is not None:
                        fk = short2full[curkey]
                        if cnt != cases[fk][1]:
                            fail("group size %d != nallow %d for %r" %
                                 (cnt, cases[fk][1], curkey))
                        if cases[fk][0] != MAXA - ming:
                            fail("dmax %d != 78-min_g %d for %r" %
                                 (cases[fk][0], MAXA - ming, curkey))
                        if cnt > maxgrp:
                            maxgrp = cnt
                    if sk not in short2full:
                        fail("allowed key not in cases: %r" % (sk,))
                    if sk in seen_groups:
                        fail("duplicate allowed group %r" % (sk,))
                    seen_groups.add(sk)
                    ngroups += 1
                    curkey = sk
                    cnt = 0
                    ming = None
                    prevt = None
                else:
                    if t <= prevt:
                        fail("allowed tuple not strictly increasing in group %r" % (curkey,))
                g = a2 + U
                if not (a2 <= g <= MAXA):
                    fail("g out of range %r" % (t,))
                if W < 0 or V < 0:
                    fail("negative V/W")
                if kind == "forced" and V < 1:
                    fail("forced allowed V<1")
                if V + W > MA2[g]:
                    fail("Macaulay bound violated %r g=%d" % (t, g))
                if ming is None or g < ming:
                    ming = g
                cnt += 1
                prevt = t
                nlines += 1
        if curkey is not None:
            fk = short2full[curkey]
            if cnt != cases[fk][1]:
                fail("group size %d != nallow %d for %r" %
                     (cnt, cases[fk][1], curkey))
            if cases[fk][0] != MAXA - ming:
                fail("dmax mismatch last group")
            if cnt > maxgrp:
                maxgrp = cnt
        if ngroups != len(cases):
            fail("allowed groups %d != cases %d" % (ngroups, len(cases)))
        log("allowed: %d lines / %d groups / max_group=%d / sha=%s OK" %
            (nlines, ngroups, maxgrp, asha))
    else:
        log("allowed: SKIPPED by flag")

    # ---- C. shard outputs ----
    exp_by_shard = [set() for _ in range(args.shards)]
    shard_sizes = [0] * args.shards
    if args.shard_mode == "idxmod":
        for idx, key in enumerate(rows):
            si = idx % args.shards
            exp_by_shard[si].add(key)
            shard_sizes[si] += 1
    else:
        # deterministic contiguous split ordered by (tau, nallow, idx),
        # m = 13 + a2 + a3 + a4 + p4, tau = m - rho (D7 documented order).
        order_keys = []
        for idx, key in enumerate(rows):
            a2, a3, a4, de, rho, p4 = key
            m = K + 1 + a2 + a3 + a4 + p4
            tau = m - rho
            nallow = cases[key][1]
            order_keys.append((tau, nallow, idx))
        order = sorted(range(len(rows)), key=lambda i: order_keys[i])
        N = len(rows)
        base, rem = divmod(N, args.shards)
        pos = 0
        block_lines = []
        for si in range(args.shards):
            sz = base + (1 if si < rem else 0)
            block = order[pos:pos + sz]
            assert len(block) == sz
            pos += sz
            shard_sizes[si] = sz
            for idx in block:
                exp_by_shard[si].add(rows[idx])
        assert pos == N
        if args.shard_cases_dir:
            # verify shard case files byte-exactly against canonical rows
            # (need raw case lines)
            rawlines = []
            with open(args.cases) as f:
                for ln in f:
                    if ln.strip():
                        rawlines.append(ln.rstrip("\n"))
            assert len(rawlines) == len(rows)
            pos = 0
            for si in range(args.shards):
                sz = base + (1 if si < rem else 0)
                block = order[pos:pos + sz]
                pos += sz
                fnc = os.path.join(args.shard_cases_dir,
                                   "cases_%02d_of_%d.txt" % (si, args.shards))
                exp_bytes = ("\n".join(rawlines[idx] for idx in block) + "\n").encode()
                got = open(fnc, "rb").read()
                if got != exp_bytes:
                    fail("shard case file differs from recomputed split: %s" % fnc)
            log("contiguous split (tau,nallow,idx): base=%d rem=%d; all %d shard case files match recomputed bytes" %
                (base, rem, args.shards))
        else:
            log("contiguous split (tau,nallow,idx): base=%d rem=%d (no shard case files checked)" %
                (base, rem))
    seen = {}
    raw_by_key = {}
    total_nodes = total_leaves = total_found = total_capped = 0
    dup = foreign = 0
    bad = 0
    shard_stats = []
    for si in range(args.shards):
        fn = os.path.join(args.outputs_dir, args.pattern.format(i=si, n=args.shards))
        done = 0
        nodes_s = 0
        capped_s = 0
        sha_s = None
        if os.path.exists(fn):
            data = open(fn, "rb").read()
            if len(data) and not data.endswith(b"\n"):
                fail("trailing partial line in %s" % fn)
            sha_s = hashlib.sha256(data).hexdigest()
            for lineno, raw in enumerate(data.decode().splitlines(), 1):
                if not raw.strip():
                    continue
                m = CASE_RE.match(raw)
                if not m:
                    fail("bad CASE12 line %s:%d: %r" % (fn, lineno, raw[:140]))
                a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
                D = list(map(int, m.group(11).split(",")))
                rest = m.group(12)
                if rest not in ("", " CAPPED"):
                    fail("bad trailing text %s:%d: %r" % (fn, lineno, rest[:60]))
                key = (a2, a3, a4, de, rho, p4)
                if key not in cases:
                    foreign += 1
                    fail("foreign key %r in %s" % (key, fn))
                if key not in exp_by_shard[si]:
                    foreign += 1
                    fail("wrong-shard key %r in %s (shard %d)" % (key, fn, si))
                if key in seen:
                    dup += 1
                    fail("duplicate key %r" % (key,))
                cdmax, _ = cases[key]
                if dmax != cdmax:
                    fail("dmax mismatch %r: %d vs %d" % (key, dmax, cdmax))
                if len(D) != 13 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nodes:
                    fail("bad D array for %r: len=%d D=%r nodes=%d" %
                         (key, len(D), D, nodes))
                if nodes < 1:
                    fail("nonpositive nodes for %r" % (key,))
                if leaves != 0 or found != 0:
                    bad += 1
                if "CAPPED" in rest:
                    capped_s += 1
                    total_capped += 1
                seen[key] = si
                raw_by_key[key] = raw
                total_nodes += nodes
                total_leaves += leaves
                total_found += found
                nodes_s += nodes
                done += 1
        resid = len(exp_by_shard[si]) - done
        shard_stats.append({
            "shard": si, "expected": len(exp_by_shard[si]), "done": done,
            "residual": resid, "nodes": nodes_s, "capped": capped_s,
            "sha256": sha_s,
        })
    n_done = len(seen)
    n_resid = len(rows) - n_done
    complete = (n_done == len(rows) and total_leaves == 0 and total_found == 0 and total_capped == 0)
    h = hashlib.sha256()
    if not args.skip_outputs:
        for key in rows:
            if key in raw_by_key:
                h.update((raw_by_key[key] + "\n").encode())
    canon = h.hexdigest() if not args.skip_outputs else None
    log("shards: %d; unique=%d residual=%d nodes=%d leaves=%d found=%d capped=%d duplicates=%d foreign=%d" %
        (args.shards, n_done, n_resid, total_nodes, total_leaves, total_found,
         total_capped, dup, foreign))
    log("canonical_completed_sha256=%s" % canon)
    for st in shard_stats:
        log("shard %02d: %d/%d residual=%d nodes=%d capped=%d sha=%s" %
            (st["shard"], st["done"], st["expected"], st["residual"],
             st["nodes"], st["capped"], st["sha256"] or "ABSENT"))
    result = {
        "kind": kind, "total_cases": len(rows), "shards": args.shards,
        "unique_completed": n_done, "residual": n_resid,
        "nodes": total_nodes, "leaves": total_leaves, "found": total_found,
        "capped": total_capped, "duplicates": dup, "foreign": foreign,
        "complete": complete,
        "cases_sha256": cs,
        "allowed_sha256": exp_allowed_sha if not args.skip_allowed else None,
        "canonical_completed_sha256": canon,
        "shards_detail": shard_stats,
        "shard_mode": args.shard_mode,
        "shard_sizes": shard_sizes,
    }
    if args.cert_json:
        with open(args.cert_json, "w") as f:
            json.dump(result, f, indent=1, sort_keys=True)
            f.write("\n")
    marker = "COMPLETE" if complete else "WALL"
    log("K12_%s_INDEPENDENT %s unique=%d residual=%d nodes=%d leaves=%d found=%d capped=%d canonical_sha=%s" %
        (kind.upper(), marker, n_done, n_resid, total_nodes, total_leaves,
         total_found, total_capped, canon))
    with open(os.path.join(LOGDIR, "case12_%s_independent.log" % kind), "w") as f:
        f.write("\n".join(lines) + "\n")
    if total_leaves != 0 or total_found != 0:
        print("K12_%s_INDEPENDENT_NONZERO_RESULT" % kind.upper())
        return 3
    if args.require_complete and not complete:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

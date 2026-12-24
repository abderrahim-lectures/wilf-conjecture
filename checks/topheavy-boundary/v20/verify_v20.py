#!/usr/bin/env python3
"""Exact saved-state checker for Paper 15 v20: K=9 and K=11 complete.

All assertions use Python integers and SHA-256 only.  The package holds the
canonical K=11 non-forced data, the 32 deterministic shard outputs and the
unmodified OMM verifier; the K=9 reduced data, the 16 canonical shard outputs,
the K=9_final certificate and dedup files, and the unmodified OMM verifiers.

1. K=11 non-forced: runs the unmodified OMM verifier
   research/topheavy-beyond-10/K11/scripts/verify_k11_nonforced.py
   (129,065 cases, 2,016,823 allowed lines, 32 shards, 104,804,216 nodes,
   canonical case-order SHA fcc049ac...) and requires K11_NONFORCED_COMPLETE.
2. K=9: runs the mandated K9_final verifier and an independent scan of the 16
   canonical shard outputs in research/topheavy-beyond-9/D1,D2,D3/outputs/
   shards (13,434 keys, 12,625,360,209 nodes, leaves=found=0), checking every
   count, per-shard key, defect formula, D array and dedup SHA against the
   K9_final certificate and the dedup files byte-exactly.
3. The pinned data and source SHAs are checked; the compiler-dependent K9
   binary hashes are recorded in the OMM controls certificate but not
   asserted here (a local g++ may build a different binary from the same
   pinned source).
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = HERE
PKG10 = os.path.join(HERE, "research", "topheavy-beyond-10")
K11 = os.path.join(PKG10, "K11")
K9 = os.path.join(PKG10, "K9")
K9FINAL = os.path.join(REPO, "research", "topheavy-beyond-9", "K9_final")
DATA9 = os.path.join(REPO, "research", "topheavy-beyond-8", "D5_k9_p4zero", "data")

K11_SCRIPT = os.path.join(K11, "scripts", "verify_k11_nonforced.py")
K9FINAL_SCRIPT = os.path.join(K9FINAL, "verify_k9_final.py")

CASES9_SHA = "35e2e9e64b506a6cd36c59d9d8c5888dc20f2db3a7d6648473f1a0aa5986a48f"
ALLOW9_SHA = "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e"
RESUME9_SRC_SHA = "9ad9c5b102d9805e9eb5d44b1a7a94a31ea67a5781a0f49963851e920604b6a7"
PRISTINE9_SRC_SHA = "0dc48b901638de3a05dccf0d9bffb3d16aaf0a27ee1407a27ed154581adfa322"

CASE9_RE = re.compile(
    r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$"
)


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def die(msg):
    print("V20_VERIFY_FAILED:", msg, flush=True)
    sys.exit(1)


def check_k11_nonforced():
    out = subprocess.run(
        [sys.executable, K11_SCRIPT, "--shards", "32", "--require-complete"],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if out.returncode != 0 or "K11_NONFORCED_COMPLETE" not in out.stdout:
        print(out.stdout)
        die("K11 non-forced verifier did not print K11_NONFORCED_COMPLETE")
    for line in out.stdout.splitlines():
        if line.startswith(("cases=", "wall:", "canonical_case_order_sha256=",
                            "K11_NONFORCED_COMPLETE")):
            print("K11:", line)
    if "unique_completed=129065 residual=0 nodes=104804216 leaves=0 found=0 capped=0" not in out.stdout:
        die("K11 non-forced totals changed")
    if "canonical_case_order_sha256=fcc049ac99346039aef1ab6022389c452cd6c8e9d166a2b1bfed586e382407b3" not in out.stdout:
        die("K11 non-forced canonical SHA changed")


def defect9(a2, a3, a4):
    return 390 + 16 * a2 + 6 * a3 - 4 * a4


def check_k9():
    cases = os.path.join(DATA9, "cases_p4zero.txt")
    allow = os.path.join(DATA9, "allowed_genD3R.txt")
    src_resume = os.path.join(REPO, "research", "topheavy-beyond-9", "D1", "scripts", "search_k9_gen_resume.cpp")
    src_pristine = os.path.join(REPO, "research", "topheavy-beyond-9", "D1", "scripts", "search_k9_gen.cpp")
    for path, exp, label in ((cases, CASES9_SHA, "cases_p4zero.txt"),
                             (allow, ALLOW9_SHA, "allowed_genD3R.txt"),
                             (src_resume, RESUME9_SRC_SHA, "search_k9_gen_resume.cpp"),
                             (src_pristine, PRISTINE9_SRC_SHA, "search_k9_gen.cpp")):
        if not os.path.exists(path):
            die(f"missing {label}")
        if sha_file(path) != exp:
            die(f"{label} SHA-256 mismatch")
    print("K9: data and source SHAs OK")
    a = open(src_pristine).read().splitlines()
    b = open(src_resume).read().splitlines()
    diffs = [(i + 1, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
    exp_diffs = [
        (559, "                    istringstream iss(line); string tag; int aa,bb,cc,rr,dd;",
         "                    istringstream iss(line); string tag; int aa,bb,cc,de,rr,dd;"),
        (560, "                    iss>>tag>>aa>>bb>>cc>>rr>>dd;",
         "                    if(!(iss>>tag>>aa>>bb>>cc>>de>>rr>>dd)) continue;"),
    ]
    if diffs != exp_diffs:
        die("source diff beyond the documented two-line patch")

    rows = []
    seen = set()
    for line in open(cases):
        if not line.strip():
            continue
        p = line.split()
        if len(p) != 9 or p[0] != "genD3R":
            die(f"bad cases line: {line[:100]!r}")
        a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
        if p4 != 0 or de != defect9(a2, a3, a4):
            die(f"bad defect or p4 in {line[:100]!r}")
        key = (a2, a3, a4, rho, p4)
        if key in seen:
            die(f"duplicate key {key}")
        seen.add(key)
        rows.append({"key": key, "def": de, "dmax": dmax, "nallow": na,
                     "idx": len(rows), "shard": len(rows) % 16})
    if len(rows) != 13434:
        die(f"expected 13434 cases, got {len(rows)}")
    allowed = defaultdict(list)
    for line in open(allow):
        if not line.strip():
            continue
        q = line.split()
        if len(q) != 9 or q[5] != "genD3R":
            die(f"bad allowed line: {line[:100]!r}")
        key = tuple(map(int, q[:5]))
        allowed[key].append(tuple(map(int, q[6:9])))
    for c in rows:
        ts = allowed.get(c["key"], [])
        if len(ts) != c["nallow"] or len(set(ts)) != c["nallow"] or c["nallow"] < 1:
            die(f"allowed group mismatch for {c['key']}")
        gs = [c["key"][0] + U for U, V, W in ts]
        if max(gs) > 45 or c["dmax"] != 45 - min(gs):
            die(f"dmax mismatch for {c['key']}")
    exp = [dict() for _ in range(16)]
    for c in rows:
        exp[c["shard"]][c["key"]] = c
    if [len(exp[s]) for s in range(16)] != [840] * 10 + [839] * 6:
        die("unexpected per-shard key counts")
    print("K9: 13434 cases, allowed groups and dmax verified")

    def canon_dir(s):
        d = "D1" if s <= 5 else ("D2" if s <= 10 else "D3")
        return os.path.join(REPO, "research", "topheavy-beyond-9", d, "outputs", "shards")

    def parse(line, s):
        if "CAPPED" in line:
            raise ValueError(f"CAPPED line in shard {s}")
        m = CASE9_RE.match(line.strip())
        if not m:
            raise ValueError(f"bad CASE9 line in shard {s}: {line[:160]!r}")
        a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
        D = list(map(int, m.group(11).split(",")))
        key = (a2, a3, a4, rho, p4)
        if key not in exp[s]:
            raise ValueError(f"foreign key {key} in shard {s}")
        if de != defect9(a2, a3, a4) or de != exp[s][key]["def"]:
            raise ValueError(f"def mismatch for {key} in shard {s}")
        if dmax != exp[s][key]["dmax"]:
            raise ValueError(f"dmax mismatch for {key} in shard {s}")
        if len(D) != 10 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nodes:
            raise ValueError(f"D array mismatch for {key} in shard {s}")
        if leaves != 0 or found != 0 or nodes < 1:
            raise ValueError(f"nonzero leaves/found or bad nodes for {key} in shard {s}")
        return key, nodes, D

    seen_by_shard = {s: {} for s in range(16)}
    total_nodes = 0
    for s in range(16):
        path = os.path.join(canon_dir(s), f"shard_{s:02d}_of_16.txt")
        if not os.path.exists(path):
            die(f"missing shard {s}")
        with open(path) as f:
            for line in f:
                if not line.strip():
                    continue
                key, nodes, D = parse(line, s)
                if key in seen_by_shard[s]:
                    die(f"duplicate key {key} in shard {s}")
                seen_by_shard[s][key] = (nodes, D)
                total_nodes += nodes
        if len(seen_by_shard[s]) != len(exp[s]):
            die(f"shard {s} incomplete: {len(seen_by_shard[s])}/{len(exp[s])}")
        # Compare the published dedup file with the canonical shard content.
        ded = os.path.join(K9FINAL, "certs", f"shard_{s:02d}_of_16.dedup.txt")
        if not os.path.exists(ded):
            die(f"missing dedup file for shard {s}")
        ded_lines = [ln.rstrip("\n") for ln in open(ded) if ln.strip()]
        if len(ded_lines) != len(exp[s]):
            die(f"dedup file {s} has {len(ded_lines)} lines, expected {len(exp[s])}")
        for ln in ded_lines:
            key, nodes, D = parse(ln, s)
            if key not in seen_by_shard[s] or seen_by_shard[s][key] != (nodes, D):
                die(f"dedup key {key} differs from canonical shard {s}")
    if total_nodes != 12625360209:
        die(f"K9 total nodes {total_nodes} != 12625360209")
    print("K9: 13434 keys, 16 shards, total nodes 12625360209, leaves=found=0")

    cert = json.load(open(os.path.join(K9FINAL, "certs", "k9_wall_certificate.json")))
    if cert["completed_unique_keys"] != 13434 or cert["completed_nodes"] != 12625360209:
        die("K9_final certificate totals differ")
    if cert["leaves"] != 0 or cert["found"] != 0 or cert["residual_unique_keys"] != 0:
        die("K9_final certificate is not complete")
    for s in range(16):
        j = cert["shards"][str(s)]
        if j["unique_completed"] != len(exp[s]):
            die(f"K9_final cert shard {s} count mismatch")
    print("K9: K9_final certificate matches the independent scan")

    k9cert = json.load(open(os.path.join(K9, "certs", "k9_verify_certificate.json")))
    if (k9cert["completed_unique_keys"] != 13434 or k9cert["residual_unique_keys"] != 0
            or k9cert["completed_nodes"] != 12625360209 or k9cert["leaves"] != 0
            or k9cert["found"] != 0 or not k9cert["complete"]):
        die("K9 wrapper certificate differs")
    print("K9: OMM K9 wrapper certificate matches")

    out = subprocess.run([sys.executable, K9FINAL_SCRIPT],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         timeout=600)
    if out.returncode != 0 or "K9_FINAL_VERIFY_PASSED" not in out.stdout:
        print(out.stdout[-2000:])
        die("K9_final verifier failed")
    print("K9: K9_FINAL_VERIFY_PASSED")


def main():
    print("== Paper 15 v20 exact checker: K=9 and K=11 complete ==")
    check_k11_nonforced()
    check_k9()
    print("V20_VERIFY_PASSED: all 941 K=9 and all 4015 K=11 signatures excluded")
    return 0


if __name__ == "__main__":
    sys.exit(main())

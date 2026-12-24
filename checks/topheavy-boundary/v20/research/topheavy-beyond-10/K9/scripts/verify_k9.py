#!/usr/bin/env python3
"""Exact independent verifier wrapper for the K=9 nonforced p4=0 residual.

Runs the mandated coordinator verifier
  python3 research/topheavy-beyond-9/K9_final/verify_k9_final.py
saving its complete output log, and independently re-validates every canonical
shard output in research/topheavy-beyond-9/D1,D2,D3/outputs/shards in exact
Python integers / SHA-256 only.  Compares every count, per-shard unique/nodes/
raw-line/dedupe-SHA with the K9_final certificate and dedup files, checks the
exact source/data hashes and the saved positive-controls certificate, and
records either a completion exclusion certificate (only if all 13,434 unique
keys are present with leaves=found=0) or the exact verified wall.
No floating point anywhere.
"""
import os, re, sys, json, hashlib, subprocess, time
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
DATA = os.path.join(REPO, "research/topheavy-beyond-8/D5_k9_p4zero/data")
CASES = os.path.join(DATA, "cases_p4zero.txt")
ALLOW = os.path.join(DATA, "allowed_genD3R.txt")
SRC_RESUME = os.path.join(REPO, "research/topheavy-beyond-9/D1/scripts/search_k9_gen_resume.cpp")
SRC_PRISTINE = os.path.join(REPO, "research/topheavy-beyond-9/D1/scripts/search_k9_gen.cpp")
BIN_RESUME = os.path.join(PKG, "bin", "search_k9_gen_resume")
BIN_PRISTINE = os.path.join(PKG, "bin", "search_k9_gen_pristine")
K9FINAL_DIR = os.path.join(REPO, "research/topheavy-beyond-9/K9_final")
K9FINAL_SCRIPT = os.path.join(K9FINAL_DIR, "verify_k9_final.py")
LOGS = os.path.join(PKG, "logs")
CERTS = os.path.join(PKG, "certs")

CASES_SHA = "35e2e9e64b506a6cd36c59d9d8c5888dc20f2db3a7d6648473f1a0aa5986a48f"
ALLOW_SHA = "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e"
RESUME_SRC_SHA = "9ad9c5b102d9805e9eb5d44b1a7a94a31ea67a5781a0f49963851e920604b6a7"
PRISTINE_SRC_SHA = "0dc48b901638de3a05dccf0d9bffb3d16aaf0a27ee1407a27ed154581adfa322"

LINE_RE = re.compile(
    r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$"
)

def defect(a2, a3, a4):
    return 390 + 16 * a2 + 6 * a3 - 4 * a4

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()

def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()

def canon_dir(s):
    d = "D1" if s <= 5 else ("D2" if s <= 10 else "D3")
    return os.path.join(REPO, "research/topheavy-beyond-9", d, "outputs", "shards")

def canon_path(s):
    return os.path.join(canon_dir(s), "shard_%02d_of_16.txt" % s)

def sha_check(path, exp, label):
    got = sha_file(path)
    if got != exp:
        raise AssertionError("%s SHA mismatch: %s != %s" % (label, got, exp))
    return got

def load_data():
    sha_check(CASES, CASES_SHA, "cases")
    sha_check(ALLOW, ALLOW_SHA, "allowed")
    sha_check(SRC_RESUME, RESUME_SRC_SHA, "resume source")
    sha_check(SRC_PRISTINE, PRISTINE_SRC_SHA, "pristine source")
    a = open(SRC_PRISTINE).read().splitlines()
    b = open(SRC_RESUME).read().splitlines()
    assert len(a) == len(b)
    diffs = [(i + 1, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
    exp_diffs = [
        (559, "                    istringstream iss(line); string tag; int aa,bb,cc,rr,dd;",
              "                    istringstream iss(line); string tag; int aa,bb,cc,de,rr,dd;"),
        (560, "                    iss>>tag>>aa>>bb>>cc>>rr>>dd;",
              "                    if(!(iss>>tag>>aa>>bb>>cc>>de>>rr>>dd)) continue;"),
    ]
    assert diffs == exp_diffs, "source diff beyond documented two-line patch"
    assert os.path.exists(BIN_RESUME) and os.path.exists(BIN_PRISTINE)
    cases = []
    seen = set()
    with open(CASES) as f:
        for line in f:
            if not line.strip():
                continue
            p = line.split()
            assert len(p) == 9 and p[0] == "genD3R", line
            a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
            assert p4 == 0 and de == defect(a2, a3, a4), line
            key = (a2, a3, a4, rho, p4)
            assert key not in seen
            seen.add(key)
            cases.append({"key": key, "def": de, "dmax": dmax, "nallow": na,
                          "idx": len(cases), "shard": len(cases) % 16})
    assert len(cases) == 13434
    allow = defaultdict(list)
    with open(ALLOW) as f:
        for line in f:
            if not line.strip():
                continue
            q = line.split()
            assert len(q) == 9 and q[5] == "genD3R", line
            key = tuple(map(int, q[:5]))
            allow[key].append(tuple(map(int, q[6:9])))
    for c in cases:
        ts = allow.get(c["key"], [])
        assert len(ts) == c["nallow"] and c["nallow"] >= 1
        assert len(set(ts)) == c["nallow"]
        gs = [c["key"][0] + U for U, V, W in ts]
        assert max(gs) <= 45 and c["dmax"] == 45 - min(gs)
    exp = [dict() for _ in range(16)]
    for c in cases:
        exp[c["shard"]][c["key"]] = c
    assert [len(exp[s]) for s in range(16)] == [840] * 10 + [839] * 6
    return cases, exp

def parse(line, s, exp_s):
    if "CAPPED" in line:
        raise ValueError("CAPPED line in shard %d" % s)
    m = LINE_RE.match(line.strip())
    if not m:
        raise ValueError("bad CASE9 line in shard %d: %r" % (s, line[:160]))
    a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
    D = list(map(int, m.group(11).split(",")))
    key = (a2, a3, a4, rho, p4)
    if key not in exp_s:
        raise ValueError("foreign key %r in shard %d" % (key, s))
    if de != defect(a2, a3, a4) or de != exp_s[key]["def"]:
        raise ValueError("def mismatch %r shard %d" % (key, s))
    if dmax != exp_s[key]["dmax"]:
        raise ValueError("dmax mismatch %r shard %d" % (key, s))
    if len(D) != 10 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nodes:
        raise ValueError("D mismatch %r shard %d: len=%d D0=%d sum=%d nodes=%d" %
                         (key, s, len(D), D[0] if D else -1, sum(D), nodes))
    return key, nodes, leaves, found, tuple(D), (a2, a3, a4, de, rho, p4, dmax)

def main():
    run_controls = "--run-controls" in sys.argv
    skip_k9final = "--skip-k9final" in sys.argv
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(CERTS, exist_ok=True)
    print("== K9 exact verifier wrapper (beyond-10/K9) ==")
    if run_controls:
        subprocess.run([sys.executable, os.path.join(HERE, "run_controls.py")], check=True)
    cases, exp = load_data()
    print("[1] data/source SHA-256, exact two-line diff, allowed groups verified "
          "(13434 unique keys, 16 shards)")
    # mandated K9_final verifier
    if not skip_k9final:
        k9log = os.path.join(LOGS, "verify_k9_final.out")
        p = subprocess.run([sys.executable, K9FINAL_SCRIPT], stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=600)
        with open(k9log, "w") as f:
            f.write(p.stdout)
        if p.returncode != 0 or "K9_FINAL_VERIFY_PASSED" not in p.stdout:
            print(p.stdout)
            raise AssertionError("K9_final verifier failed (rc=%d)" % p.returncode)
        print("[2] K9_final/verify_k9_final.py passed; log saved: %s" %
              os.path.relpath(k9log, REPO))
    else:
        print("[2] skipped K9_final run (--skip-k9final)")
    # independent scan
    seen = {s: {} for s in range(16)}
    raw = {s: 0 for s in range(16)}
    dups_same = {s: 0 for s in range(16)}
    for s in range(16):
        path = canon_path(s)
        if os.path.exists(path):
            with open(path) as f:
                for line in f:
                    if not line.strip():
                        continue
                    raw[s] += 1
                    key, nodes, leaves, found, D, pars = parse(line, s, exp[s])
                    rec = (nodes, leaves, found, D, pars)
                    if key in seen[s]:
                        if seen[s][key] != rec:
                            raise AssertionError("conflicting duplicate key %r in shard %d" % (key, s))
                        dups_same[s] += 1
                    else:
                        seen[s][key] = rec
    per = {}
    tot_keys = tot_nodes = tot_leaves = tot_found = tot_raw = tot_dups = 0
    residual = []
    for s in range(16):
        n = len(seen[s])
        nodes = sum(v[0] for v in seen[s].values())
        leaves = sum(v[1] for v in seen[s].values())
        found = sum(v[2] for v in seen[s].values())
        rem = sorted(set(exp[s]) - set(seen[s]))
        residual.extend((s, k) for k in rem)
        # canonical dedup lines in canonical case order (same reconstruction as K9_final)
        h = hashlib.sha256()
        dedup_lines = []
        for idx, c in enumerate(cases):
            if idx % 16 != s:
                continue
            k = c["key"]
            if k in seen[s]:
                nodes_, leaves_, found_, D_, _ = seen[s][k]
                a2, a3, a4, rho, p4 = k
                line = ("CASE9 %d %d %d %d %d %d dmax=%d nodes=%d leaves=%d found=%d D=[%s]\n" %
                        (a2, a3, a4, c["def"], rho, p4, c["dmax"], nodes_, leaves_, found_,
                         ",".join(map(str, D_))))
                dedup_lines.append(line)
                h.update(line.encode())
        dedup_sha = h.hexdigest()
        path = canon_path(s)
        per[str(s)] = {
            "expected_keys": len(exp[s]),
            "unique_completed": n,
            "residual_keys": len(rem),
            "nodes": nodes,
            "leaves": leaves,
            "found": found,
            "raw_case9_lines": raw[s],
            "identical_duplicate_lines_removed": dups_same[s],
            "complete": len(rem) == 0,
            "canonical_dedup_sha256": dedup_sha,
            "file_sha256": sha_file(path) if os.path.exists(path) else None,
            "file_bytes": os.path.getsize(path) if os.path.exists(path) else 0,
            "path": os.path.relpath(path, REPO),
        }
        tot_keys += n; tot_nodes += nodes; tot_leaves += leaves; tot_found += found
        tot_raw += raw[s]; tot_dups += dups_same[s]
        # compare K9_final dedup file byte-exactly
        k9ded = os.path.join(K9FINAL_DIR, "certs", "shard_%02d_of_16.dedup.txt" % s)
        if os.path.exists(k9ded):
            with open(k9ded) as f:
                k9txt = f.readlines()
            if k9txt != dedup_lines:
                raise AssertionError("K9_final dedup file mismatch shard %d" % s)
    print("[3] independent scan: unique=%d/13434 residual=%d nodes=%d leaves=%d found=%d "
          "raw=%d dups=%d" % (tot_keys, 13434 - tot_keys, tot_nodes, tot_leaves, tot_found,
                               tot_raw, tot_dups))
    # compare K9_final cert
    k9cert_path = os.path.join(K9FINAL_DIR, "certs", "k9_wall_certificate.json")
    if os.path.exists(k9cert_path):
        k9c = json.load(open(k9cert_path))
        assert k9c["canonical_cases_sha256"] == CASES_SHA
        assert k9c["allowed_sha256"] == ALLOW_SHA
        assert k9c["total_expected_keys"] == 13434
        assert k9c["total_raw_case9_lines"] == tot_raw
        assert k9c["total_identical_duplicate_lines_removed"] == tot_dups
        assert k9c["completed_unique_keys"] == tot_keys
        assert k9c["residual_unique_keys"] == 13434 - tot_keys
        assert k9c["completed_nodes"] == tot_nodes
        assert k9c["leaves"] == tot_leaves and k9c["found"] == tot_found
        assert k9c["complete_shards"] == [s for s in range(16) if per[str(s)]["complete"]]
        for s in range(16):
            j = k9c["shards"][str(s)]
            f = per[str(s)]
            for fld in ("expected_keys", "unique_completed", "residual_keys", "nodes",
                        "raw_case9_lines", "identical_duplicate_lines_removed",
                        "canonical_dedup_sha256"):
                if j[fld] != f[fld]:
                    raise AssertionError("K9_final cert mismatch shard %d field %s: %r != %r" %
                                         (s, fld, j[fld], f[fld]))
        print("[4] independent scan matches K9_final certificate and all 16 dedup files byte-exactly")
    else:
        print("[4] K9_final certificate not present (skipped comparison)")
    # controls certificate
    cpath = os.path.join(CERTS, "controls.json")
    if not os.path.exists(cpath):
        raise AssertionError("missing controls.json; run scripts/run_controls.py")
    ctl = json.load(open(cpath))
    assert ctl.get("all_controls_passed") is True
    assert ctl["source_sha"]["resume"] == RESUME_SRC_SHA
    assert ctl["compile_control"]["resume_binary_sha256"] == sha_file(BIN_RESUME), \
        "controls compiled resume binary SHA differs from current bin"
    assert ctl["compile_control"]["pristine_binary_sha256"] == sha_file(BIN_PRISTINE)
    assert ctl["resume_control"]["saved_lines_exactly_reproduced"] is True
    assert ctl["resume_control"]["pristine_duplicates_created"] == 2
    assert len(ctl["sample_rerun_control"]) == 5
    assert all(x["fixed_fresh_matches_saved"] and x["pristine_fresh_matches_saved"]
               for x in ctl["sample_rerun_control"])
    print("[5] positive-controls certificate verified (compile control, resume control, 5 sample reruns)")
    # exact prefix-preservation audit against saved initial snapshot
    prefix_dir = os.path.join(CERTS, "initial_prefix")
    pref = {}
    if os.path.isdir(prefix_dir):
        files = sorted(fn for fn in os.listdir(prefix_dir)
                       if re.match(r"shard_\d+_of_16\.txt$", fn))
        assert files, "empty initial_prefix snapshot"
        for fn in files:
            s = int(re.match(r"shard_(\d+)_of_16\.txt$", fn).group(1))
            init = open(os.path.join(prefix_dir, fn), "rb").read()
            final_path = canon_path(s)
            final = open(final_path, "rb").read() if os.path.exists(final_path) else b""
            if not final.startswith(init):
                raise AssertionError("initial prefix not preserved in shard %d" % s)
            pref[str(s)] = {"initial_bytes": len(init),
                            "initial_lines": init.count(b"\n"),
                            "initial_sha256": sha_bytes(init),
                            "final_bytes": len(final),
                            "final_lines": final.count(b"\n"),
                            "final_sha256": sha_bytes(final),
                            "exact_prefix_preserved": True}
        with open(os.path.join(CERTS, "prefix_preservation.json"), "w") as f:
            json.dump(pref, f, indent=2, sort_keys=True)
            f.write("\n")
        print("[6] initial-prefix preservation verified for %d pre-existing canonical shard files" %
              len(pref))
    else:
        print("[6] initial_prefix snapshot absent (prefix audit skipped)")
    complete = (tot_keys == 13434 and tot_leaves == 0 and tot_found == 0 and
                all(per[str(s)]["complete"] for s in range(16)))
    cert = {
        "canonical_cases_sha256": CASES_SHA,
        "allowed_sha256": ALLOW_SHA,
        "resume_source_sha256": RESUME_SRC_SHA,
        "pristine_source_sha256": PRISTINE_SRC_SHA,
        "resume_binary_sha256": sha_file(BIN_RESUME),
        "pristine_binary_sha256": sha_file(BIN_PRISTINE),
        "total_expected_keys": 13434,
        "total_raw_case9_lines": tot_raw,
        "total_identical_duplicate_lines_removed": tot_dups,
        "completed_unique_keys": tot_keys,
        "residual_unique_keys": 13434 - tot_keys,
        "completed_nodes": tot_nodes,
        "leaves": tot_leaves,
        "found": tot_found,
        "complete_shards": [s for s in range(16) if per[str(s)]["complete"]],
        "shards": per,
        "residual_unique_keys_sample": [[s, list(k)] for s, k in residual[:20]],
        "complete": complete,
        "exclusion_claimed": complete,
        "note": ("All 13,434 unique K=9 nonforced p4=0 reduced cases completed with "
                 "leaves=found=0: exclusion of all K=9 concentrated depth-4 signatures "
                 "for W<0." if complete else
                 "Incomplete: exact verified wall only; no exclusion claimed."),
    }
    out = os.path.join(CERTS, "k9_verify_certificate.json")
    with open(out, "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(CERTS, "k9_status.txt"), "w") as f:
        f.write("completed_unique_keys=%d\nresidual_unique_keys=%d\n" %
                (tot_keys, 13434 - tot_keys))
        f.write("completed_nodes=%d\nleaves=%d\nfound=%d\n" % (tot_nodes, tot_leaves, tot_found))
        f.write("complete_shards=%s\ncomplete=%s\nexclusion_claimed=%s\n" %
                ([s for s in range(16) if per[str(s)]["complete"]], complete, complete))
        for s in range(16):
            f.write("shard_%02d unique=%d/%d residual=%d nodes=%d leaves=%d found=%d "
                    "sha=%s dedup_sha=%s\n" %
                    (s, per[str(s)]["unique_completed"], per[str(s)]["expected_keys"],
                     per[str(s)]["residual_keys"], per[str(s)]["nodes"],
                     per[str(s)]["leaves"], per[str(s)]["found"],
                     (per[str(s)]["file_sha256"] or "-")[:16],
                     per[str(s)]["canonical_dedup_sha256"][:16]))
    print(open(os.path.join(CERTS, "k9_status.txt")).read())
    if complete:
        print("K9_VERIFY_PASSED COMPLETE (exclusion claimed)")
    else:
        print("K9_VERIFY_PASSED WALL completed=%d/13434 residual=%d nodes=%d leaves=%d found=%d" %
              (tot_keys, 13434 - tot_keys, tot_nodes, tot_leaves, tot_found))

if __name__ == "__main__":
    main()

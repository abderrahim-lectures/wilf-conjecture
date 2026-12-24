#!/usr/bin/env python3
"""D8 independent audit of D1's (q,|L|)=(4,34) package.

Independently checks (exact integers / SHA-256 only):
  * inherited source byte identity against research/topheavy-beyond-9/D4_q4_L33
    (all files identical except verify_all.py; verify_all.py equals the
    inherited file after the documented exact L=33->L=34 constant/path
    substitutions, no logic changes) and fresh build hash of search_q4;
  * decompressed q4_L34_sigs.txt.gz SHA 497975ac..., 2,539,913 rows,
    103,979,167 bytes, and every row identity;
  * exact partitions: 33,200 keys = 32,796 LP cert keys + 404 survivor keys;
    LP survivor rows 4,507 == exact filter of full list by survkeys;
    4,507 = 2,242 sharp cert keys + 2,265 sharp feasible full keys;
    2,265 = 1,395 width cert keys + 870 width feasible full keys; width
    feasible rows all W<0, pq=0, W in [-22,-1]; width_fail empty;
  * search logs: 22 shards contiguous covering rows 0..869, per-row
    leaves=valid=found=0, nodes sum 245,132,488, canonical log SHA
    d6481dbef1ec4fdfcb67f2b8cd51e180aaa616fae7d4196b7023395407234442,
    summary JSON consistent;
  * positive control logs: 6,948-row exhaustive and 500-row random pruned
    vs unpruned row-equal valid/found, all valid>0, found=0, exact totals;
  * repTab bound script output REP_BOUND checked=8623 rows=870 max_entry=180.
Does NOT re-run the Fraction certificate verifiers (that is D1's
verify_all.py --saved-only, run separately by D8 integration); the hash and
partition checks here are independent code.
Writes logs/d1_q4_L34_audit.json and prints D1_Q4_L34_AUDIT_PASSED.
"""
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D1 = os.path.join(REPO, "research", "topheavy-beyond-11", "D1_q4_L34")
D4 = os.path.join(REPO, "research", "topheavy-beyond-9", "D4_q4_L33")
LOGDIR = os.path.join(PKG, "logs")
WORK = os.path.join(PKG, "work", "d1_audit")
os.makedirs(LOGDIR, exist_ok=True)
os.makedirs(WORK, exist_ok=True)

EXP_FULL_ROWS = 2539913
EXP_FULL_SHA = "497975ac5820539c8830040ff43ccba20a90753001c3be5f8e74980f7a047702"
EXP_FULL_BYTES = 103979167
EXP_KEYS = 33200
EXP_LP_CERTS = 32796
EXP_SURV_KEYS = 404
EXP_LP_SURV = 4507
EXP_SHARP_CERTS = 2242
EXP_SHARP_FEAS = 2265
EXP_WIDTH_CERTS = 1395
EXP_WIDTH_FEAS = 870
EXP_SEARCH_NODES = 245132488
EXP_SEARCH_SHA = "d6481dbef1ec4fdfcb67f2b8cd51e180aaa616fae7d4196b7023395407234442"


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def lp_key(v):
    a = tuple(v[1:4])
    p = (a[0] + 1, v[4], v[5])
    return (a, p, v[9])


def full_key(v):
    a = tuple(v[1:4])
    p = (a[0] + 1, v[4], v[5])
    return (a, p, v[9], v[11], v[13])


def cert_full_key(rec):
    return (tuple(rec["alpha"]), tuple(rec["p"]), rec["aq"], rec["m"], rec["rho"])


def check_row(v, need_neg=False):
    assert len(v) == 16, ("len", v)
    L0, a1, a2, a3, p2, p3, n, D, delta, aq, pq, m, e, rho, z1, z2 = v
    assert z1 == 0 and z2 == 0
    p1 = a1 + 1
    assert n == p1 + p2 + p3
    H = 1 + a1 + a2 + a3
    assert D == H - n
    assert delta == 2 * a1 + a2
    assert m == H + aq + pq
    assert e == n + pq
    assert L0 == 4 + 3 * a1 + 2 * a2 + a3
    assert 0 <= rho <= m - 2
    assert a1 <= m - 1 - rho
    c = 4 * m - rho
    W0 = n * L0 - 4 * (m - pq) + rho
    W = e * L0 - c
    assert W == W0 + pq * (L0 - 4)
    assert a1 >= 0 and a2 >= 0 and a3 >= 0 and p2 >= 0 and p3 >= 0
    assert aq >= 0 and pq >= 0
    if need_neg:
        assert W < 0, ("W>=0", v)
    return W0, W


def check_inherited():
    files = sorted(f for f in os.listdir(os.path.join(D1, "src"))
                   if os.path.isfile(os.path.join(D1, "src", f)))
    same = []
    for f in files:
        if f == "verify_all.py":
            continue
        a = os.path.join(D1, "src", f)
        b = os.path.join(D4, "src", f)
        assert os.path.exists(b), ("missing inherited", f)
        assert open(a, "rb").read() == open(b, "rb").read(), ("differs", f)
        same.append(f)
    old = open(os.path.join(D4, "src", "verify_all.py")).read()
    new = open(os.path.join(D1, "src", "verify_all.py")).read()
    repls = [
        ("Exact verifier for direction D4: exclusion of (q,|L|)=(4,33).",
         "Exact verifier for direction D1: exclusion of (q,|L|)=(4,34)."),
        ("1,874,601", "2,539,913"), ("21,572", "32,796"), ("298", "404"),
        ("21,870", "33,200"), ("2,972", "4,507"), ("1,471", "2,242"),
        ("1,501", "2,265"), ("1,817 = 1,136 + 681", "2,265 = 1,395 + 870"),
        ("1,136", "1,395"), ("50,099,681", "245,132,488"), ("681", "870"),
        ("1874601", "2539913"),
        ("303528e2f0258b89b48a83d98f58c53e0e7c5812f2ff27e78e6db3a2a68eb130",
         "497975ac5820539c8830040ff43ccba20a90753001c3be5f8e74980f7a047702"),
        ("27046", "33200"), ("26700", "32796"), ("346", "404"),
        ("3642", "4507"), ("1825", "2242"), ("1817", "2265"),
        ("1136", "1395"), ("102433430", "245132488"),
        ("409fb6bad720ea7156d94f3ddc140e68eafeff896a4927fbb7065a2f24ef7df1",
         "d6481dbef1ec4fdfcb67f2b8cd51e180aaa616fae7d4196b7023395407234442"),
        ("[-21, -1]", "[-22, -1]"), ("'4', '33'", "'4', '34'"),
        ("L=33", "L=34"), ("L33", "L34"), ("!= 33", "!= 34"),
        ("q4_L33", "q4_L34"), ("D4_Q4_L33_VERIFY_PASSED", "D4_Q4_L34_VERIFY_PASSED"),
    ]
    x = old
    for a, b in repls:
        x = x.replace(a, b)
    assert x == new, "verify_all.py differs by more than documented constants/paths"
    # fresh build of search_q4 matches saved binary
    out = os.path.join(WORK, "search_q4")
    r = subprocess.run(["g++", "-O3", "-std=c++17", "-o", out,
                        os.path.join(D1, "src", "search_q4.cpp")],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    bsha = sha_file(out)
    assert bsha == sha_file(os.path.join(D1, "build", "search_q4")), "binary mismatch"
    return len(same), bsha


def main():
    log = []

    def out(s):
        print(s)
        log.append(s)

    out("== D1 (q,|L|)=(4,34) independent audit ==")
    nsame, bsha = check_inherited()
    out("inherited sources: %d files byte-identical to D4_q4_L33; verify_all.py equals "
        "documented L=33->34 substitution; fresh search_q4 build sha=%s OK" % (nsame, bsha))

    # ---- full enumeration + LP partition ----
    surv_recs = []
    for ln in open(os.path.join(D1, "data", "q4_L34_survkeys.jsonl")):
        if ln.strip():
            rec = json.loads(ln)
            assert not rec.get("fail")
            surv_recs.append((tuple(rec["alpha"]), tuple(rec["p"]), rec["aq"]))
    surv_keys = set(surv_recs)
    assert len(surv_keys) == EXP_SURV_KEYS and len(surv_recs) == EXP_SURV_KEYS
    all_keys = set()
    nrows = 0
    nbytes = 0
    h = hashlib.sha256()
    lp_filtered = []
    with gzip.open(os.path.join(D1, "data", "q4_L34_sigs.txt.gz"), "rb") as f:
        buf = b""
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
            nbytes += len(chunk)
            buf += chunk
            lines = buf.split(b"\n")
            buf = lines.pop()
            for raw in lines:
                if not raw.strip():
                    continue
                v = tuple(map(int, raw.split()))
                check_row(v)
                all_keys.add(lp_key(v))
                if lp_key(v) in surv_keys:
                    lp_filtered.append(v)
                nrows += 1
        if buf.strip():
            v = tuple(map(int, buf.split()))
            check_row(v)
            all_keys.add(lp_key(v))
            if lp_key(v) in surv_keys:
                lp_filtered.append(v)
            nrows += 1
    assert nrows == EXP_FULL_ROWS, nrows
    assert nbytes == EXP_FULL_BYTES, nbytes
    assert h.hexdigest() == EXP_FULL_SHA, h.hexdigest()
    assert len(all_keys) == EXP_KEYS, len(all_keys)
    cert_keys = set()
    ncert = 0
    with gzip.open(os.path.join(D1, "data", "q4_L34_farkas.jsonl.gz"), "rt") as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            ncert += 1
            assert rec.get("q") == 4 and len(rec["alpha"]) == 3 and len(rec["p"]) == 3
            k = (tuple(rec["alpha"]), tuple(rec["p"]), rec["aq"])
            assert k in all_keys and k not in cert_keys
            cert_keys.add(k)
    assert ncert == EXP_LP_CERTS and len(cert_keys) == EXP_LP_CERTS
    assert cert_keys.isdisjoint(surv_keys)
    assert cert_keys | surv_keys == all_keys
    saved_lp = [tuple(map(int, ln.split())) for ln in open(os.path.join(D1, "data", "q4_L34_lp_surv.txt")) if ln.strip()]
    assert len(saved_lp) == EXP_LP_SURV and len(set(saved_lp)) == EXP_LP_SURV
    assert saved_lp == lp_filtered, "LP survivor row list differs from independent filter"
    lp_set = set(saved_lp)
    lp_full = {full_key(v) for v in saved_lp}
    assert len(lp_full) == EXP_LP_SURV
    out("full rows=%d bytes=%d sha=%s keys=%d; LP partition 32796+404=33200 exact; "
        "LP survivor rows=%d exact filter match" %
        (nrows, nbytes, h.hexdigest(), len(all_keys), len(saved_lp)))

    # ---- sharp partition ----
    sharp_cert = set()
    nsharp = 0
    with gzip.open(os.path.join(D1, "data", "q4_L34_sharp_farkas.jsonl.gz"), "rt") as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            nsharp += 1
            assert rec.get("q") == 4 and rec.get("L") == 34
            assert len(rec["alpha"]) == 3 and len(rec["p"]) == 3
            k = cert_full_key(rec)
            assert k in lp_full and k not in sharp_cert
            sharp_cert.add(k)
    sharp_rows = [tuple(map(int, ln.split())) for ln in open(os.path.join(D1, "data", "q4_L34_sharp_feasible.txt")) if ln.strip()]
    assert len(sharp_rows) == EXP_SHARP_FEAS and len(set(sharp_rows)) == EXP_SHARP_FEAS
    sharp_keys = set()
    for v in sharp_rows:
        assert v in lp_set
        check_row(v)
        fk = full_key(v)
        assert fk not in sharp_keys
        sharp_keys.add(fk)
    assert nsharp == EXP_SHARP_CERTS and len(sharp_cert) == EXP_SHARP_CERTS
    assert sharp_cert.isdisjoint(sharp_keys) and sharp_cert | sharp_keys == lp_full
    out("sharp partition 2242+2265=4507 exact")

    # ---- width partition ----
    width_cert = set()
    nwidth = 0
    with gzip.open(os.path.join(D1, "data", "q4_L34_width_farkas.jsonl.gz"), "rt") as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            nwidth += 1
            assert rec.get("q") == 4 and rec.get("L") == 34
            assert len(rec["alpha"]) == 3 and len(rec["p"]) == 3
            k = cert_full_key(rec)
            assert k in sharp_keys and k not in width_cert
            width_cert.add(k)
    width_rows = [tuple(map(int, ln.split())) for ln in open(os.path.join(D1, "data", "q4_L34_width_feasible.txt")) if ln.strip()]
    assert len(width_rows) == EXP_WIDTH_FEAS and len(set(width_rows)) == EXP_WIDTH_FEAS
    sharp_set = set(sharp_rows)
    width_keys = set()
    wvals = []
    pqs = set()
    for v in width_rows:
        assert v in sharp_set
        W0, W = check_row(v, need_neg=True)
        wvals.append(W)
        pqs.add(v[10])
        fk = full_key(v)
        assert fk not in width_keys
        width_keys.add(fk)
    assert nwidth == EXP_WIDTH_CERTS and len(width_cert) == EXP_WIDTH_CERTS
    assert width_cert.isdisjoint(width_keys) and width_cert | width_keys == sharp_keys
    assert pqs == {0}
    assert min(wvals) == -22 and max(wvals) == -1
    wf = os.path.join(D1, "data", "q4_L34_width_fail.txt")
    assert os.path.getsize(wf) == 0 and sha_file(wf) == hashlib.sha256(b"").hexdigest()
    out("width partition 1395+870=2265 exact; width-feasible rows W<0 pq=0 W=[-22,-1]; width_fail empty")

    # ---- search logs ----
    sj = json.load(open(os.path.join(D1, "results", "search_summary.json")))
    assert sj["q"] == 4 and sj["mode"] == 1 and sj["rows"] == EXP_WIDTH_FEAS
    assert sj["canonical_sha256"] == EXP_SEARCH_SHA
    assert sj["totals"] == {"found": 0, "leaves": 0, "nodes": EXP_SEARCH_NODES, "valid": 0}
    canon_path = os.path.join(D1, "results", "search_canonical.log")
    assert sha_file(canon_path) == EXP_SEARCH_SHA
    canon_lines = [ln.rstrip("\n") for ln in open(canon_path)]
    assert len(canon_lines) == EXP_WIDTH_FEAS + 1
    row_re = re.compile(r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
    all_row_lines = []
    nodes_sum = 0
    for i, ln in enumerate(canon_lines[:-1]):
        m = row_re.match(ln)
        assert m and int(m.group(1)) == i, ln
        nodes = int(m.group(2))
        assert int(m.group(3)) == 0 and int(m.group(4)) == 0 and int(m.group(5)) == 0
        nodes_sum += nodes
        all_row_lines.append(ln)
    assert nodes_sum == EXP_SEARCH_NODES
    m = re.match(r"^DONE q=4 mode=1 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$",
                 canon_lines[-1])
    assert m and tuple(map(int, m.groups())) == (EXP_WIDTH_FEAS, EXP_SEARCH_NODES, 0, 0, 0)
    # shard files
    assert len(sj["shards"]) == 22
    pos = 0
    for sh in sj["shards"]:
        assert sh["start"] == pos
        pos = sh["end"]
        p = os.path.join(D1, "results", "search_shards", sh["file"])
        assert sha_file(p) == sh["sha256"]
        data = open(p).read().splitlines()
        n = sh["end"] - sh["start"]
        assert len(data) == n + 1
        assert data[:-1] == all_row_lines[sh["start"]:sh["end"]]
        assert data[-1] == "DONE q=4 mode=%d rows=%d start=%d end=%d nodes=%d leaves=%d valid=%d found=%d" % (
            1, n, sh["start"], sh["end"], sh["nodes"], sh["leaves"], sh["valid"], sh["found"])
        assert sh["leaves"] == 0 and sh["valid"] == 0 and sh["found"] == 0
    assert pos == EXP_WIDTH_FEAS
    out("search: 870 rows / 22 contiguous shards / nodes=%d leaves=valid=found=0 / canonical sha=%s OK" %
        (nodes_sum, EXP_SEARCH_SHA))

    # ---- controls ----
    def parse_log(path):
        rows = {}
        done = None
        for ln in open(path):
            ln = ln.rstrip("\n")
            if ln.startswith("ROW "):
                t = ln.split()
                rows[int(t[1])] = {k: int(v) for k, v in (x.split("=") for x in t[2:])}
            elif ln.startswith("DONE "):
                t = ln.split()
                done = {k: int(v) for k, v in (x.split("=") for x in t[1:])}
            else:
                assert False, ln
        return rows, done

    r0, d0 = parse_log(os.path.join(D1, "results", "controls_mode0.log"))
    r1, d1 = parse_log(os.path.join(D1, "results", "controls_mode1.log"))
    assert len(r0) == len(r1) == 6948
    for i in range(6948):
        assert r0[i]["valid"] == r1[i]["valid"] and r0[i]["found"] == r1[i]["found"]
        assert r1[i]["valid"] > 0 and r1[i]["found"] == 0
    assert (d0["nodes"], d0["leaves"], d0["valid"], d0["found"]) == (1665616, 737921, 69649, 0)
    assert (d1["nodes"], d1["leaves"], d1["valid"], d1["found"]) == (1443341, 435707, 69649, 0)
    q0, e0 = parse_log(os.path.join(D1, "results", "controls_random_mode0.log"))
    q1, e1 = parse_log(os.path.join(D1, "results", "controls_random_mode1.log"))
    assert len(q0) == len(q1) == 500
    for i in range(500):
        assert q0[i]["valid"] == q1[i]["valid"] and q0[i]["found"] == q1[i]["found"]
        assert q1[i]["valid"] > 0 and q1[i]["found"] == 0
    assert (e0["nodes"], e0["leaves"], e0["valid"], e0["found"]) == (6258344, 132028, 7981, 0)
    assert (e1["nodes"], e1["leaves"], e1["valid"], e1["found"]) == (6209839, 40638, 7981, 0)
    out("controls: 6948 exhaustive + 500 random rows row-equal valid/found; expected totals exact; found=0")

    # ---- repTab bound ----
    r = subprocess.run([sys.executable, os.path.join(D1, "src", "check_rep_bound.py"),
                        os.path.join(D1, "data", "q4_L34_width_feasible.txt")],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    assert "REP_BOUND checked=8623 rows=870 max_entry=180 cap=4000000000000000000" in r.stdout, r.stdout
    assert "REP_BOUND_OK" in r.stdout
    out("repTab bound: checked=8623 rows=870 max_entry=180 < 4e18 OK")

    out("D1_Q4_L34_AUDIT_PASSED")
    res = {
        "full_rows": nrows, "full_sha": h.hexdigest(), "full_bytes": nbytes,
        "keys": len(all_keys), "lp_certs": ncert, "surv_keys": len(surv_keys),
        "lp_surv_rows": len(saved_lp), "sharp_certs": nsharp,
        "sharp_feas": len(sharp_rows), "width_certs": nwidth,
        "width_feas": len(width_rows), "search_nodes": nodes_sum,
        "search_sha": EXP_SEARCH_SHA, "search_rows": EXP_WIDTH_FEAS,
        "search_leaves": 0, "search_valid": 0, "search_found": 0,
        "controls_rows": 6948, "random_controls_rows": 500,
        "inherited_same_files": nsame, "search_q4_binary_sha": bsha,
        "status": "D1_Q4_L34_AUDIT_PASSED",
    }
    with open(os.path.join(LOGDIR, "d1_q4_L34_audit.json"), "w") as f:
        json.dump(res, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(LOGDIR, "d1_q4_L34_audit.log"), "w") as f:
        f.write("\n".join(log) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Positive/regression controls for the K=12 forced-both campaign.

1. K=11 regression brute controls from D10 (m=13..24 rho<=4):
   brute_cases_none.txt (allow NONE) and brute_cases_tuple.txt + allowed,
   rerun with our audited binary --batchK 11; every CASE11 line must equal
   the D10 saved output byte-for-byte and found counts must match
   brute_expected_*.txt (total found 92 each).
2. K=11 deterministic 15-case sample rerun from K11 package canonical data;
   rerun from scratch and compare full CASE11 lines byte-identically to
   saved K11 shard lines.
3. K=12 independent brute small control: bin/audit_k12_brute m=14..24
   rho<=4 (direct definition-level enumeration) rerun and compared to saved
   work/brute_k12 files; engine run on those files returns zero lines/found.
4. K=12 deterministic sample rerun: fixed canonical case indices spread over
   the canonical file, filtered to keys already completed in saved shards;
   rerun from scratch and compare full CASE12 lines byte-identically.
All arithmetic is exact integer; only SHA-256 and text parsing used.
"""
import hashlib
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
K11 = os.path.join(REPO, "research", "topheavy-beyond-10", "K11")
BIN = os.path.join(PKG, "bin", "search_k12_gen")
BRUTE = os.path.join(PKG, "work", "brute_k12")
WORK = os.path.join(PKG, "work")
LOGDIR = os.path.join(PKG, "logs")

K11_SAMPLE_IDX = [0, 7, 100, 999, 5000, 12345, 23456, 30000, 38000, 42000,
                  44000, 45500, 46176, 46300, 46686]
K12_SAMPLE_IDX = [0, 7, 100, 999, 5000, 15000, 30000, 50000, 70000, 85000,
                  90000, 95000, 98000, 100000, 116857]

PAT11 = re.compile(
    r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
PAT12 = re.compile(
    r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def parse_file(fn, K):
    pat = PAT11 if K == 11 else PAT12
    out = {}
    lines = {}
    order = []
    if not os.path.exists(fn):
        return out, lines, order
    with open(fn) as f:
        for ln in f:
            s = ln.rstrip("\n")
            if not s:
                continue
            m = pat.match(s)
            assert m, (fn, s[:120])
            a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
            D = list(map(int, m.group(11).split(",")))
            assert len(D) == K + 1 and D[0] == 1 and sum(D) == nd, (fn, s[:120])
            key = (a2, a3, a4, de, rho, p4)
            assert key not in out, (fn, key)
            out[key] = dict(line=s, dmax=dmax, nodes=nd, leaves=lv, found=fd, D=D)
            lines[key] = s
            order.append(key)
    return out, lines, order


def main():
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(LOGDIR, exist_ok=True)
    logs = []

    def log(s):
        print(s)
        logs.append(s)

    log("== K12 forced-both controls 1: K=11 regression brute (D10 data) ==")
    bdir = os.path.join(D10, "work", "brute_k11")
    # none
    out_none = os.path.join(WORK, "control_brute_k11_none.txt")
    if os.path.exists(out_none):
        os.remove(out_none)
    subprocess.run([BIN, "--batchK", "11", "--batch",
                    os.path.join(bdir, "brute_cases_none.txt"), "NONE",
                    out_none, "0", "1"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_none, _, _ = parse_file(out_none, 11)
    saved_none, saved_lines_none, _ = parse_file(os.path.join(bdir, "brute_out_none.txt"), 11)
    exp_none = {}
    for ln in open(os.path.join(bdir, "brute_expected_none.txt")):
        a2, a3, a4, rho, p4, c = map(int, ln.split())
        exp_none[(a2, a3, a4, rho, p4)] = c
    assert len(got_none) == 6 and set(got_none) == set(saved_none)
    tot_found = 0
    for key, v in got_none.items():
        a2, a3, a4, de, rho, p4 = key
        c = exp_none[(a2, a3, a4, rho, p4)]
        assert v["found"] == c, (key, v["found"], c)
        assert v["line"] == saved_lines_none.get(key), key
        assert v["dmax"] == 66, key
        tot_found += v["found"]
    assert tot_found == 92, tot_found
    log("k11_brute_none: groups=%d total_found=%d total_nodes=%d byte_identical=YES" %
        (len(got_none), tot_found, sum(v["nodes"] for v in got_none.values())))

    # tuple
    out_tup = os.path.join(WORK, "control_brute_k11_tuple.txt")
    if os.path.exists(out_tup):
        os.remove(out_tup)
    subprocess.run([BIN, "--batchK", "11", "--batch",
                    os.path.join(bdir, "brute_cases_tuple.txt"),
                    os.path.join(bdir, "brute_allowed_tuple.txt"), out_tup, "0", "1"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_tup, _, _ = parse_file(out_tup, 11)
    saved_tup, saved_lines_tup, _ = parse_file(os.path.join(bdir, "brute_out_tuple.txt"), 11)
    exp_tup = []
    for ln in open(os.path.join(bdir, "brute_expected_tuple.txt")):
        a2, a3, a4, rho, p4, U, V, W, c = map(int, ln.split())
        exp_tup.append(((a2, a3, a4, rho, p4), U, V, W, c))
    assert len(got_tup) == 6 and set(got_tup) == set(saved_tup)
    tot_found_t = 0
    for (kp, U, V, W, c) in exp_tup:
        matches = [k for k in got_tup if (k[0], k[1], k[2], k[4], k[5]) == kp]
        assert len(matches) == 1
        key = matches[0]
        v = got_tup[key]
        assert v["found"] == c, (key, v["found"], c)
        assert v["line"] == saved_lines_tup.get(key), key
        assert v["dmax"] == 66 - (U + key[0]), key
        tot_found_t += v["found"]
    assert tot_found_t == 92, tot_found_t
    log("k11_brute_tuple: groups=%d total_found=%d total_nodes=%d dmax=MAXA-g OK byte_identical=YES" %
        (len(got_tup), tot_found_t, sum(v["nodes"] for v in got_tup.values())))

    log("== K12 forced-both controls 2: K=11 deterministic sample rerun ==")
    all_lines = [ln for ln in open(os.path.join(K11, "data", "k11_forced_cases_search.txt")) if ln.strip()]
    assert len(all_lines) == 46687
    sample_keys = {}
    for i in K11_SAMPLE_IDX:
        p = all_lines[i].split()
        sample_keys[tuple(map(int, p[1:7]))] = all_lines[i]
    saved = {}
    for si in range(16):
        fn = os.path.join(K11, "outputs", "shards", "shard_%02d_of_16.txt" % si)
        if not os.path.exists(fn):
            continue
        for ln in open(fn):
            if not ln.strip():
                continue
            m = PAT11.match(ln.strip())
            assert m
            key = tuple(map(int, m.groups()[:6]))
            if key in sample_keys:
                saved[key] = ln.strip()
    run_keys = [k for k in sample_keys if k in saved]
    if run_keys:
        scases = os.path.join(WORK, "control_k11_sample_cases.txt")
        with open(scases, "w") as f:
            for k in run_keys:
                f.write(sample_keys[k])
        sout = os.path.join(WORK, "control_k11_sample_out.txt")
        if os.path.exists(sout):
            os.remove(sout)
        subprocess.run([BIN, "--batchK", "11", "--batch", scases,
                        os.path.join(K11, "data", "k11_allowed_full.txt"), sout, "0", "1"],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        got, _, _ = parse_file(sout, 11)
        assert set(got) == set(run_keys)
        tot = 0
        for k in run_keys:
            assert got[k]["line"] == saved[k], (k, "K11 sample rerun differs")
            tot += got[k]["nodes"]
        log("k11_sample_rerun: %d/%d indices present, all byte_identical, nodes=%d" %
            (len(run_keys), len(K11_SAMPLE_IDX), tot))
    else:
        log("k11_sample_rerun: no saved sample keys available")

    log("== K12 forced-both controls 3: K=12 brute small m=14..24 rho<=4 ==")
    recheck_dir = os.path.join(WORK, "brute_k12_recheck")
    os.makedirs(recheck_dir, exist_ok=True)
    p = subprocess.run([os.path.join(PKG, "bin", "audit_k12_brute"), "14", "24", "4", recheck_dir],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, check=True)
    assert "BRUTE_K12 m=14..24 rho<=4 realizations=0 sig_groups=0 tuple_groups=0" in p.stdout, p.stdout
    for fn in ["brute_cases_none.txt", "brute_expected_none.txt", "brute_cases_tuple.txt",
               "brute_allowed_tuple.txt", "brute_expected_tuple.txt"]:
        a = open(os.path.join(BRUTE, fn), "rb").read()
        b = open(os.path.join(recheck_dir, fn), "rb").read()
        assert a == b and a == b"", (fn, len(a), len(b))
    out_bn = os.path.join(WORK, "control_brute_k12_none.txt")
    if os.path.exists(out_bn):
        os.remove(out_bn)
    subprocess.run([BIN, "--batch", os.path.join(BRUTE, "brute_cases_none.txt"), "NONE",
                    out_bn, "0", "1"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_bn, _, _ = parse_file(out_bn, 12)
    assert len(got_bn) == 0
    log("k12_brute_small_m14_24_rho4: realizations=0 groups=0 engine_found=0 files_identical=YES")

    log("== K12 forced-both controls 4: K12 deterministic sample rerun ==")
    cases_path = os.path.join(PKG, "data", "k12_forced_cases_search.txt")
    all_lines = [ln for ln in open(cases_path) if ln.strip()]
    assert len(all_lines) == 116858
    sample_rows = []
    for i in K12_SAMPLE_IDX:
        p = all_lines[i].split()
        key = tuple(map(int, p[1:7]))
        sample_rows.append((i, key, all_lines[i]))
    saved12 = {}
    for si in range(48):
        fn = os.path.join(PKG, "outputs", "shards", "shard_%02d_of_48.txt" % si)
        if not os.path.exists(fn):
            continue
        for ln in open(fn):
            if not ln.strip():
                continue
            m = PAT12.match(ln.strip())
            assert m
            key = tuple(map(int, m.groups()[:6]))
            saved12[key] = ln.strip()
    run_rows = [(i, k, line) for i, k, line in sample_rows if k in saved12]
    if run_rows:
        scases = os.path.join(WORK, "control_k12_sample_cases.txt")
        with open(scases, "w") as f:
            for _, _, line in run_rows:
                f.write(line)
        sout = os.path.join(WORK, "control_k12_sample_out.txt")
        if os.path.exists(sout):
            os.remove(sout)
        subprocess.run([BIN, "--batch", scases, os.path.join(PKG, "data", "k12_allowed_full.txt"),
                        sout, "0", "1"], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        got, _, _ = parse_file(sout, 12)
        assert set(got) == {k for _, k, _ in run_rows}
        tot = 0
        for _, k, _ in run_rows:
            assert got[k]["line"] == saved12[k], (k, "K12 sample rerun differs")
            tot += got[k]["nodes"]
        log("k12_sample_rerun: %d/%d indices present, all byte_identical, nodes=%d" %
            (len(run_rows), len(K12_SAMPLE_IDX), tot))
    else:
        log("k12_sample_rerun: no sample keys completed yet")

    log("K12_FORCED_CONTROLS_PASSED")
    with open(os.path.join(LOGDIR, "controls.log"), "w") as f:
        f.write("\n".join(logs) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

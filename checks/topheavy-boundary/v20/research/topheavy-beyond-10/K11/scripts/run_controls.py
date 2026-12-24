#!/usr/bin/env python3
"""Positive controls for the K=11 forced-both exact search.

1. Brute-force K=11 controls from D10 (m=13..25, rho<=4):
   - brute_cases_none.txt with allow=NONE (6 groups; 92 realizations expected)
   - brute_cases_tuple.txt with brute_allowed_tuple.txt (6 tuple groups)
   Rerun with our audited binary bin/search_k11_gen and compare every
   CASE11 line (key, nodes, leaves, found, D) to the D10 saved outputs and
   expected counts.
2. Deterministic sample rerun: fixed case line indices spread over the whole
   canonical 46,687-row case file; every completed sample key is rerun from
   scratch and its full CASE11 output line must equal the saved shard line
   byte-for-byte (exact determinism / node-count control).
All arithmetic is exact integer; only SHA-256 and text parsing used.
"""
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
BIN = os.path.join(PKG, "bin", "search_k11_gen")
CONTROLS = os.path.join(PKG, "controls")
WORK = os.path.join(PKG, "work")
LOGDIR = os.path.join(PKG, "logs")

# fixed deterministic sample of canonical case line indices (0-based)
SAMPLE_IDX = [0, 7, 100, 999, 5000, 12345, 23456, 30000, 38000, 42000,
              44000, 45500, 46176, 46300, 46686]

PAT = re.compile(
    r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def parse_file(fn):
    out = {}
    lines = {}
    order = []
    with open(fn) as f:
        for ln in f:
            s = ln.rstrip("\n")
            if not s:
                continue
            m = PAT.match(s)
            assert m, (fn, s[:120])
            a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
            D = list(map(int, m.group(11).split(",")))
            assert len(D) == 12 and D[0] == 1 and sum(D) == nd, (fn, s[:120])
            key = (a2, a3, a4, de, rho, p4)
            assert key not in out, (fn, key)
            out[key] = dict(line=s, dmax=dmax, nodes=nd, leaves=lv, found=fd, D=D)
            lines[key] = s
            order.append(key)
    return out, lines, order


def main():
    os.makedirs(CONTROLS, exist_ok=True)
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(LOGDIR, exist_ok=True)
    logs = []

    def log(s):
        print(s)
        logs.append(s)

    log("== K11 forced-both controls 1: brute K=11 (D10 scripts/data) ==")
    bdir = os.path.join(D10, "work", "brute_k11")
    # none control
    out_none = os.path.join(CONTROLS, "brute_out_none.txt")
    if os.path.exists(out_none):
        os.remove(out_none)
    subprocess.run([BIN, "--batch", os.path.join(bdir, "brute_cases_none.txt"), "NONE",
                    out_none, "0", "1"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_none, _, order_none = parse_file(out_none)
    saved_none, saved_lines_none, _ = parse_file(os.path.join(bdir, "brute_out_none.txt"))
    exp_none = {}
    for ln in open(os.path.join(bdir, "brute_expected_none.txt")):
        a2, a3, a4, rho, p4, c = map(int, ln.split())
        exp_none[(a2, a3, a4, rho, p4)] = c
    assert len(got_none) == 6 and set(got_none) == set(saved_none)
    assert {(k[0],k[1],k[2],k[4],k[5]) for k in got_none} == set(exp_none)
    # saved keys map: use (a2,a3,a4,rho,p4) comparison of found counts
    tot_found_none = 0
    for key, v in got_none.items():
        a2, a3, a4, de, rho, p4 = key
        c = exp_none[(a2, a3, a4, rho, p4)]
        assert v["found"] == c, (key, v["found"], c)
        assert v["line"] == saved_lines_none.get(key), (key, "not byte-identical to D10 saved")
        assert v["leaves"] == saved_none[key]["leaves"]
        assert v["dmax"] == 66
        tot_found_none += v["found"]
    assert tot_found_none == 92, tot_found_none
    log("brute_none: groups=%d total_found=%d total_nodes=%d byte-identical_to_D10_saved=YES" %
        (len(got_none), tot_found_none, sum(v["nodes"] for v in got_none.values())))

    # tuple control
    out_tup = os.path.join(CONTROLS, "brute_out_tuple.txt")
    if os.path.exists(out_tup):
        os.remove(out_tup)
    subprocess.run([BIN, "--batch", os.path.join(bdir, "brute_cases_tuple.txt"),
                    os.path.join(bdir, "brute_allowed_tuple.txt"), out_tup, "0", "1"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_tup, _, order_tup = parse_file(out_tup)
    saved_tup, saved_lines_tup, _ = parse_file(os.path.join(bdir, "brute_out_tuple.txt"))
    exp_tup = []
    for ln in open(os.path.join(bdir, "brute_expected_tuple.txt")):
        a2, a3, a4, rho, p4, U, V, W, c = map(int, ln.split())
        exp_tup.append(((a2, a3, a4, rho, p4), U, V, W, c))
    assert len(got_tup) == 6 and set(got_tup) == set(saved_tup)
    tot_found_tup = 0
    for (kp, U, V, W, c), sline in zip(exp_tup, saved_lines_tup.values()):
        key = [k for k in got_tup if (k[0], k[1], k[2], k[4], k[5]) == kp]
        assert len(key) == 1
        key = key[0]
        v = got_tup[key]
        assert v["found"] == c, (key, v["found"], c)
        assert v["line"] == saved_lines_tup[key], (key, "not byte-identical to D10 saved")
        tot_found_tup += v["found"]
    assert tot_found_tup == 92, tot_found_tup
    # tuple dmax must equal MAXA - g for each group
    for (kp, U, V, W, c) in exp_tup:
        key = [k for k in got_tup if (k[0], k[1], k[2], k[4], k[5]) == kp][0]
        assert got_tup[key]["dmax"] == 66 - (U + key[0]), (key, got_tup[key]["dmax"], U)
    log("brute_tuple: groups=%d total_found=%d total_nodes=%d dmax=MAXA-g OK byte-identical_to_D10_saved=YES" %
        (len(got_tup), tot_found_tup, sum(v["nodes"] for v in got_tup.values())))

    log("== K11 forced-both controls 2: deterministic sample rerun ==")
    cases_path = os.path.join(PKG, "data", "k11_forced_cases_search.txt")
    all_lines = [ln for ln in open(cases_path) if ln.strip()]
    assert len(all_lines) == 46687
    sample_rows = []
    for i in SAMPLE_IDX:
        p = all_lines[i].split()
        key = tuple(map(int, p[1:7]))
        sample_rows.append((i, key, all_lines[i]))
    # load saved shard outputs and collect those sample keys already completed
    saved = {}
    for si in range(16):
        fn = os.path.join(PKG, "outputs", "shards", "shard_%02d_of_16.txt" % si)
        if not os.path.exists(fn):
            continue
        for ln in open(fn):
            if not ln.strip():
                continue
            m = PAT.match(ln.strip())
            assert m
            key = tuple(map(int, m.groups()[:6]))
            if key in {k for _, k, _ in sample_rows}:
                saved[key] = ln.strip()
    run_rows = [(i, key, line) for i, key, line in sample_rows if key in saved]
    if not run_rows:
        log("sample_rerun: no sample keys completed yet (skipped)")
    else:
        scases = os.path.join(WORK, "control_sample_cases.txt")
        with open(scases, "w") as f:
            for _, _, line in run_rows:
                f.write(line)
        sout = os.path.join(WORK, "control_sample_out.txt")
        if os.path.exists(sout):
            os.remove(sout)
        subprocess.run([BIN, "--batch", scases, os.path.join(PKG, "data", "k11_allowed_full.txt"),
                        sout, "0", "1"], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        got, _, _ = parse_file(sout)
        assert set(got) == {k for _, k, _ in run_rows}
        tot = 0
        for _, key, _ in run_rows:
            assert got[key]["line"] == saved[key], (key, "sample rerun differs")
            tot += got[key]["nodes"]
        log("sample_rerun: %d/%d sample indices present, all byte-identical, nodes=%d" %
            (len(run_rows), len(SAMPLE_IDX), tot))
    log("K11_FORCED_CONTROLS_PASSED")
    with open(os.path.join(LOGDIR, "controls.log"), "w") as f:
        f.write("\n".join(logs) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""D8 cross-direction exact positive controls (live, small, deterministic).

Controls:
  1. K=11 engine reproducibility + brute-force agreement:
     - source/binary SHA-256 of D10 search_k11_gen.cpp, audit_k11_brute.cpp
       and binaries match the saved D10 manifest values;
     - a fresh g++ -O2 -std=c++17 rebuild in this D8 work directory is
       byte-identical to D10's audited binaries;
     - fresh brute cases (m=13..25, rho<=4) are generated and the rebuilt
       search_k11_gen is compared group-by-group against brute realizations
       (NONE and tight-tuple controls): exact found totals and D arrays.
  2. D5 (5,38) live search_v7 control on the saved 50-row actual sample:
     DONE must be q=5 rows=50 nodes=58871 leaves=0 valid=0 found=0.
  3. D9 (10,37) live fast_search control on the saved 25-row q=10 genuine
     rows: ROW lines must agree byte-for-byte with the saved D9 mode1
     control ROW lines and DONE aggregate must be rows=25 nodes=8236
     leaves=140 valid=61 found=0.
  4. K=12 nonforced reduction control is in audit_k11_k12.py (run by run_all).

All arithmetic is exact Python integers / SHA-256; no floating point is used
in any assertion (timing fields are ignored as strings).
Writes D8/logs/positive_controls.log and D8/logs/positive_controls.json.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
D8 = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(D8, "..", "..", ".."))
D10 = os.path.join(REPO, "research/topheavy-beyond-9/D10")
D5 = os.path.join(REPO, "research/topheavy-beyond-9/D5_q5_L38")
D9 = os.path.join(REPO, "research/topheavy-beyond-9/D9")
WORK = os.path.join(D8, "work", "posctrl")
BIN = os.path.join(D8, "work", "bin")
LOGDIR = os.path.join(D8, "logs")
os.makedirs(WORK, exist_ok=True)
os.makedirs(BIN, exist_ok=True)
os.makedirs(LOGDIR, exist_ok=True)

SHA_SRC_SEARCH_K11 = "129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2"
SHA_BIN_SEARCH_K11_D10 = "39655c20bae021d7cad59f8bda74a68076cb4d529fecf561e330df0f20cd0707"
SHA_SRC_AUDIT_K11 = "eea3fc56c90101a1a9b0de8c98c283e26a43442196935b9d96e565153c54f845"
SHA_BIN_AUDIT_K11_D10 = "895ccb751a85891b89fa4f0ca0cdb175e747b05121e817f212ea528fbc469a8e"

CASE11_RE = re.compile(
    r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def parse_case11(path):
    out = []
    for ln in open(path):
        if not ln.strip():
            continue
        m = CASE11_RE.match(ln.strip())
        assert m, ("bad CASE11 line", path, ln[:160])
        a, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
        D = list(map(int, m.group(11).split(",")))
        assert len(D) == 12 and D[0] == 1 and sum(D) == nodes, (path, D, nodes)
        out.append(dict(key=(a, a3, a4, rho, p4), dmax=dmax, nodes=nodes,
                        leaves=leaves, found=found, D=D))
    return out


def main():
    lines = []
    def log(s):
        print(s)
        lines.append(s)

    # 1. K11 engine rebuild and brute controls
    for p, h in (
        (os.path.join(D10, "scripts/search_k11_gen.cpp"), SHA_SRC_SEARCH_K11),
        (os.path.join(D10, "outputs/bin/search_k11_gen"), SHA_BIN_SEARCH_K11_D10),
        (os.path.join(D10, "scripts/audit_k11_brute.cpp"), SHA_SRC_AUDIT_K11),
        (os.path.join(D10, "outputs/bin/audit_k11_brute"), SHA_BIN_AUDIT_K11_D10),
    ):
        got = sha_file(p)
        assert got == h, ("D10 provenance hash mismatch", p, got, h)
    bin_search = os.path.join(BIN, "search_k11_gen")
    bin_brute = os.path.join(BIN, "audit_k11_brute")
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", bin_search,
                    os.path.join(D10, "scripts/search_k11_gen.cpp")], check=True)
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", bin_brute,
                    os.path.join(D10, "scripts/audit_k11_brute.cpp")], check=True)
    assert sha_file(bin_search) == SHA_BIN_SEARCH_K11_D10
    assert sha_file(bin_brute) == SHA_BIN_AUDIT_K11_D10
    log("K11_REBUILD_IDENTICAL search_sha=%s brute_sha=%s" %
        (SHA_BIN_SEARCH_K11_D10, SHA_BIN_AUDIT_K11_D10))

    bdir = os.path.join(WORK, "brute_k11")
    if os.path.isdir(bdir):
        shutil.rmtree(bdir)
    os.makedirs(bdir)
    with open(os.path.join(bdir, "brute.log"), "w") as flog:
        subprocess.run([bin_brute, "13", "25", "4", bdir], stdout=flog,
                       stderr=subprocess.DEVNULL, check=True)
    # deterministic expected inputs match D10's saved brute_k11 files
    for fn in ("brute_cases_none.txt", "brute_cases_tuple.txt",
               "brute_allowed_tuple.txt", "brute_expected_none.txt",
               "brute_expected_tuple.txt"):
        assert sha_file(os.path.join(bdir, fn)) == sha_file(
            os.path.join(D10, "work/brute_k11", fn)), ("brute file differs", fn)

    exp_none = {}
    for ln in open(os.path.join(bdir, "brute_expected_none.txt")):
        a, a3, a4, rho, p4, c = map(int, ln.split())
        exp_none[(a, a3, a4, rho, p4)] = c
    assert len(exp_none) == 6 and sum(exp_none.values()) == 92, (len(exp_none), sum(exp_none.values()))
    out_none = os.path.join(bdir, "out_none.txt")
    if os.path.exists(out_none):
        os.remove(out_none)
    subprocess.run([bin_search, "--batch", os.path.join(bdir, "brute_cases_none.txt"),
                    "NONE", out_none, "0", "1"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_none = parse_case11(out_none)
    assert len(got_none) == len(exp_none)
    bad = 0; tn = tf = 0
    for g in got_none:
        c = exp_none[g["key"]]
        assert g["dmax"] == 66, (g["key"], g["dmax"])
        if g["found"] != c:
            bad += 1
        tn += g["nodes"]; tf += g["found"]
    assert bad == 0 and tf == 92 and tn == 6299, (bad, tf, tn)
    log("K11_BRUTE_NONE groups=%d mismatches=%d found=%d nodes=%d" % (len(got_none), bad, tf, tn))

    exp_tuple = []
    for ln in open(os.path.join(bdir, "brute_expected_tuple.txt")):
        a, a3, a4, rho, p4, U, V, W, c = map(int, ln.split())
        exp_tuple.append((a, a3, a4, rho, p4, U, V, W, c))
    assert len(exp_tuple) == 6 and sum(e[8] for e in exp_tuple) == 92
    out_tuple = os.path.join(bdir, "out_tuple.txt")
    if os.path.exists(out_tuple):
        os.remove(out_tuple)
    subprocess.run([bin_search, "--batch", os.path.join(bdir, "brute_cases_tuple.txt"),
                    os.path.join(bdir, "brute_allowed_tuple.txt"), out_tuple, "0", "1"],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got_tuple = parse_case11(out_tuple)
    assert len(got_tuple) == len(exp_tuple)
    badt = 0; tt = tnn = 0
    for e, g in zip(exp_tuple, got_tuple):
        assert g["key"] == e[:5], (g["key"], e[:5])
        if g["found"] != e[8]:
            badt += 1
        tnn += g["nodes"]; tt += g["found"]
    assert badt == 0 and tt == 92 and tnn == 3793, (badt, tt, tnn)
    log("K11_BRUTE_TUPLE groups=%d mismatches=%d found=%d nodes=%d" % (len(got_tuple), badt, tt, tnn))

    # 2. D5 live sample control
    samp = os.path.join(D5, "cells/q5_L38/sample_q5_L38_50.txt")
    assert sha_file(samp) == "db501bfe43632cc098833366e28e1993e129d5a2db787f898995d054b1cebed4"
    env = dict(os.environ); env["OMP_NUM_THREADS"] = "1"
    p5 = subprocess.run([os.path.join(D5, "scripts/search_v7"), "5", samp],
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                        text=True, env=env, check=True).stdout
    open(os.path.join(WORK, "d5_sample.out"), "w").write(p5)
    m = re.search(r"^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=[0-9.]+s$",
                  p5, re.M)
    assert m, p5[-400:]
    vals5 = tuple(int(m.group(j)) for j in range(1, 6))
    assert vals5 == (50, 58871, 0, 0, 0), vals5
    assert len(re.findall(r"^ROW \d+ ", p5, re.M)) == 50
    log("D5_SAMPLE_V7 rows=%d nodes=%d leaves=%d valid=%d found=%d" % vals5)

    # 3. D9 live genuine 25-row control
    rows10 = os.path.join(D9, "work/positive_highq/rows_q10.txt")
    saved_mode1 = os.path.join(D9, "work/positive_highq/out_q10_mode1.txt")
    p9 = subprocess.run([os.path.join(D9, "bin/fast_search"), "10", rows10, "1"],
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                        text=True, env=env, check=True).stdout
    open(os.path.join(WORK, "d9_rows_q10.out"), "w").write(p9)
    r_live = [l for l in p9.splitlines() if l.startswith("ROW ")]
    r_saved = [l for l in open(saved_mode1).read().splitlines() if l.startswith("ROW ")]
    assert r_live == r_saved and len(r_live) == 25, (len(r_live), len(r_saved))
    m9 = re.search(r"^DONE q=10 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=[0-9.]+s$",
                   p9, re.M)
    assert m9, p9[-400:]
    vals9 = tuple(int(m9.group(j)) for j in range(1, 6))
    assert vals9 == (25, 8236, 140, 61, 0), vals9
    log("D9_GENUINE_Q10 rows=%d nodes=%d leaves=%d valid=%d found=%d row_lines_match_saved=1" % vals9)

    outjson = dict(k11_rebuild_sha=dict(search=SHA_BIN_SEARCH_K11_D10, brute=SHA_BIN_AUDIT_K11_D10),
                   k11_brute_none=dict(groups=len(got_none), found=tf, nodes=tn),
                   k11_brute_tuple=dict(groups=len(got_tuple), found=tt, nodes=tnn),
                   d5_sample=dict(rows=vals5[0], nodes=vals5[1], leaves=vals5[2],
                                  valid=vals5[3], found=vals5[4]),
                   d9_genuine_q10=dict(rows=vals9[0], nodes=vals9[1], leaves=vals9[2],
                                       valid=vals9[3], found=vals9[4]))
    with open(os.path.join(LOGDIR, "positive_controls.json"), "w") as f:
        json.dump(outjson, f, indent=2, sort_keys=True)
    log("D8_POSITIVE_CONTROLS_PASSED")
    with open(os.path.join(LOGDIR, "positive_controls.log"), "w") as f:
        f.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

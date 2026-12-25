#!/usr/bin/env python3
"""Positive controls for the K=12 nonforced exact search package.

A. K=11 regression control: our engine with ENGINE_K=11 reruns 5 fixed cases
   drawn from saved K11 nonforced shard outputs (allowed tuples filtered to the
   same keys from K11 canonical data); every output line must be byte-identical.
B. K=12 small brute control (independent C++ enumerator):
   tau=28, rho=1, all 12-subsets of [1,26] satisfying conductor condition
   tau-1 not in Delta u 2Delta u 3Delta (516 valid subsets, 9 signatures).
   Synthetic control cases for all 9 signatures + one zero-realization
   signature are run through the audited K=12 engine with allow=NONE and
   dmax=1000; found counts must equal the brute counts exactly (1,9,12,158,
   1,1,20,290,24), zero case found=0.
C. Deterministic sample rerun of completed canonical shard-0 lines:
   5 fixed rows (first 4 and last of shard 0) rerun from scratch with the full
   canonical allowed file; every CASE12 line must be byte-identical to saved.
"""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
import sys as _sys
_sys.path.insert(0, os.path.join(PKG, "scripts"))
from find_repo import find_repo as _find_repo
REPO = _find_repo(PKG)
K11 = os.path.join(REPO, "research", "topheavy-beyond-10", "K11")
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
BIN = os.path.join(PKG, "bin", "search_k12_gen")
BRUTE = os.path.join(PKG, "bin", "brute_k12_control")
WORK = os.path.join(PKG, "work", "controls")
LOGDIR = os.path.join(PKG, "logs")
LOGS = []

def log(s):
    print(s); LOGS.append(s)

def run(cmd, env=None, timeout=900):
    e = dict(os.environ)
    if env: e.update(env)
    return subprocess.run(cmd, env=e, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, timeout=timeout)

def main():
    os.makedirs(WORK, exist_ok=True); os.makedirs(LOGDIR, exist_ok=True)

    # ---- A: K=11 regression sample (5 saved lines from shards 0,5,17,31) ----
    saved_lines = []
    for si in [0, 5, 17, 31]:
        fn = os.path.join(K11, "outputs", "nonforced_shards", "shard_%02d_of_32.txt" % si)
        with open(fn) as f:
            for ln in f:
                if ln.strip():
                    saved_lines.append(ln.rstrip("\n")); break
    # add second line of shard 0
    with open(os.path.join(K11, "outputs", "nonforced_shards", "shard_00_of_32.txt")) as f:
        ls = [x.rstrip("\n") for x in f if x.strip()]
        saved_lines.append(ls[1])
    assert len(saved_lines) == 5
    k11_keys = []
    for ln in saved_lines:
        m = re.match(r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ", ln)
        assert m, ln
        k11_keys.append(tuple(map(int, m.groups())))
    want = set(k11_keys)
    # canonical K11 cases rows for these keys
    k11_rows = []
    with open(os.path.join(K11, "data", "k11_nonforced_cases.txt")) as f:
        for ln in f:
            p = ln.split()
            if not p: continue
            k = tuple(map(int, p[1:7]))
            if k in want:
                k11_rows.append((k, ln.rstrip("\n")))
    assert len(k11_rows) == 5
    k11_rows.sort(key=lambda t: t[0])
    # expected lines in canonical key order
    exp_sorted = sorted(saved_lines, key=lambda ln: tuple(map(int, re.match(r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ", ln).groups())))
    with open(os.path.join(WORK, "k11_cases.txt"), "w") as f:
        for _, ln in k11_rows: f.write(ln + "\n")
    kset = {(k[0], k[1], k[2], k[4], k[5]) for k in k11_keys}
    with open(os.path.join(K11, "data", "k11_nonforced_allowed.txt")) as fi, \
         open(os.path.join(WORK, "k11_allowed.txt"), "w") as fo:
        for ln in fi:
            p = ln.split()
            if not p: continue
            kk = (int(p[0]), int(p[1]), int(p[2]), int(p[3]), int(p[4]))
            if kk in kset: fo.write(ln)
    out = os.path.join(WORK, "k11_out.txt")
    if os.path.exists(out): os.remove(out)
    r = run([BIN, "--batch", os.path.join(WORK, "k11_cases.txt"),
             os.path.join(WORK, "k11_allowed.txt"), out, "0", "1"], env={"ENGINE_K": "11"})
    assert r.returncode == 0, r.stderr
    got = [ln.rstrip("\n") for ln in open(out) if ln.strip()]
    assert got == exp_sorted, ("K11 regression mismatch", got[:1], exp_sorted[:1])
    nodes11 = sum(int(re.search(r"nodes=(\d+)", ln).group(1)) for ln in got)
    log("K11_REGRESSION_OK cases=5 nodes=%d byte_identical=5" % nodes11)

    # ---- B: K=12 brute control tau=28 rho=1 ----
    rb = run([BRUTE, "28", "1"])
    assert rb.returncode == 0, rb.stderr
    sigs = []
    for ln in rb.stdout.splitlines():
        m = re.match(r"SIG (\d+) (\d+) (\d+) (\d+) count=(\d+)", ln)
        if m:
            a2, a3, a4, p4, c = map(int, m.groups())
            sigs.append((a2, a3, a4, p4, c))
    assert len(sigs) == 9 and sum(c for *_, c in sigs) == 516, sigs
    R = 754
    bcf = os.path.join(WORK, "k12_brute_cases.txt")
    with open(bcf, "w") as f:
        for a2, a3, a4, p4, c in sigs:
            de = R + 22 * a2 + 9 * a3 - 4 * a4
            f.write("ctrl %d %d %d %d 1 %d 1000 0\n" % (a2, a3, a4, de, p4))
        # zero-realization signature: (2,0,0), p4=0, rho=1, m=15, tau=14
        f.write("ctrl 2 0 0 %d 1 0 1000 0\n" % (R + 22 * 2))
    bout = os.path.join(WORK, "k12_brute_out.txt")
    if os.path.exists(bout): os.remove(bout)
    r = run([BIN, "--batch", bcf, "NONE", bout, "0", "1"])
    assert r.returncode == 0, r.stderr
    got = {}
    nodes = 0
    for ln in open(bout):
        if not ln.strip(): continue
        m = re.match(r"^CASE12 (\d+) (\d+) (\d+) \d+ (\d+) (\d+) dmax=\d+ nodes=(\d+) leaves=(\d+) found=(\d+) ", ln)
        assert m, ln
        a2, a3, a4, rho, p4, nd, lv, fd = map(int, m.groups())
        assert rho == 1
        got[(a2, a3, a4, p4)] = (nd, lv, fd); nodes += nd
    for a2, a3, a4, p4, c in sigs:
        assert got[(a2, a3, a4, p4)][2] == c, ((a2, a3, a4, p4), got[(a2, a3, a4, p4)], c)
    assert got[(2, 0, 0, 0)][2] == 0
    log("K12_BRUTE_OK tau=28 rho=1 valid=516 nsigs=9 found_counts_match zero_case_found=0 nodes=%d" % nodes)

    # ---- C: deterministic rerun of 5 completed shard-0 lines ----
    cf = os.path.join(PKG, "data", "k12_nonforced_cases.txt")
    rows = [ln.rstrip("\n") for ln in open(cf) if ln.strip()]
    sh0 = [ln.rstrip("\n") for ln in open(os.path.join(PKG, "work", "shards", "cases_00_of_32.txt")) if ln.strip()]
    sample_lines = [sh0[0], sh0[1], sh0[2], sh0[3], sh0[-1]]
    saved = {}
    outp = os.path.join(PKG, "outputs", "nonforced_shards", "shard_00_of_32.txt")
    if os.path.exists(outp):
        for ln in open(outp):
            s = ln.rstrip("\n"); m = re.match(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ", s)
            if m: saved[tuple(map(int, m.groups()))] = s
    ctrl_lines = []
    for ln in sample_lines:
        p = ln.split(); a2, a3, a4, de, rho, p4 = map(int, p[1:7])
        key = (a2, a3, a4, de, rho, p4)
        if key in saved: ctrl_lines.append((ln, saved[key]))
    assert len(ctrl_lines) == 5, len(ctrl_lines)
    scf = os.path.join(WORK, "k12_sample_cases.txt")
    with open(scf, "w") as f:
        for ln, _ in ctrl_lines: f.write(ln + "\n")
    sout = os.path.join(WORK, "k12_sample_out.txt")
    if os.path.exists(sout): os.remove(sout)
    r = run([BIN, "--batch", scf, os.path.join(PKG, "data", "k12_nonforced_allowed.txt"), sout, "0", "1"])
    assert r.returncode == 0, r.stderr
    got = [ln.rstrip("\n") for ln in open(sout) if ln.strip()]
    exp = [ln for _, ln in ctrl_lines]
    assert got == exp, "sample byte mismatch"
    nodes = sum(int(re.search(r"nodes=(\d+)", ln).group(1)) for ln in got)
    log("K12_SAMPLE_RERUN_OK cases=5 byte_identical=5 nodes=%d" % nodes)
    log("K12_NONFORCED_CONTROLS_PASSED")
    with open(os.path.join(LOGDIR, "controls.log"), "w") as f:
        f.write("\n".join(LOGS) + "\n")
    return 0

if __name__ == "__main__":
    sys.exit(main())

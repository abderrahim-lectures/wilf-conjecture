#!/usr/bin/env python3
"""Positive controls for the K=11 nonforced exact search.

1. Re-validate the saved D10 101-case nonforced wall sample:
   work/k11_sample_out.txt (101 cases, one per 1290th case index) against the
   canonical reduced case/allowed data: key coverage, def/rho/p4/dmax
   consistency, D arrays, leaves=found=0, total nodes 280,655.
2. Deterministic sample rerun: fixed canonical case line indices spread over
   all 129,065 rows including the heaviest known sample cases; each key is
   rerun from scratch with the audited binary and the full CASE11 line must be
   byte-identical to the saved shard line (exact determinism control).
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
BIN = os.path.join(PKG, "bin", "search_k11_gen")
WORK = os.path.join(PKG, "work")
LOGDIR = os.path.join(PKG, "logs")

SAMPLE_IDX = [0, 12, 100, 1290, 12900, 25800, 33540, 38700, 51600,
              64500, 77400, 90300, 103200, 116100, 127710, 129064]

PAT = re.compile(
    r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def parse_line(s, where=""):
    m = PAT.match(s)
    assert m, (where, s[:140])
    a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
    D = list(map(int, m.group(11).split(",")))
    rest = m.group(12)
    assert rest in ("", " CAPPED"), (where, rest)
    assert len(D) == 12 and D[0] == 1 and sum(D) == nd, (where, s[:140])
    return dict(key=(a2, a3, a4, de, rho, p4), dmax=dmax, nodes=nd,
                leaves=lv, found=fd, D=D, capped="CAPPED" in rest, line=s)


def main():
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(LOGDIR, exist_ok=True)
    logs = []

    def log(s):
        print(s)
        logs.append(s)

    cf = os.path.join(PKG, "data", "k11_nonforced_cases.txt")
    all_lines = [ln.rstrip("\n") for ln in open(cf) if ln.strip()]
    assert len(all_lines) == 129065
    cases = {}
    for i, ln in enumerate(all_lines):
        p = ln.split()
        assert len(p) == 9 and p[0] == "nonforced"
        a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
        cases[(a2, a3, a4, de, rho, p4)] = (i, dmax, nallow, ln)

    log("== K11 nonforced controls 1: revalidate D10 101-case wall sample ==")
    sfile = os.path.join(D10, "work", "k11_sample_out.txt")
    seen = set()
    total = 0
    n = 0
    for ln in open(sfile):
        if not ln.strip():
            continue
        v = parse_line(ln.strip(), sfile)
        assert v["key"] in cases, v["key"]
        assert v["key"] not in seen
        seen.add(v["key"])
        i, dmax, nallow, _ = cases[v["key"]]
        assert v["dmax"] == dmax, (v["key"], v["dmax"], dmax)
        assert v["leaves"] == 0 and v["found"] == 0 and not v["capped"]
        total += v["nodes"]
        n += 1
    assert n == 101 and total == 280655, (n, total)
    log("sample101: cases=%d unique_keys=%d nodes=%d leaves=0 found=0 capped=0" % (n, len(seen), total))

    log("== K11 nonforced controls 2: deterministic sample rerun ==")
    # load saved shard outputs
    saved = {}
    want = {tuple(map(int, all_lines[i].split()[1:7])): i for i in SAMPLE_IDX}
    for si in range(32):
        fn = os.path.join(PKG, "outputs", "nonforced_shards", "shard_%02d_of_32.txt" % si)
        if not os.path.exists(fn):
            continue
        for ln in open(fn):
            if not ln.strip():
                continue
            s = ln.rstrip("\n")
            m = PAT.match(s)
            assert m
            key = tuple(map(int, m.groups()[:6]))
            if key in want:
                saved[key] = s
    assert len(saved) == len(SAMPLE_IDX), (len(saved), len(SAMPLE_IDX))
    scases = os.path.join(WORK, "nonforced_control_sample_cases.txt")
    with open(scases, "w") as f:
        for i in SAMPLE_IDX:
            f.write(all_lines[i] + "\n")
    sout = os.path.join(WORK, "nonforced_control_sample_out.txt")
    if os.path.exists(sout):
        os.remove(sout)
    subprocess.run([BIN, "--batch", scases, os.path.join(PKG, "data", "k11_nonforced_allowed.txt"),
                    sout, "0", "1"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got = {}
    for ln in open(sout):
        if not ln.strip():
            continue
        v = parse_line(ln.strip(), sout)
        got[v["key"]] = v
    assert len(got) == len(SAMPLE_IDX)
    tot = 0
    for i in SAMPLE_IDX:
        key = tuple(map(int, all_lines[i].split()[1:7]))
        assert key in got
        assert got[key]["line"] == saved[key], (key, "sample rerun differs from saved shard line")
        tot += got[key]["nodes"]
    log("sample_rerun: %d/%d cases byte-identical, nodes=%d" % (len(SAMPLE_IDX), len(SAMPLE_IDX), tot))
    log("K11_NONFORCED_CONTROLS_PASSED")
    with open(os.path.join(LOGDIR, "nonforced_controls.log"), "w") as f:
        f.write("\n".join(logs) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

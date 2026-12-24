#!/usr/bin/env python3
"""Exact positive controls for the K=6 general-K engine search_k6_gen.

1. Brute-force enumerate all concentrated depth-4 K=6 semigroups with
   m in [8,16], rho in [0,min(4,m-8)] from the definition (brute_k6.py).
2. Run bin/search_k6_gen on every brute group in two modes:
   - allowed=NONE, dmax=21 (no loss restriction): found count must equal the
     exact brute group size;
   - allowed=exact (U,V,W) tuples of the brute realizations, dmax=21-min g:
     found count must equal the exact brute group size;
   every printed FOUND Delta must be one of the brute Deltas of that group.
3. Run bin/search_k6_gen with allowed=NONE on the 272 canonical reduced
   search cases (dmax unchanged): must give the same 272 keys, leaves=0,
   found=0 as the shard runs.
4. Check Lemmas 1-3 (as inequalities) on every brute realization and on all
   34 near-miss witnesses (via k6_eval from definitions).

All arithmetic is exact Python integer arithmetic.  Writes outputs/controls/*
and logs/controls.log; exits non-zero on any failure.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(PKG, "data", "inherited"))
from k6_eval import evaluate_concentrated_depth4
from witnesses_k6 import WITNESSES
from brute_k6 import brute
from math import comb

K = 6
MAXA = 21
R = 161
C3TOT = 56
DMAX = 34
BIN = os.path.join(PKG, "bin", "search_k6_gen")
OUT = os.path.join(PKG, "outputs", "controls")
LOG = []
CASE_RE = re.compile(
    r"^CASE6 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")
FOUND_RE = re.compile(
    r"^FOUND K=6 sig=\((\d+),(\d+),(\d+)\) p4=(\d+) m=(\d+) rho=(\d+) "
    r"D=\(([0-9,]+)\)$")


def log(s):
    print(s)
    LOG.append(s)


def load_d3():
    D = {}
    d3dir = os.path.join(PKG, "data", "d3")
    for m in range(1, 7):
        fn = os.path.join(d3dir, "d3_m%d_60.txt" % m if m <= 5 else "d3_m6.txt")
        for line in open(fn):
            mm, L, v = map(int, line.split())
            D[(m, L)] = v
    fn = os.path.join(d3dir, "d3_m6_27_60.txt")
    for line in open(fn):
        s = line.strip()
        if s and s[0] == "L":
            parts = s.split()
            L = int(parts[0].split("=")[1])
            v = int(parts[1].split("=")[1])
            D[(6, L)] = v
    return D


D3 = load_d3()


def d3ub(m, L):
    if L <= 0 or m <= 0:
        return 0
    if m > L:
        m = L
    if (m, L) in D3:
        return D3[(m, L)]
    if m <= 4:
        return [0, 1, 4, 10, 20][m]
    return min(comb(m + 2, 3), L)


def check_lemmas(m, rho, Delta, r):
    """Verify Lemmas 1-3 inequalities and the defect identity on a realization."""
    tau = r["tau"]
    T = r["T"]
    a = r["alpha2"]
    g = r["g"]
    lam = MAXA - g
    assert lam >= 0
    A = a + lam
    LP = sum(1 for i in range(K) for j in range(i, K) if Delta[i] + Delta[j] < tau)
    assert a <= LP <= A, ("L1", m, rho, Delta, LP, A)
    if r["V"] >= 1:
        mup = max(0, K - a - lam)
        b0 = (2 * tau) // 3 + 1
        L = T - 3 * b0
        dd = d3ub(mup, max(0, L))
        assert r["Waux"] <= C3TOT - comb(mup + 2, 3) - r["V"] + dd, ("L2", m, rho, Delta)
    e1min = (tau + 1) // 2 if A == 0 else max(1, K + 1 - A)
    Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
    if Rb < 0:
        Rb = 0
    assert r["Waux"] <= Rb, ("L3", m, rho, Delta, r["Waux"], Rb)
    # auxiliary identities
    assert r["g"] == a + r["U"]
    assert r["alpha3"] == r["U"] + r["r"]
    assert r["alpha4"] == r["Waux"] + r["q0"]
    assert r["defect"] <= DMAX or r["W0"] >= 0
    return True


def run_engine(cases, allow, out, label):
    cmd = [BIN, "--batch", cases, allow, out, "0", "1"]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    assert p.returncode == 0, (label, p.stderr)
    open(os.path.join(OUT, label + ".stdout"), "w").write(p.stdout)
    open(os.path.join(OUT, label + ".stderr"), "w").write(p.stderr)
    return p.stdout


def parse_out(fn):
    d = {}
    for ln in open(fn):
        m = CASE_RE.match(ln.rstrip("\n"))
        assert m, (fn, ln)
        a2, a3, a4, de, rho, p4 = map(int, m.groups()[:6])
        key = (a2, a3, a4, rho, p4)
        assert key not in d, (fn, key)
        D = list(map(int, m.group(11).split(",")))
        nd = int(m.group(8))
        assert len(D) == 7 and D[0] == 1 and sum(D) == nd
        d[key] = (int(m.group(7)), nd, int(m.group(9)), int(m.group(10)))
    return d


def main():
    os.makedirs(OUT, exist_ok=True)
    # ---- 1. brute enumeration ----
    reals = brute()
    groups = {}
    for rec in reals:
        key = tuple(rec[:5])
        groups.setdefault(key, []).append(rec)
    brute_txt = []
    for key in sorted(groups):
        brute_txt.append("GRP %d %d %d %d %d %d" % (key + (len(groups[key]),)))
        for rec in sorted(groups[key]):
            a2, a3, a4, rho, p4, m, U, V, Waux, Delta, W0, Wwilf, g = rec
            brute_txt.append("REAL %d %d %d %d %d %d %d %d %d %s" %
                             (a2, a3, a4, rho, p4, m, U, V, Waux,
                              ",".join(map(str, Delta))))
    open(os.path.join(OUT, "brute_k6.txt"), "w").write("\n".join(brute_txt) + "\n")
    log("brute realizations=%d groups=%d" % (len(reals), len(groups)))
    assert len(reals) == 82 and len(groups) == 20

    # check Lemmas 1-3 on all brute realizations
    for rec in reals:
        a2, a3, a4, rho, p4, m, U, V, Waux, Delta, W0, Wwilf, g = rec
        r = evaluate_concentrated_depth4(m, rho, Delta)
        assert (r["alpha2"], r["alpha3"], r["alpha4"], r["p4"]) == (a2, a3, a4, p4)
        assert (r["U"], r["V"], r["Waux"], r["g"]) == (U, V, Waux, g)
        check_lemmas(m, rho, Delta, r)
        # small realizations all satisfy W0 >= 0? record if any W0<0
    log("Lemmas 1-3 inequalities verified on all %d brute realizations" % len(reals))

    # ---- 2. engine controls on brute groups ----
    cases_none = []
    cases_tuple = []
    allow_tuple = []
    brute_by_group = {}
    for key in sorted(groups):
        a2, a3, a4, rho, p4 = key
        de = R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4
        tl = sorted(set((rec[6], rec[7], rec[8]) for rec in groups[key]))
        brute_by_group[key] = set(rec[9] for rec in groups[key])
        cases_none.append("brute %d %d %d %d %d %d 21 %d" %
                          (a2, a3, a4, de, rho, p4, len(groups[key])))
        cases_tuple.append("brute %d %d %d %d %d %d %d %d" %
                           (a2, a3, a4, de, rho, p4,
                            21 - min(u + a2 for u, v, w in tl), len(tl)))
        for U, V, W in tl:
            allow_tuple.append("%d %d %d %d %d brute %d %d %d" %
                               (a2, a3, a4, rho, p4, U, V, W))
    cn = os.path.join(OUT, "brute_cases_none.txt")
    ct = os.path.join(OUT, "brute_cases_tuple.txt")
    at = os.path.join(OUT, "brute_allowed_tuple.txt")
    open(cn, "w").write("\n".join(cases_none) + "\n")
    open(ct, "w").write("\n".join(cases_tuple) + "\n")
    open(at, "w").write("\n".join(allow_tuple) + "\n")

    for label, cf, af in [("brute_none", cn, "NONE"), ("brute_tuple", ct, at)]:
        of = os.path.join(OUT, label + "_out.txt")
        if os.path.exists(of):
            os.remove(of)
        stdout = run_engine(cf, af, of, label)
        got = parse_out(of)
        assert set(got) == set(groups), (label, len(got), len(groups))
        for key in groups:
            assert got[key][3] == len(groups[key]), (label, key, got[key][3], len(groups[key]))
        flines = [l for l in stdout.splitlines() if l.startswith("FOUND")]
        for l in flines:
            mm = FOUND_RE.match(l)
            assert mm, (label, l)
            a2, a3, a4, p4, m, rho = map(int, mm.groups()[:6])
            D = tuple(map(int, mm.group(7).split(",")))
            assert (a2, a3, a4, rho, p4) in groups, (label, l)
            assert D in brute_by_group[(a2, a3, a4, rho, p4)], (label, l)
        tot_nodes = sum(v[1] for v in got.values())
        tot_leaves = sum(v[2] for v in got.values())
        tot_found = sum(v[3] for v in got.values())
        log("%s: cases=%d nodes=%d leaves=%d found=%d printed_FOUND=%d all_exact" %
            (label, len(got), tot_nodes, tot_leaves, tot_found, len(flines)))
        assert tot_found == 82

    # ---- 3. NONE control on the 272 canonical reduced cases ----
    cf = os.path.join(PKG, "data", "k6_nonforced_cases.txt")
    of = os.path.join(OUT, "reduced_none_out.txt")
    if os.path.exists(of):
        os.remove(of)
    run_engine(cf, "NONE", of, "reduced_none")
    got = parse_out(of)
    exp_keys = set()
    for ln in open(cf):
        p = ln.split()
        a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
        exp_keys.add((a2, a3, a4, rho, p4))
    assert set(got) == exp_keys and len(got) == 272
    assert all(v[2] == 0 and v[3] == 0 for v in got.values())
    tot_nodes = sum(v[1] for v in got.values())
    log("reduced_none: cases=%d nodes=%d leaves=0 found=0 exact_key_coverage" %
        (len(got), tot_nodes))
    assert tot_nodes == 9120

    # ---- 4. Lemmas 1-3 on all 34 witnesses ----
    for sig in sorted(WITNESSES):
        m, rho, Delta = WITNESSES[sig]
        r = evaluate_concentrated_depth4(m, rho, Delta)
        assert (r["alpha2"], r["alpha3"], r["alpha4"]) == sig
        check_lemmas(m, rho, Delta, r)
    log("Lemmas 1-3 inequalities verified on all 34 witnesses")
    log("K6_GENERAL_CONTROLS_PASSED")
    open(os.path.join(PKG, "logs", "controls.log"), "w").write("\n".join(LOG) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

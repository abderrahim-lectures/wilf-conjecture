#!/usr/bin/env python3
"""Positive controls for the K=8 search engine and pruning.

A. Reproduce an 11-case deterministic sample (every 60th) of the accepted m5
   648-case canonical certificate byte-exactly on nodes/leaves/found using
   our freshly compiled binary from the byte-identical search_k.cpp source.
B. Brute-force pruning/completeness cross-check for K=3,4 over all realized
   depth-4 p4=0 signatures in small (m,rho) boxes, using exact allowed tuples
   from brute enumeration and dmax=C(K+1,2)-alpha2-min(U).
C. Direct K=8 brute-force cross-check on small tau boxes: enumerate all
   K=8 Delta subsets of [1,tau), evaluate exact level definition, and compare
   search_k found counts (including p4>=1 cases) against brute counts.
Exact Python integers only; no floats in any assertion (subprocess timing
strings are ignored).
"""
import os, sys, re, subprocess, itertools
from collections import defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
INP = os.path.join(PKG, "data", "inputs")
WORK = os.path.join(PKG, "work")
BIN = os.path.join(PKG, "build", "search_k_o3")
os.makedirs(WORK, exist_ok=True)

CWR = {}
def cwr_idx(K, t):
    key = (K, t)
    if key not in CWR:
        CWR[key] = list(itertools.combinations_with_replacement(range(K), t))
    return CWR[key]

def lev_eval(m, rho, Delta):
    K = len(Delta)
    lev = [99] * m; lev[rho % m] = 0
    for t in range(1, 5):
        for idxs in cwr_idx(K, t):
            s = sum(Delta[i] for i in idxs)
            j = t + (s + rho) // m
            if j <= 4:
                idx = (s + rho) % m
                if j < lev[idx]: lev[idx] = j
    cond = lev[m - 1] > 3
    a2 = sum(1 for x in lev if x == 2)
    a3 = sum(1 for x in lev if x == 3)
    a4 = sum(1 for x in lev if x == 4)
    p4 = sum(1 for x in lev if x > 4)
    return cond, a2, a3, a4, p4

def sets_eval(m, rho, Delta):
    K = len(Delta); tau = m - rho; T = 2 * m - rho
    D = [set() for _ in range(5)]; D[0] = {0}; D[1] = set(Delta)
    for t in range(2, 5):
        D[t] = set(sum(Delta[i] for i in idx) for idx in cwr_idx(K, t))
    D2, D3, D4 = D[2], D[3], D[4]; Dset = D[1]
    Dlow2 = {s for s in D2 if s < tau}
    a2 = len({s for s in D2 if s < tau and s not in Dset})
    badU = {m + t for t in ({0} | Dset | Dlow2)}
    Uvals = {s for s in D2 if tau <= s < T and s not in badU}
    Vraw = {s for s in D3 if 0 < s < tau and s not in Dset and s not in Dlow2}
    o = sum(1 for s in Vraw if (m + s) in D2)
    a3 = len(Uvals) + len(Vraw) - o
    low3 = {s for s in D3 if 0 < s < tau}
    Q4 = {s for s in D4 if 0 < s < tau and s not in Dset and s not in Dlow2
          and s not in low3 and (m + s) not in D2}
    badW = {m + t for t in ({0} | Dset | Dlow2 | low3)}
    Wvals = {s for s in D3 if tau <= s < T and s not in D2 and s not in badW}
    q = sum(1 for s in Q4 if (m + s) in Wvals)
    a4 = len(Wvals) + len(Q4) - q
    return a2, a3, a4, len(Uvals), len(Vraw), len(Wvals)

def run_bin(K, a2, a3, a4, de, rho, p4, dmax, allowed, tag):
    af = os.path.join(WORK, "ctrl_allow.txt")
    with open(af, "w") as f:
        for U, V, W in allowed:
            f.write("%d %d %d %d %d ctrl %d %d %d\n" % (a2, a3, a4, rho, dmax, U, V, W))
    cmd = [BIN, str(K), str(a2), str(a3), str(a4), str(de), str(rho), str(rho),
           str(p4), "0", str(dmax), "-1", af]
    r = subprocess.run(cmd, capture_output=True, text=True)
    assert r.returncode == 0, (tag, cmd, r.stdout, r.stderr)
    tl = [l for l in r.stdout.splitlines() if l.startswith("TOTAL ")]
    assert len(tl) == 1, (tag, r.stdout[:300])
    mt = re.match(r"^TOTAL K=(\d+) sig=\((\d+),(\d+),(\d+)\) def=(-?\d+) p4=(\d+) forced=0 cases=1 nodes=(\d+) leaves=(\d+) found=(\d+) time=([0-9.]+)$", tl[0])
    assert mt, tl[0]
    vals = list(map(int, mt.groups()[:9]))
    assert vals[0] == K and vals[1:4] == [a2, a3, a4] and vals[5] == p4
    return vals[6], vals[7], vals[8]  # nodes, leaves, found


BIN8 = os.path.join(PKG, "build", "search_k8_gen")

def run_engine8(a2, a3, a4, de, rho, p4, dmax, allowed, tag):
    cf = os.path.join(WORK, "ctrl8_case.txt")
    af = os.path.join(WORK, "ctrl8_allow.txt")
    of = os.path.join(WORK, "ctrl8_out.txt")
    if os.path.exists(of): os.remove(of)
    with open(cf, "w") as f:
        f.write("%s %d %d %d %d %d %d %d %d\n" % (tag, a2, a3, a4, de, rho, p4, dmax, len(allowed)))
    with open(af, "w") as f:
        for U, V, W in allowed:
            f.write("%d %d %d %d %d %s %d %d %d\n" % (a2, a3, a4, rho, p4, tag, U, V, W))
    r = subprocess.run([BIN8, "--batch", cf, af, of, "0", "1"], capture_output=True, text=True)
    assert r.returncode == 0, (tag, r.stdout, r.stderr)
    lines = [l for l in open(of) if l.strip()]
    assert len(lines) == 1, lines
    m = re.match(r"^CASE8 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$", lines[0].strip())
    assert m, lines[0]
    vals = list(map(int, m.groups()[:10]))
    D = list(map(int, m.group(11).split(",")))
    assert vals[:6] == [a2, a3, a4, de, rho, p4] and len(D) == 9 and D[0] == 1 and sum(D) == vals[7]
    assert "CAPPED" not in m.group(12)
    return vals[7], vals[8], vals[9]

def control_A():
    cases = {}
    for ln in open(os.path.join(INP, "cases_k8.txt")):
        p = ln.split(); cases[(p[0], int(p[1]), int(p[2]), int(p[3]), int(p[5]))] = (int(p[4]), int(p[6]))
    saved = {}
    for ln in open(os.path.join(INP, "k8_open_canonical.txt")):
        p = ln.split(); cat = p[0]; a, a3, a4, rho = map(int, p[1:5])
        d = dict(tok.split("=") for tok in p[5:])
        saved[(cat, a, a3, a4, rho)] = (int(d["nodes"]), int(d["leaves"]), int(d["found"]))
    keys = sorted(saved)
    sample = [keys[i] for i in range(0, len(keys), 60)]
    tot = 0
    for key in sample:
        cat, a, a3, a4, rho = key
        de, dmax = cases[key]
        forced = 1 if cat == "forced" else 0
        cmd = [BIN, "8", str(a), str(a3), str(a4), str(de), str(rho), str(rho), "0",
               str(forced), str(dmax), "-1", os.path.join(INP, "allowed_k8.txt")]
        r = subprocess.run(cmd, capture_output=True, text=True)
        assert r.returncode == 0, (key, r.stdout, r.stderr)
        tl = [l for l in r.stdout.splitlines() if l.startswith("TOTAL ")]
        mt = re.match(r"^TOTAL K=8 sig=\((\d+),(\d+),(\d+)\) def=(\d+) p4=0 forced=(\d+) cases=1 nodes=(\d+) leaves=(\d+) found=(\d+) time=([0-9.]+)$", tl[0])
        assert mt, tl[0]
        a2b, a3b, a4b, deb, forcedb, nodes, leaves, found = map(int, mt.groups()[:8])
        assert (a2b, a3b, a4b, deb, forcedb) == (a, a3, a4, de, forced)
        exp = saved[key]
        assert (nodes, leaves, found) == exp, ("A mismatch", key, (nodes, leaves, found), exp)
        tot += nodes
    print("[A] reproduced %d/11 m5 648-case sample cases exactly (nodes=%d, leaves=found=0)" % (len(sample), tot))
    return len(sample), tot

def control_B():
    ncase = 0; ngen = 0
    for K in [3, 4]:
        MAXA = comb(K + 1, 2)
        for m in range(K + 2, 13 if K == 4 else 15):
            for rho in range(0, min(m - 2, 6)):
                tau = m - rho
                if tau - 1 < K: continue
                if comb(tau - 1, K) > 1200: continue
                out = defaultdict(list)
                for Delta in itertools.combinations(range(1, tau), K):
                    cond, a2, a3, a4, p4 = lev_eval(m, rho, list(Delta))
                    if not cond or p4 != 0: continue
                    sa2, sa3, sa4, U, V, W = sets_eval(m, rho, list(Delta))
                    assert (a2, a3, a4) == (sa2, sa3, sa4)
                    out[(a2, a3, a4)].append((U, V, W))
                for sig, items in out.items():
                    allowed = sorted(set(items))
                    dmax = MAXA - sig[0] - min(U for (U, V, W) in allowed)
                    nodes, leaves, found = run_bin(K, sig[0], sig[1], sig[2], 0, rho, 0, dmax, allowed, "B")
                    assert found == len(items) and leaves >= found, ("B mismatch", K, m, rho, sig, leaves, found, len(items))
                    ncase += 1
    print("[B] K=3,4 brute pruning cross-check passed: %d signature cases matched brute found counts" % ncase)
    return ncase

def control_C():
    pairs = [(18, 0), (19, 1), (20, 2), (18, 2), (19, 0)]
    ncase = 0; nsets = 0
    for m, rho in pairs:
        tau = m - rho
        assert tau - 1 >= 8
        out = defaultdict(list)
        for Delta in itertools.combinations(range(1, tau), 8):
            cond, a2, a3, a4, p4 = lev_eval(m, rho, list(Delta))
            nsets += 1
            if not cond: continue
            assert m == 9 + a2 + a3 + a4 + p4, (m, rho, Delta, a2, a3, a4, p4)
            sa2, sa3, sa4, U, V, W = sets_eval(m, rho, list(Delta))
            assert (a2, a3, a4) == (sa2, sa3, sa4)
            out[(a2, a3, a4, p4)].append((U, V, W))
        for (a2, a3, a4, p4), items in out.items():
            allowed = sorted(set(items))
            dmax = 36 - a2 - min(U for (U, V, W) in allowed)
            nodes, leaves, found = run_bin(8, a2, a3, a4, 0, rho, p4, dmax, allowed, "C")
            assert found == len(items) and leaves >= found, ("C mismatch", m, rho, (a2, a3, a4, p4), leaves, found, len(items))
            n2, l2, f2 = run_engine8(a2, a3, a4, 0, rho, p4, dmax, allowed, "C")
            assert f2 == len(items) and l2 >= f2, ("C8 mismatch", m, rho, (a2, a3, a4, p4), l2, f2, len(items))
            print("  C group m=%d rho=%d sig=(%d,%d,%d) p4=%d brute=%d old_found=%d new_found=%d old_nodes=%d new_nodes=%d" % (m, rho, a2, a3, a4, p4, len(items), found, f2, nodes, n2))
            ncase += 1
    print("[C] K=8 direct brute cross-check passed: %d Delta sets, %d (sig,p4) cases matched brute found counts" % (nsets, ncase))
    return ncase, nsets


def control_D():
    # Reproduce all 648 accepted m5 open cases (converted to D10 batch format
    # with p4=0) on the new K=8 engine; expect found=0 leaves=0 no CAPPED.
    P = PKG
    cs = []; al = []
    for ln in open(os.path.join(P, "data", "inputs", "cases_k8.txt")):
        p = ln.split(); cat = p[0]
        a, a3, a4, de, rho, dmax, na = map(int, p[1:8])
        cs.append("%s %d %d %d %d %d 0 %d %d\n" % (cat, a, a3, a4, de, rho, dmax, na))
    for ln in open(os.path.join(P, "data", "inputs", "allowed_k8.txt")):
        p = ln.split(); a, a3, a4, rho, dmax = map(int, p[:5]); cat = p[5]
        U, V, W = map(int, p[6:9])
        al.append("%d %d %d %d 0 %s %d %d %d\n" % (a, a3, a4, rho, cat, U, V, W))
    assert len(cs) == 648 and len(al) == 1538
    cf = os.path.join(WORK, "m5_648_cases.txt2")
    af = os.path.join(WORK, "m5_648_allowed.txt2")
    of = os.path.join(WORK, "m5_648_out.txt2")
    open(cf, "w").writelines(cs); open(af, "w").writelines(al)
    if os.path.exists(of): os.remove(of)
    r = subprocess.run([BIN8, "--batch", cf, af, of, "0", "1"], capture_output=True, text=True)
    assert r.returncode == 0, (r.stdout, r.stderr)
    pat = re.compile(r"^CASE8 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
    got = {}; nodes = 0
    for ln in open(of):
        m = pat.match(ln.strip()); assert m, ln
        a, a3, a4, de, rho, p4, dmax, n, l, f = map(int, m.groups()[:10])
        D = list(map(int, m.group(11).split(",")))
        assert len(D) == 9 and D[0] == 1 and sum(D) == n and l == 0 and f == 0
        assert "CAPPED" not in m.group(12)
        got[(a, a3, a4, rho, p4)] = n; nodes += n
    m5keys = set()
    for ln in open(os.path.join(P, "data", "inputs", "k8_open_canonical.txt")):
        p = ln.split(); m5keys.add((int(p[1]), int(p[2]), int(p[3]), int(p[4])))
    assert set((k[0], k[1], k[2], k[3]) for k in got) == m5keys
    print("[D] all 648 accepted m5 cases reproduced by search_k8_gen: found=0 leaves=0 no CAPPED, nodes=%d" % nodes)
    return len(got), nodes

def control_E():
    # Positive dmax=0 realizations constructed and checked from exact definitions,
    # then searched by search_k8_gen; engine must report found>0.
    hits = [([2, 20, 21, 36, 46, 50, 53, 58], 19, 23, 30, 39, 4, 13, 18, 37),
            ([2, 20, 21, 35, 47, 51, 58, 64], 20, 21, 32, 39, 3, 15, 18, 37)]
    tot_found = 0; tot_nodes = 0
    for i, (Delta, rho, a2, a3, a4, p4, U, V, Wv) in enumerate(hits):
        # exact definitions: conductor, signature, tuple, dmax=0 (a2+U=36)
        tau = max(Delta) + 1
        # find tau such that conductor condition holds and m=tau+rho matches identity
        found_spec = None
        for tau_try in range(max(Delta) + 2, max(Delta) + 40):
            m = tau_try + rho
            cond, la2, la3, la4, lp4 = lev_eval(m, rho, Delta)
            if not cond: continue
            sa2, sa3, sa4, lU, lV, lW = sets_eval(m, rho, Delta)
            assert (la2, la3, la4) == (sa2, sa3, sa4)
            if (sa2, sa3, sa4) == (a2, a3, a4) and lp4 == p4 and (lU, lV, lW) == (U, V, Wv) and m == 9 + a2 + a3 + a4 + p4:
                found_spec = (m, tau_try); break
        assert found_spec is not None, ("E spec not found from definitions", i)
        m, tau_try = found_spec
        assert a2 + U == 36
        nodes, leaves, found = run_engine8(a2, a3, a4, 0, rho, p4, 0, [(U, V, Wv)], "d0")
        assert found > 0 and leaves >= found, ("E engine failed to find constructed dmax=0 realization", i)
        print("[E] dmax=0 positive realization %d: m=%d rho=%d sig=(%d,%d,%d) p4=%d tuple=(%d,%d,%d) engine found=%d nodes=%d"
              % (i, m, rho, a2, a3, a4, p4, U, V, Wv, found, nodes))
        tot_found += found; tot_nodes += nodes
    print("[E] dmax=0 positive controls passed: total_found=%d total_nodes=%d" % (tot_found, tot_nodes))
    return len(hits), tot_nodes

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "ABCDE"
    if "A" in which: control_A()
    if "B" in which: control_B()
    if "C" in which: control_C()
    if "D" in which: control_D()
    if "E" in which: control_E()
    print("ALL CONTROLS PASSED")

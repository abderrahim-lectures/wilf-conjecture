#!/usr/bin/env python3
"""Exact independent verifier for research/topheavy-beyond-11/K8_189.

Checks (exact Python integers / SHA-256 only; no floating point in any
assertion):
  1. Pinned SHA-256 of all inputs, inherited sources, D3 tables, derived
     sources, data files and saved outputs.
  2. Full audit of all 505,407 K=8 auxiliary solutions (exact identities),
     191 forced-both / 224 nonforced / 189 = 224 - 35 target signatures.
  3. Independent re-derivation of the D10-format data files and of the
     Lemmas 1-3 reduction (raw -> D3gen -> range) from raw sols_k8.txt and
     exact D3 tables; byte-identical comparison of saved data files and
     search-ready cases/allowed files.
  4. Exact validation of all 32 deterministic shard outputs of
     search_k8_gen (case key coverage, shard index, D length 9, D[0]=1,
     sum(D)=nodes, leaves=0, found=0, no CAPPED, de/dmax, totals, SHA).
  5. Exact validation of the saved NONE-allowed-mode cross-check certificate
     (all 3968 cases, found=0, leaves=0, nodes=4,311,436).
  6. Validation of saved D3 brute-force audit logs, Lemma 1-3 numerical
     audit log, positive-control log, and legacy m5-engine partial cross-check.
Prints 'ALL K8_189 VERIFICATION CHECKS PASSED' and exits 0 iff all pass.
Supports optional --saved-only / --full flags (both run the same checks).
"""
import os, sys, re, json, hashlib, itertools
from math import comb
from collections import defaultdict, Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(PKG, "data")
INP = os.path.join(DATA, "inputs")
D3D = os.path.join(DATA, "d3")
OUT = os.path.join(PKG, "outputs")
LOG = os.path.join(PKG, "logs")

K = 8
MAXA = comb(K + 1, 2)                 # 36
R = 3 * (K + 1) * K + comb(K + 1, 3)  # 300
DMAX = comb(K + 1, 3) - 1             # 83
C3TOT = comb(K + 2, 3)                # 120
assert (MAXA, R, DMAX, C3TOT) == (36, 300, 83, 120)

INPUT_SHA = {
 "sols_k8.txt": "a3c8174279895a49d33018b0de0f2b549dfc2ca6c1f41a32c05a4acc62686e2d",
 "k8_nonforced224.txt": "c1fa85002e6da60cd07eb6068f434d6d5cc66e9d28e084617c0f1df0e74486f1",
 "k8_remaining35_valid.txt": "3043a9e911c840ee443769c59e58cd871c67583ba8e88ce7239531e3828a3605",
 "k8_forced191.txt": "3c850a799508aa982e0cf59946cb0c5822b10c1cf24723052b767f2264be8140",
 "k8_witnesses_canonical.txt": "79e71c331ea4c5a7ef9b6711710843a8534751e167c5afe32497497a2e450788",
 "k8_trans_valid_all.out": "4da841f2fb8d020b0519b8579b5771e4f1bdba2f5cb5e2103007d67e7fe4dd7d",
 "allowed_k8.txt": "00fbd4ab3db8399ca376f259ad5a36a1b8379419a05c4d415b397606eca10cd6",
 "cases_k8.txt": "3e329673f84995fc53cbf6706963713bca160397ca30c0c87b5abf4ee2581c54",
 "k8_open_canonical.txt": "e8c4cf1ff1cf4e69dc9d1fe73a0185d08e592bb153f1298463f5188087951486",
}
D3_SHA = {
 "d3_m1_60.txt": "e031c4b3a6c200ec78cd71c035c32872337efacf65c32d64d7d91a98f9c23517",
 "d3_m2_60.txt": "dcbadf52e8291ac9c863c7ef25cadf351b54c3a1f2bab5b9b219ad69e509f3e7",
 "d3_m3_60.txt": "2b58b3164cc34e9371b4a15643cbaa6575e06ca809a7aaf25547894ecd87e5b1",
 "d3_m4_60.txt": "308cef64a8f2d2509453bd615fac671edd5856c7b1ea8371b788598b692a20d0",
 "d3_m5_60.txt": "bed25476b5c35212b59abab2d7762c4298b5374d356c6352c56fbb5a05bc24bd",
 "d3_m6.txt": "7d2c3898fdbc94a65b02b7831939e7767015c11f256c9dbf84409af5b9cf259d",
 "d3_m6_27_60.txt": "0d36410e6addb5aad48a48cc6badaddaacf10906d7dd8c525ad6ff64c76c4645",
}
SRC_SHA = {
 "inherited/search_k.cpp": "eeaa39e40f21bab1e2dce903a6a752288a487c944bfea2a98f5476b2ffc00f2c",
 "inherited/reduce_nonforced.py": "4062dec2b1b0091023b2cccc72980af19b80228100844eb3021d762804169a2f",
 "inherited/search_k10_gen.cpp": "e0d7a1f2f7880381f3dd4d4ece9b6f7243357af374fc7ac130a7ca8c59a18b1e",
 "inherited/audit_k10_lemmas.cpp": "00eac22079959faf4ac1b02ab11dc76b061d9a3c42a5cd0c329081269f0d0267",
 "search_k8_gen.cpp": "edbbefac902283815cc626427f5098827141d67d2bb49b8688c24b41a9ccc214",
 "audit_k8_lemmas.cpp": "6205909ed19ef90a3006d33a3f12b55336bd0481bb4526e7d5d9f1c87d97cf99",
}
DATA_SHA = {
 "k8_signatures_all.txt": "33b943d1257f5b2e6a44052044f217945e1a381e4724386164bd85f606de3a16",
 "k8_forced.txt": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
 "k8_all_tuples.txt": "44a47e2dde691ca8e2a2eb40ea34aad16db91f453ffdcad9874f007da0350fbf",
 "k8_189_sigs.txt": "8d78fe85d242232c23116525000cf5913b05f0c095a9a6ead310c8feb0f63624",
 "k8_nonforced_cases_reduced.txt": "2eeef6f49bf9c4c84db6a91f7772975b91ad29d2574d22a3a67bf60fe33e0b24",
 "k8_nonforced_allowed_reduced.txt": "7e8d31ee6fd5db91411b7ec46bb3236bdf19ac8f648e529cd921da0e475ed34f",
 "k8_189_cases.txt": "d844705f2f684ed16d2bf83dc7fe2f0879a3dda6b62096b8f04181c0acf2f6f5",
 "k8_189_allowed.txt": "7e8d31ee6fd5db91411b7ec46bb3236bdf19ac8f648e529cd921da0e475ed34f",
 "reduction_summary.json": "4e7e914e42da30e5132fe6793dc819aa34ec9a80726c42e3a41155f9443d80f8",
 "gen_data_summary.json": "818e556bb3830600ff737ea84dd166f2b6d4ac7d767a61b787b60cca995f180c",
}
OUT_SHA = {
 "k8_189_canonical.txt": "b266af75d4c84aba3f867cebc1e6eac8c20cd3e9be0f09aa696004a65cef095c",
 "k8_189_summary.json": "7e0188004f6cae563794e9c19e835d78c38b9cbaef41b470ce583cf70baf8b95",
 "k8_189_none_canonical.txt": "3e6710fac86d002a4dfc1c30d494b7cebf95206c8bfb9e0e32014f9795c96cde",
 "k8_189_none_mode.txt": "3e6710fac86d002a4dfc1c30d494b7cebf95206c8bfb9e0e32014f9795c96cde",
}
LOG_SHA = {
 "controls.log": "fa77e9bbacc8273913b5fb255685b201b0df5a0419c0dbabdf0a9c9a4eb7b561",
 "lemmas_k8_audit.log": "d5e9acb470330e51bbe904ecb8f67f5c9d785299e37283dd785cdbfdc4a5024f",
}
BIN_SHA = {
 "build/search_k8_gen": "4681fab853fd55c830677314dbf00ed16b6a4760cb8f4c2648a85a67060968ed",
 "build/audit_k8_lemmas": "b35d7c428402e67df4e0bde0b11ab3b1eac7b602f0815eeb6352f9288aa9bf4e",
 "build/audit_d3_used": "1b406524595d6ab66e9294e6ce77d9aaab202424aa05c7caee381669c3fa88e4",
}

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()

def check_hashes():
    for sub, table in [("inputs", INPUT_SHA), ("d3", D3_SHA)]:
        for fn, h in table.items():
            got = sha(os.path.join(DATA, sub, fn))
            assert got == h, (sub, fn, got)
    for fn, h in SRC_SHA.items():
        got = sha(os.path.join(PKG, "src", fn))
        assert got == h, ("src", fn, got)
    for fn, h in DATA_SHA.items():
        got = sha(os.path.join(DATA, fn))
        assert got == h, ("data", fn, got)
    for fn, h in OUT_SHA.items():
        got = sha(os.path.join(OUT, fn))
        assert got == h, ("outputs", fn, got)
    for fn, h in LOG_SHA.items():
        got = sha(os.path.join(LOG, fn))
        assert got == h, ("logs", fn, got)
    for fn, h in BIN_SHA.items():
        p = os.path.join(PKG, fn)
        if os.path.exists(p):
            assert sha(p) == h, ("binary", fn, sha(p))
    print("[1] pinned SHA-256 hashes match: inputs(9), d3(7), src(6), data(10), outputs(4), logs(2), binaries(3 if present)")

def load_d3():
    D3 = {}
    for m in range(1, 6):
        for ln in open(os.path.join(D3D, "d3_m%d_60.txt" % m)):
            mm, L, v = map(int, ln.split())
            assert mm == m
            D3[(mm, L)] = v
    for ln in open(os.path.join(D3D, "d3_m6.txt")):
        mm, L, v = map(int, ln.split()); assert mm == 6; D3[(6, L)] = v
    for ln in open(os.path.join(D3D, "d3_m6_27_60.txt")):
        p = ln.split(); D3[(6, int(p[0].split("=")[1]))] = int(p[1].split("=")[1])
    return D3

def main():
    args = sys.argv[1:]
    assert all(a in ("--saved-only", "--full") for a in args), args
    check_hashes()

    # ---- audit raw sols and reconstruct all data/tuple structures ----
    sols = defaultdict(list)       # sig -> list (U,V,W,de)
    nsol = 0
    for ln in open(os.path.join(INP, "sols_k8.txt")):
        p = ln.split()
        if not p or p[0] != "SOL": continue
        v = list(map(int, p[1:]))
        assert len(v) == 15 and v[0] == K
        _, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3 = v
        assert a >= 0 and a + U <= MAXA
        assert 0 <= o <= min(U, V) and r == V - o
        assert a3 == U + r and a4 == W + q0
        assert de == R + (2*K - 2)*a + (K - 3)*a3 - 4*a4 and 0 <= de <= DMAX
        assert S2 == R + 5*(a + U) - 4*(V + W) and S2 >= 0
        assert S3 == 9*(a + r) - 4*q0 and S3 >= 0
        assert de == S2 + S3 + 4*o
        sols[(a, a3, a4)].append((U, V, W, de)); nsol += 1
    assert nsol == 505407 and len(sols) == 415
    forced = set(); nonforced = set()
    for sig, lst in sols.items():
        if all(sig[0] + U == MAXA and V >= 1 for (U, V, W, de) in lst):
            forced.add(sig)
        else:
            nonforced.add(sig)
    assert len(forced) == 191 and len(nonforced) == 224
    inp_forced = set(tuple(map(int, l.split()[:3])) for l in open(os.path.join(INP, "k8_forced191.txt")) if l.strip())
    inp_nonf = set(tuple(map(int, l.split()[:3])) for l in open(os.path.join(INP, "k8_nonforced224.txt")) if l.strip())
    assert inp_forced == forced and inp_nonf == nonforced
    rem35 = set(tuple(map(int, l.split())) for l in open(os.path.join(INP, "k8_remaining35_valid.txt")) if l.strip())
    assert len(rem35) == 35 and rem35 <= nonforced
    witsigs = []
    for ln in open(os.path.join(INP, "k8_witnesses_canonical.txt")):
        if not ln.strip(): continue
        tok = ln.split()
        assert tok[0] == "WITNESS"
        sig = tuple(map(int, tok[1].strip("()").split(",")))
        assert len(sig) == 3
        kv = dict(x.split("=") for x in tok[2:])
        assert int(kv["W0"]) < 0 and int(kv["W"]) > 0 and int(kv["p4"]) > 0
        witsigs.append(sig)
    assert len(witsigs) == 189 and len(set(witsigs)) == 189
    s189 = set(witsigs)
    assert s189 == nonforced - rem35
    print("[2] audited 505,407 solutions / 415 signatures; 191 forced + 224 nonforced; 189 = 224 - 35 witnesses")

    # ---- reconstruct D10-format data bytes and compare ----
    sig_lines = []; tuple_lines = []
    target = sorted(s189)
    for sig in target:
        a, a3, a4 = sig
        de = R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
        lst = sols[sig]
        assert all(x[3] == de for x in lst)
        rawcnt = len(lst)
        minW = min(W for (U, V, W, _) in lst); maxW = max(W for (U, V, W, _) in lst)
        minV = min(V for (U, V, W, _) in lst)
        maxA2U = max(a + U for (U, V, W, _) in lst)
        allA2Umax = 1 if all(a + U == MAXA for (U, V, W, _) in lst) else 0
        sig_lines.append("%d %d %d def=%d cnt=%d minW=%d maxW=%d minV=%d maxA2U=%d allA2Umax=%d\n"
                         % (a, a3, a4, de, rawcnt, minW, maxW, minV, maxA2U, allA2Umax))
        for g, V, W in sorted(set((a + U, V, W) for (U, V, W, _) in lst)):
            tuple_lines.append("%d %d %d %d %d %d\n" % (a, a3, a4, g, V, W))
    assert "".join(sig_lines) == open(os.path.join(DATA, "k8_signatures_all.txt")).read()
    assert "".join(tuple_lines) == open(os.path.join(DATA, "k8_all_tuples.txt")).read()
    assert open(os.path.join(DATA, "k8_forced.txt")).read() == ""
    assert "".join("%d %d %d\n" % s for s in target) == open(os.path.join(DATA, "k8_189_sigs.txt")).read()
    by_tuples = defaultdict(list)
    for ln in tuple_lines:
        a, a3, a4, g, V, W = map(int, ln.split())
        by_tuples[(a, a3, a4)].append((g, V, W))
    print("[3] D10-format signature/tuple data files byte-identical to independent reconstruction (189 sigs, %d tuples)" % len(tuple_lines))

    # ---- independent D3 and reduction re-derivation ----
    D3 = load_d3()
    def d3ub(m, L):
        if L <= 0 or m <= 0: return 0
        if m > L: m = L
        if m <= 6:
            if (m, L) in D3: return D3[(m, L)]
            if m <= 4: return [0, 1, 4, 10, 20][m]
        return min(comb(m + 2, 3), L)
    def d3_bound(a, g, V, tau, rho):
        mup = max(0, K - a - (MAXA - g))
        T = 2*tau + rho; b0 = (2*tau)//3 + 1; L = T - 3*b0
        return C3TOT - comb(mup + 2, 3) - V + d3ub(mup, max(0, L))
    def range_bound(a, g, tau, rho):
        A = a + (MAXA - g)
        e1 = (tau + 1)//2 if A == 0 else max(1, K + 1 - A)
        T = 2*(tau + rho) - rho
        lo = max(tau, 3*e1); hi = min(T - 1, 3*tau - 6)
        return max(0, hi - lo + 1)

    raw_cases = 0; raw_p4 = Counter(); raw_sigs = set(); raw_sigp4 = defaultdict(set)
    d3_cases = 0; d3_p4 = Counter(); d3_sigs = set()
    r_cases = 0; r_p4 = Counter(); r_sigs = set()
    red_cases = []; red_allowed = defaultdict(list)
    pmax_ge1_sigs = set()
    for sig in target:
        a, a3, a4 = sig
        de = R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
        rmax = DMAX - de
        Lm4 = 3*K + 2*a + a3
        pm = rmax // Lm4
        if pm >= 1: pmax_ge1_sigs.add(sig)
        ts = by_tuples[sig]
        for p4 in range(pm + 1):
            rhimax = rmax - p4 * Lm4
            if rhimax < 0: continue
            mbase = K + 1 + a + a3 + a4 + p4
            for rho in range(rhimax + 1):
                raw_cases += 1; raw_p4[p4] += 1; raw_sigs.add(sig); raw_sigp4[sig].add(p4)
                tau = mbase - rho
                good1 = []; good2 = []
                for g, V, W in ts:
                    if V >= 1:
                        ok1 = (W <= d3_bound(a, g, V, tau, rho))
                    else:
                        ok1 = True
                    if ok1:
                        good1.append((g, V, W))
                        if W <= range_bound(a, g, tau, rho):
                            good2.append((g, V, W))
                if good1:
                    d3_cases += 1; d3_p4[p4] += 1; d3_sigs.add(sig)
                if good2:
                    r_cases += 1; r_p4[p4] += 1; r_sigs.add(sig)
                    red_cases.append((a, a3, a4, de, rho, p4, len(good2)))
                    red_allowed[(a, a3, a4, rho, p4)] = [(g - a, V, W) for g, V, W in good2]
    assert (raw_cases, dict(raw_p4), len(raw_sigs)) == (4963, {0: 4843, 1: 120}, 189)
    assert (d3_cases, dict(d3_p4), len(d3_sigs)) == (4963, {0: 4843, 1: 120}, 189)
    assert (r_cases, dict(r_p4), len(r_sigs)) == (3968, {0: 3932, 1: 36}, 171)
    assert len(pmax_ge1_sigs) == 11
    # matched reduce_nonforced.py output formats/order
    text_cases = "".join("nonforced %d %d %d %d %d %d %d\n" % c for c in red_cases)
    text_allowed = "".join("%d %d %d %d %d nonforced %d %d %d\n" % (key[0], key[1], key[2], key[3], key[4], U, V, W)
                           for key in sorted(red_allowed) for (U, V, W) in red_allowed[key])
    assert text_cases == open(os.path.join(DATA, "k8_nonforced_cases_reduced.txt")).read()
    assert text_allowed == open(os.path.join(DATA, "k8_nonforced_allowed_reduced.txt")).read()
    # search-ready files
    cases = []
    for c in red_cases:
        a, a3, a4, de, rho, p4, nallow = c
        al = red_allowed[(a, a3, a4, rho, p4)]
        assert len(al) == nallow
        ming = min(a + U for (U, V, W) in al)
        dmax = MAXA - ming
        cases.append(dict(a=a, a3=a3, a4=a4, de=de, rho=rho, p4=p4, dmax=dmax,
                          nallow=nallow, m=K+1+a+a3+a4+p4,
                          al=[(a + U, V, W) for (U, V, W) in al]))
    cases.sort(key=lambda c: (c["a"], c["a3"], c["a4"], c["rho"], c["p4"]))
    text_sc = "".join("nonforced %d %d %d %d %d %d %d %d\n"
                      % (c["a"], c["a3"], c["a4"], c["de"], c["rho"], c["p4"], c["dmax"], c["nallow"])
                      for c in cases)
    text_sa = "".join("%d %d %d %d %d nonforced %d %d %d\n"
                      % (c["a"], c["a3"], c["a4"], c["rho"], c["p4"], g - c["a"], V, W)
                      for c in cases for (g, V, W) in sorted(c["al"]))
    assert text_sc == open(os.path.join(DATA, "k8_189_cases.txt")).read()
    assert text_sa == open(os.path.join(DATA, "k8_189_allowed.txt")).read()
    # compare summary json fields
    summ = json.load(open(os.path.join(DATA, "reduction_summary.json")))
    assert summ["K"] == 8 and summ["d3mode"] == "exact"
    assert summ["nsigs"] == 189 and summ["nforced"] == 0 and summ["nnonforced"] == 189
    assert summ["distinct_all_tuples"] == len(tuple_lines) == 1612
    assert summ["raw"] == dict(sigs=189, cases=4963, p4={"0": 4843, "1": 120})
    assert summ["d3gen"] == dict(sigs=189, cases=4963, p4={"0": 4843, "1": 120})
    assert summ["range"] == dict(sigs=171, cases=3968, p4={"0": 3932, "1": 36})
    assert summ["eliminated"] == dict(cases=995, sigs=18, d3_cases=0, d3_sigs=0, range_cases=995, range_sigs=18)
    print("[4] reduction re-derived independently and byte-identical: raw 4963 -> D3gen 4963 -> range 3968 cases / 171 sigs (p4 3932/36)")
    print("    p_max>=1 raw signatures: %d (all 120 raw p4=1 cases included; 36 survive range in 5 signatures)" % len(pmax_ge1_sigs))

    # ---- validate shard outputs ----
    PAT = re.compile(r"^CASE8 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
    keyidx = {}
    for i, c in enumerate(cases):
        key = (c["a"], c["a3"], c["a4"], c["rho"], c["p4"])
        assert key not in keyidx
        keyidx[key] = i
    NSH = 32
    lines = {}; shard_stats = {}
    for s in range(NSH):
        fn = os.path.join(OUT, "shard_%02d_of_%02d.txt" % (s, NSH))
        got = 0; nodes = 0
        for ln in open(fn):
            ln = ln.strip()
            if not ln: continue
            m = PAT.match(ln); assert m, (fn, ln[:120])
            a, a3, a4, de, rho, p4, dmax, n, l, f = map(int, m.groups()[:10])
            D = list(map(int, m.group(11).split(",")))
            rest = m.group(12)
            key = (a, a3, a4, rho, p4)
            assert key in keyidx, (fn, "foreign key", key)
            idx = keyidx[key]
            assert idx % NSH == s, (fn, "wrong shard", key, idx, s)
            assert key not in lines, (fn, "duplicate", key)
            c = cases[idx]
            assert de == c["de"] and dmax == c["dmax"], (fn, key)
            assert len(D) == K + 1 and D[0] == 1 and sum(D) == n and all(x >= 0 for x in D), (fn, key)
            assert n > 0 and l == 0 and f == 0, (fn, key, n, l, f)
            assert "CAPPED" not in rest, (fn, key)
            lines[key] = ln; got += 1; nodes += n
        assert got == len(range(s, len(cases), NSH)), (s, got)
        shard_stats["shard_%02d_of_%02d.txt" % (s, NSH)] = dict(cases=got, nodes=nodes, sha256=sha(fn))
    assert len(lines) == len(cases) == 3968
    canon_text = "".join(lines[(c["a"], c["a3"], c["a4"], c["rho"], c["p4"])] + "\n" for c in cases)
    assert canon_text == open(os.path.join(OUT, "k8_189_canonical.txt")).read()
    total_nodes = sum(v["nodes"] for v in shard_stats.values())
    max_nodes = max(int(PAT.match(v).group(8)) for v in lines.values())
    assert total_nodes == 33195 and max_nodes == 283
    summary = json.load(open(os.path.join(OUT, "k8_189_summary.json")))
    assert summary["total_cases"] == 3968 and summary["unique_keys"] == 3968
    assert summary["total_nodes"] == 33195 and summary["leaves_total"] == 0 and summary["found_total"] == 0 and summary["capped"] == 0
    assert summary["p4_cases"] == {"0": 3932, "1": 36}
    assert summary["max_nodes_case"] == 283
    assert summary["shard_stats"] == shard_stats
    assert summary["canonical_sha256"] == OUT_SHA["k8_189_canonical.txt"]
    print("[5] 32 shard outputs validated: 3968/3968 unique keys, correct shard placement, D len 9, D[0]=1, sum(D)=nodes,")
    print("    leaves=0, found=0, no CAPPED, total nodes=33,195, max=283, canonical SHA-256 matches")

    # ---- validate NONE-allowed-mode cross-check certificate ----
    none_lines = {}
    none_nodes = 0; none_max = 0
    for ln in open(os.path.join(OUT, "k8_189_none_canonical.txt")):
        ln = ln.strip()
        if not ln: continue
        m = PAT.match(ln); assert m, ln[:120]
        a, a3, a4, de, rho, p4, dmax, n, l, f = map(int, m.groups()[:10])
        D = list(map(int, m.group(11).split(",")))
        key = (a, a3, a4, rho, p4)
        assert key in keyidx and key not in none_lines
        c = cases[keyidx[key]]
        assert de == c["de"] and dmax == c["dmax"]
        assert len(D) == K + 1 and D[0] == 1 and sum(D) == n and all(x >= 0 for x in D)
        assert n > 0 and l == 0 and f == 0 and "CAPPED" not in m.group(12)
        none_lines[key] = ln; none_nodes += n; none_max = max(none_max, n)
    assert len(none_lines) == 3968 and none_nodes == 4311436 and none_max == 26071
    assert "".join(none_lines[(c["a"], c["a3"], c["a4"], c["rho"], c["p4"])] + "\n" for c in cases) == \
           open(os.path.join(OUT, "k8_189_none_canonical.txt")).read()
    print("[6] NONE-allowed-mode cross-check validated: 3968/3968 cases found=0 leaves=0 no CAPPED, nodes=4,311,436, max=26,071")

    # ---- validate D3 brute logs, lemmas log, controls log, legacy partial ----
    # D3 brute logs cover all used table entries: m=1..4 L<=42, m=5 L<=51, m=6 L<=60
    cnt4 = 0
    for ln in open(os.path.join(LOG, "d3_m4_brute.txt")):
        m, L, v = map(int, ln.split()); assert D3[(m, L)] == v; cnt4 += 1
    assert cnt4 == 168
    cnt5 = 0
    for ln in open(os.path.join(LOG, "d3_m5_brute.txt")):
        m, L, v = map(int, ln.split()); assert m == 5 and D3[(m, L)] == v; cnt5 += 1
    assert cnt5 == 51
    cnt6 = 0
    for ln in open(os.path.join(LOG, "d3_m6_brute.txt")):
        m, L, v = map(int, ln.split()); assert m == 6 and D3[(m, L)] == v; cnt6 += 1
    assert cnt6 == 60
    lem = open(os.path.join(LOG, "lemmas_k8_audit.log")).read()
    assert "SUMMARY sets=40710 checks=3419640 violations=0/0/0 minSlacks=0,0,0,0" in lem
    ctl = open(os.path.join(LOG, "controls.log")).read()
    for needle in ["[A] reproduced 11/11 m5 648-case sample cases exactly (nodes=2132064, leaves=found=0)",
                   "[B] K=3,4 brute pruning cross-check passed: 84 signature cases matched brute found counts",
                   "[C] K=8 direct brute cross-check passed: 123123 Delta sets, 8 (sig,p4) cases matched brute found counts",
                   "[D] all 648 accepted m5 cases reproduced by search_k8_gen: found=0 leaves=0 no CAPPED, nodes=2495",
                   "[E] dmax=0 positive controls passed: total_found=18 total_nodes=1946265",
                   "ALL CONTROLS PASSED"]:
        assert needle in ctl, needle
    # legacy m5 inherited-engine partial cross-check: 208 cases, found=0, nodes=55,055,568
    leg = {}
    lpat = re.compile(r"^CASE8 a=(\d+) a3=(\d+) a4=(\d+) de=(\d+) rho=(\d+) p4=(\d+) dmax=(\d+) m=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")
    ltot = 0; lcnt = 0
    for fn in ["shard_00_of_32.txt", "shard_01_of_32.txt"]:
        for ln in open(os.path.join(OUT, "legacy_m5engine", fn)):
            m = lpat.match(ln.strip()); assert m, ln[:120]
            vals = list(map(int, m.groups()[:11])); D = list(map(int, m.group(12).split(",")))
            key = (vals[0], vals[1], vals[2], vals[4], vals[5])
            assert key in keyidx and key not in leg
            c = cases[keyidx[key]]
            assert vals[3] == c["de"] and vals[6] == c["dmax"] and vals[7] == c["m"]
            assert len(D) == K + 1 and D[0] == 1 and sum(D) == vals[8]
            assert vals[9] == 0 and vals[10] == 0
            leg[key] = vals[8]; ltot += vals[8]; lcnt += 1
    assert lcnt == 208 and ltot == 55055568
    print("[7] D3 brute logs match tables (168+51+60 entries); Lemmas 1-3 audit 40,710 sets / 3,419,640 checks, 0/0/0 violations;")
    print("    controls A-E PASSED; legacy inherited-engine partial cross-check 208 cases / 55,055,568 nodes all found=0")

    print("ALL K8_189 VERIFICATION CHECKS PASSED")
    return 0

if __name__ == "__main__":
    sys.exit(main())

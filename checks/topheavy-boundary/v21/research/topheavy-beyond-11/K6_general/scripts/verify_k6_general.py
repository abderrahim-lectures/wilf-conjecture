#!/usr/bin/env python3
"""Independent exact verifier for the K=6 concentrated depth-4 classification
via the general-K auxiliary stream, general-K Lemmas 1-3 and exact search.

Usage:
  python3 scripts/verify_k6_general.py --saved-only [--write-cert]
  python3 scripts/verify_k6_general.py --full [--write-cert]
      (--full first runs scripts/full_reproduce.sh, which rebuilds the binaries,
       re-runs the fresh general-K enumeration 6 1 + analyze_k + reduction +
       search shards into work/fresh and byte-compares everything to the saved
       canonical artifacts.)

Every assertion uses exact Python integer arithmetic / math.comb / SHA-256.
No floating point is used anywhere.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(PKG, "data")
ENUM = os.path.join(DATA, "enum_k6")
OUT = os.path.join(PKG, "outputs")
CTRL = os.path.join(OUT, "controls")
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
PRIOR_K6 = os.path.join(REPO, ".ultramath", "smxx4ptj3", "m6")

sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(DATA, "inherited"))
from k6_eval import evaluate_concentrated_depth4
from witnesses_k6 import WITNESSES
import brute_k6

K = 6
KP1 = K + 1
MAXA = comb(KP1, 2)                  # 21
R = 3 * KP1 * (KP1 - 1) + comb(KP1, 3)   # 161
DMAX = comb(KP1, 3) - 1              # 34
C3TOT = comb(K + 2, 3)               # 56
assert (MAXA, R, DMAX, C3TOT) == (21, 161, 34, 56)
EMPTY_SHA = hashlib.sha256(b"").hexdigest()
LINES = []


def log(s):
    print(s)
    LINES.append(s)


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def sha_text(t):
    return hashlib.sha256(t.encode()).hexdigest()


# ---------------- pinned SHA-256 of canonical package artifacts ----------------
PINS = {
    "data/k6_stream.txt": "b7bca1c4b429b0f4b1d909f740ed8a8d748d31f7d23f908aaf22d57c3874cb8d",
    "data/enum_k6/k6_all_tuples.txt": "ed030dca186c1b81288b5b19941a8f41cd55cf968477710b0d17cd8d37f29b3b",
    "data/enum_k6/k6_signatures_all.txt": "2a7464f56371da1890225a736370e279d14c301a6ab8f7b8e695c63dcfca21de",
    "data/enum_k6/k6_forced.txt": "65562c6b36cb91fbea5b97358e79992ef7bc0ec4f2dd0a8532d68f7b5a8261be",
    "data/enum_k6/k6_survD3.txt": EMPTY_SHA,
    "data/enum_k6/k6_cases_full.txt": EMPTY_SHA,
    "data/enum_k6/k6_allowed_full.txt": EMPTY_SHA,
    "data/enum_k6/k6_nonforced_cases_reduced.txt":
        "18af32e8d5ce8f6628483a0c5dd261495a27f2326abb4512e9d95c047ce6582f",
    "data/enum_k6/k6_nonforced_allowed_reduced.txt":
        "665fbb4b8512430b33585600b6968330c47da01f8a67232a5dcf48afe3a8cade",
    "data/enum_k6/reduction_summary.json":
        "dd1af60806d30b8aed0b89c9ac7566b996d85f4c9c95674a3169debf9e87a8b1",
    "data/k6_nonforced_cases.txt":
        "e0560fd49830e0ce667659a69902308fe5562704af25a6bb48ea46e07bc4ab49",
    "data/k6_nonforced_allowed.txt":
        "665fbb4b8512430b33585600b6968330c47da01f8a67232a5dcf48afe3a8cade",
    "data/k6_forced_cases_search.txt": EMPTY_SHA,
    "scripts/enum_abstract_stream.cpp":
        "c5b18a0fb3ae858a835b5efb55ecbf795c05c5e890eef2c8f71cfe7e9b578dd9",
    "scripts/analyze_k.cpp":
        "0b7e50345331495895ed66f67dd3c1718ea97102c2555d0887b259a3362d1bdc",
    "scripts/reduce_nonforced.py":
        "4062dec2b1b0091023b2cccc72980af19b80228100844eb3021d762804169a2f",
    "scripts/search_k11_gen.cpp":
        "129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2",
    "scripts/search_k6_gen.cpp":
        "9951e5e8a646ce8cf2d1ba4cc76d1414efad27df6ba28cf79a7ce3a18e1dcbc6",
    "scripts/k6_eval.py":
        "59027f99455c9f884a18ae2aa7c2f2153865f88492200d3a95d12aab9be62af1",
    "scripts/brute_k6.py":
        "97f0bc3cd270aca4eee6b04d886b8868daebaaf1ea406dd1c559a1bb6bdf52ed",
    "scripts/make_cases_k6.py":
        "595c2f1789f61f8944203deb17dd44858b7a5b11f5df662443920d2b9c5d018b",
    "scripts/run_controls.py":
        "02cabd635026eff74d9982dfabfcdd73b45b699d34cdfbca5def6d8d5499a31a",
    "bin/enum_abstract_stream":
        "132faad60237066d2e80805d74a9e71da51bf1141aba1c9efc9428afd3e2b166",
    "bin/analyze_k":
        "47efc42a0a1eb3c963dd1ebb714aa35dad205a446758a794dd9e28fed6c1e06f",
    "bin/search_k6_gen":
        "1d76b77d5dda1470719239da7c54b1ac0cd85405cc648bb40a6dccdc6be893fa",
    "bin/p4zero_all_inherited":
        "aca65d5eee0b103255ec24f7e6c4fcd0a1981fa2afca21034772d5941b4e9a75",
    "bin/search_k11_gen_rebuild_check":
        "39655c20bae021d7cad59f8bda74a68076cb4d529fecf561e330df0f20cd0707",
    "data/inherited/conc_eval.hpp":
        "350b0c6bea246b5d526a78964e11b2a7f527dd71516292c44126eaf0df2670f7",
    "data/inherited/k6_signatures.txt":
        "f0c8d29f054d5bd8689da2604885640337c2fa6e72787c3a220de0ce5a1f878c",
    "data/inherited/p4zero_all.cpp":
        "4b1f620afac1e87979993d86e97ba28e25582edf54b9135af4929f471a28d922",
    "data/inherited/p4zero_all.out":
        "abb56f3babba57ece9d64c3ac218eb34c5074ba891303032be33caaea5280771",
    "data/inherited/test_pruning.out":
        "abf8c4cbe7a545c72bad84f240c14c9f613c92d3a96ce9f985273408db6347e5",
    "data/inherited/verify_k6.out":
        "8088dc5dfb8839333f165aa5233d49a9e3812b069dc856890533268691d14bad",
    "data/inherited/verify_k6.py":
        "d4e428149e29d115fa83ef361b33763065a180bcbd200301a2d69800809295ba",
    "data/inherited/witnesses_k6.py":
        "61c4abecd1bd472497d5e0cf991e5031f71fb5b6481ccc9028e1b2e7acf69294",
    "data/d3/d3_m1_60.txt":
        "e031c4b3a6c200ec78cd71c035c32872337efacf65c32d64d7d91a98f9c23517",
    "data/d3/d3_m2_60.txt":
        "dcbadf52e8291ac9c863c7ef25cadf351b54c3a1f2bab5b9b219ad69e509f3e7",
    "data/d3/d3_m3_60.txt":
        "2b58b3164cc34e9371b4a15643cbaa6575e06ca809a7aaf25547894ecd87e5b1",
    "data/d3/d3_m4_60.txt":
        "308cef64a8f2d2509453bd615fac671edd5856c7b1ea8371b788598b692a20d0",
    "data/d3/d3_m5_60.txt":
        "bed25476b5c35212b59abab2d7762c4298b5374d356c6352c56fbb5a05bc24bd",
    "data/d3/d3_m6.txt":
        "7d2c3898fdbc94a65b02b7831939e7767015c11f256c9dbf84409af5b9cf259d",
    "data/d3/d3_m6_27_60.txt":
        "0d36410e6addb5aad48a48cc6badaddaacf10906d7dd8c525ad6ff64c76c4645",
    "outputs/controls/brute_k6.txt":
        "14abb7de9017346bbf6829155822d7fb7de9074de8a5d5e5f0d6b4de66c39203",
    "outputs/controls/brute_none_out.txt":
        "643a7d998f7e983335d4be647513b0dc0d70fa29c710a14df98030fb325353c4",
    "outputs/controls/brute_tuple_out.txt":
        "bc07df4012045e08dac1bc2d2702fd8e542184974b92ee2fb51e7bdd9bb64168",
    "outputs/controls/brute_none.stdout":
        "4aef2ecf9ebddcaca9f2d685c9dc655eefff536b75a04e974067ec0fa808bb88",
    "outputs/controls/brute_tuple.stdout":
        "4aef2ecf9ebddcaca9f2d685c9dc655eefff536b75a04e974067ec0fa808bb88",
    "outputs/controls/reduced_none_out.txt":
        "f4bb54b20ec4dfd01c9c53826ccf3d4278e6ed6a0d05705f21cda58dbaaa29d8",
    "outputs/nonforced_shards/shard_00_of_8.txt":
        "2d1969a42841cecfe952b350af2b395bf2e5fe91e1d9acab01b8c28bc2e21851",
    "outputs/nonforced_shards/shard_01_of_8.txt":
        "5c4860f28c504161512f6e7271d3a24cf4d0a8972f27f416c251583a6c44959c",
    "outputs/nonforced_shards/shard_02_of_8.txt":
        "b7ab530a5011650dc7e1e5513d9d737572b85fa4db3fb3852e094504fa1a5069",
    "outputs/nonforced_shards/shard_03_of_8.txt":
        "d9a82d499681a1390b1e83aa014dec450117129a5a67d78817004db7e7f66a97",
    "outputs/nonforced_shards/shard_04_of_8.txt":
        "ea4ac9d2243ba176810ee8e27364fb3eb0235d1316028088d90f1c0df48d8474",
    "outputs/nonforced_shards/shard_05_of_8.txt":
        "77b9ceb99487b5550af11b2d32d828c85323324e84a79336b28d5cd35733788b",
    "outputs/nonforced_shards/shard_06_of_8.txt":
        "405d18608c80f567a752baf7e18b9ed2a70c91a16de9240494b0544171b5ed8d",
    "outputs/nonforced_shards/shard_07_of_8.txt":
        "4e0121371eaca1b8d6878b93eb85991f8f608c6faf216e7d03df659789e96959",
}
PIN_STREAM_SHA = PINS["data/k6_stream.txt"]
PIN_SIGLIST_SHA = "efbde19b04cdeffdfc0f177d78e4180681d63b05e86640455c056cf22d8bb01c"
PIN_WITNESS_SHA = "04d27a6ebdb7669a513655ae1b48b38f7a7e55794eff3a037183ed03358109c0"
PIN_CANON_OUT_SHA = "951b473363556261caaf65d5224abc3a1410e1123b3aa321ab281090d4ac4429"
PIN_NONFORCED_CASES_SHA = PINS["data/k6_nonforced_cases.txt"]
PIN_NONFORCED_ALLOWED_SHA = PINS["data/k6_nonforced_allowed.txt"]

CASE_RE = re.compile(
    r"^CASE6 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")
FOUND_RE = re.compile(
    r"^FOUND K=6 sig=\((\d+),(\d+),(\d+)\) p4=(\d+) m=(\d+) rho=(\d+) "
    r"D=\(([0-9,]+)\)$")


# ---------------- independent exact enumeration of auxiliary solutions --------
def mac_repr(h, d):
    if h <= 0:
        return []
    parts = []
    rem = h
    kd = 0
    while comb(kd + 1, d) <= rem:
        kd += 1
    while rem > 0 and d >= 1:
        while kd >= d and comb(kd, d) > rem:
            kd -= 1
        if kd < d:
            break
        rem -= comb(kd, d)
        parts.append((kd, d))
        kd -= 1
        d -= 1
    return parts


def macc(h, d):
    if h <= 0:
        return 0
    return sum(comb(a + 1, b + 1) for a, b in mac_repr(h, d))


def enumerate_aux(K):
    """Independent Python re-enumeration of all auxiliary near-miss solutions
    of the general-K Theorem C decomposition + Macaulay + Lemma 2/3 bounds."""
    k = K + 1
    Rk = 3 * k * (k - 1) + comb(k, 3)
    Dmax = comb(k, 3) - 1
    max_a = comb(k, 2)
    H = 2 * max_a + 200
    ma2 = [macc(h, 2) for h in range(H)]
    ma3 = [macc(h, 3) for h in range(H)]
    sols = []
    for a in range(0, max_a + 1):
        for U in range(0, max_a - a + 1):
            h2 = a + U
            mh2 = ma2[h2]
            vwmax = min(mh2, (Rk + (K - 3) * h2) // 4)
            for V in range(0, vwmax + 1):
                olo = max(0, V - ma2[a])
                ohi = min(U, V)
                for o in range(olo, ohi + 1):
                    r = V - o
                    mr3 = ma3[r]
                    for W in range(0, vwmax - V + 1):
                        vw = V + W
                        mh3 = ma3[vw]
                        S2 = Rk + (K - 3) * h2 - 4 * vw
                        if S2 < 0:
                            continue
                        q0max = min(mr3, mh3, k * (a + r) // 4)
                        for q0 in range(0, q0max + 1):
                            S3 = k * (a + r) - 4 * q0
                            if S3 < 0:
                                continue
                            defect = S2 + S3 + 4 * o
                            if defect > Dmax:
                                continue
                            a3 = U + r
                            a4 = W + q0
                            zmax = min(mh3, W + q0)
                            if zmax < q0:
                                continue
                            for z in range(q0, zmax + 1):
                                q = z - q0
                                sols.append((K, a, a3, a4, defect, U, V, W,
                                             o, r, q0, z, q, S2, S3))
    return sols


# ---------------- D3 tables (exact accepted tables) --------------------------
def load_d3():
    D = {}
    for m in range(1, 7):
        fn = os.path.join(DATA, "d3", "d3_m%d_60.txt" % m if m <= 5 else "d3_m6.txt")
        for line in open(fn):
            mm, L, v = map(int, line.split())
            D[(m, L)] = v
    fn = os.path.join(DATA, "d3", "d3_m6_27_60.txt")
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


# =============================================================================
def main():
    mode_full = "--full" in sys.argv
    write_cert = "--write-cert" in sys.argv
    saved_only = "--saved-only" in sys.argv
    if mode_full and saved_only:
        raise SystemExit("choose one of --saved-only / --full")
    if mode_full:
        log("[full] running scripts/full_reproduce.sh")
        p = subprocess.run(["bash", os.path.join(HERE, "full_reproduce.sh")],
                           cwd=PKG, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True)
        open(os.path.join(PKG, "logs", "full_reproduce.log"), "w").write(p.stdout)
        assert p.returncode == 0, p.stdout[-2000:]

    # ---- 0. pinned hashes ----
    log("== 0. pinned artifact hashes ==")
    for rel, h in sorted(PINS.items()):
        fn = os.path.join(PKG, rel)
        assert os.path.exists(fn), rel
        got = sha(fn)
        assert got == h, (rel, got, h)
    log("  %d pinned file hashes match" % len(PINS))

    # inherited source byte-identity audit (read-only against prior packages)
    audit = []
    byte_pairs = [
        ("scripts/enum_abstract_stream.cpp", os.path.join(D10, "scripts", "enum_abstract_stream.cpp")),
        ("scripts/analyze_k.cpp", os.path.join(D10, "scripts", "analyze_k.cpp")),
        ("scripts/reduce_nonforced.py", os.path.join(D10, "scripts", "reduce_nonforced.py")),
        ("scripts/search_k11_gen.cpp", os.path.join(D10, "scripts", "search_k11_gen.cpp")),
        ("data/inherited/verify_k6.py", os.path.join(PRIOR_K6, "verify_k6.py")),
        ("data/inherited/witnesses_k6.py", os.path.join(PRIOR_K6, "work", "witnesses_k6.py")),
        ("data/inherited/p4zero_all.cpp", os.path.join(PRIOR_K6, "work", "p4zero_all.cpp")),
        ("data/inherited/conc_eval.hpp", os.path.join(PRIOR_K6, "work", "conc_eval.hpp")),
        ("data/inherited/k6_signatures.txt", os.path.join(PRIOR_K6, "data", "k6_signatures.txt")),
        ("data/inherited/p4zero_all.out", os.path.join(PRIOR_K6, "outputs", "p4zero_all.out")),
        ("data/inherited/test_pruning.out", os.path.join(PRIOR_K6, "outputs", "test_pruning.out")),
        ("data/inherited/verify_k6.out", os.path.join(PRIOR_K6, "outputs", "verify_k6.out")),
    ]
    for rel, orig in byte_pairs:
        if os.path.exists(orig):
            assert open(os.path.join(PKG, rel), "rb").read() == open(orig, "rb").read(), rel
            audit.append("BYTE_IDENTICAL %s %s" % (rel, orig))
        else:
            audit.append("ORIGINAL_ABSENT_SKIPPED %s %s" % (rel, orig))
    for m in range(1, 7):
        fn = "d3_m%d_60.txt" % m if m <= 5 else "d3_m6.txt"
        orig = os.path.join(D10, "data", "d3", fn)
        if os.path.exists(orig):
            assert open(os.path.join(PKG, "data", "d3", fn), "rb").read() == open(orig, "rb").read(), fn
            audit.append("BYTE_IDENTICAL data/d3/%s" % fn)
    orig = os.path.join(D10, "data", "d3", "d3_m6_27_60.txt")
    if os.path.exists(orig):
        assert open(os.path.join(PKG, "data", "d3", "d3_m6_27_60.txt"), "rb").read() == open(orig, "rb").read()
        audit.append("BYTE_IDENTICAL data/d3/d3_m6_27_60.txt")
    open(os.path.join(PKG, "logs", "inherited_audit.log"), "w").write("\n".join(audit) + "\n")
    log("  inherited byte-identity audit entries: %d (all present originals identical)" % len(audit))

    # ---- 1. stream + independent enumeration ----
    log("== 1. fresh general-K stream K=6 and independent enumeration ==")
    stream_path = os.path.join(DATA, "k6_stream.txt")
    header = None
    stream_sols = []
    stream_sigs = []
    for ln in open(stream_path):
        s = ln.rstrip("\n")
        if s.startswith("SOL "):
            p = s.split()
            assert len(p) == 16, s
            stream_sols.append(tuple(map(int, p[1:])))
        elif s.startswith("SIG "):
            stream_sigs.append(s)
        elif s.startswith("K="):
            assert header is None
            header = s
        else:
            raise AssertionError("bad stream line: " + s[:80])
    exp_header = ("K=6 k=7 R=161 Ck=35 Dmax=34 max_a=21 auxsols=12510 "
                  "signatures=61")
    assert header == exp_header, header
    assert len(stream_sols) == 12510, len(stream_sols)
    assert len(stream_sigs) == 61, len(stream_sigs)
    # validate every SOL tuple against exact constraints
    for s in stream_sols:
        (K0, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3) = s
        assert K0 == K
        assert 0 <= a and a + U <= MAXA
        assert U >= 0 and V >= 0 and W >= 0
        assert 0 <= o <= min(U, V) and r == V - o
        assert V + W <= macc(a + U, 2)
        assert r <= macc(a, 2)
        assert z <= macc(V + W, 3)
        assert 0 <= q0 <= z and q == z - q0 and q <= W
        assert q0 <= macc(r, 3)
        assert a3 == U + r and a4 == W + q0
        assert S2 == R + (K - 3) * (a + U) - 4 * (V + W) and S2 >= 0
        assert S3 == KP1 * (a + r) - 4 * q0 and S3 >= 0
        assert de == S2 + S3 + 4 * o
        assert de == R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        assert 0 <= de <= DMAX
    sols = enumerate_aux(K)
    assert len(sols) == 12510
    assert sorted(sols) == sorted(stream_sols)
    log("  stream: 12510 SOL / 61 SIG; independent Python re-enumeration identical")
    log("  stream SHA-256 %s" % PIN_STREAM_SHA)

    by = defaultdict(list)
    for s in sols:
        by[(s[1], s[2], s[3])].append(s)
    assert len(by) == 61

    # SIG lines and k6_signatures_all.txt independent reconstruction
    sig_lines = []
    sig_entries = []
    for key in sorted(by):
        a, a3, a4 = key
        ss = by[key]
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        cnt = len(ss)
        minW = min(x[7] for x in ss)
        maxW = max(x[7] for x in ss)
        minV = min(x[6] for x in ss)
        maxA2U = max(a + x[5] for x in ss)
        allA2Umax = 1 if all(a + x[5] == MAXA for x in ss) else 0
        assert de == ss[0][4]
        sig_entries.append(dict(sig=key, a2=a, a3=a3, a4=a4, de=de, cnt=cnt,
                                minW=minW, maxW=maxW, minV=minV,
                                maxA2U=maxA2U, allA2Umax=allA2Umax))
        sig_lines.append("SIG %d %d %d %d def=%d cnt=%d minW=%d maxW=%d minV=%d "
                         "maxA2U=%d allA2Umax=%d" %
                         (K, a, a3, a4, de, cnt, minW, maxW, minV, maxA2U, allA2Umax))
    assert sig_lines == stream_sigs
    sig_all_txt = "".join(
        "%d %d %d def=%d cnt=%d minW=%d maxW=%d minV=%d maxA2U=%d allA2Umax=%d\n" %
        (e["a2"], e["a3"], e["a4"], e["de"], e["cnt"], e["minW"], e["maxW"],
         e["minV"], e["maxA2U"], e["allA2Umax"]) for e in sig_entries)
    assert open(os.path.join(ENUM, "k6_signatures_all.txt")).read() == sig_all_txt
    siglist = "\n".join(str(tuple(k) + (by[k][0][4],)) for k in sorted(by)) + "\n"
    assert sha_text(siglist) == PIN_SIGLIST_SHA
    log("  SIG summary lines and k6_signatures_all.txt match; signature-list SHA %s"
        % PIN_SIGLIST_SHA)

    # ---- 2. classification forced-both vs nonforced ----
    log("== 2. forced-both / nonforced classification ==")
    forced = sorted(k for k in by if all(x[1] + x[5] == MAXA and x[6] >= 1
                                         for x in by[k]))
    nonforced = sorted(k for k in by if k not in forced)
    assert len(forced) == 27 and len(nonforced) == 34
    forced_txt = "".join("%d %d %d\n" % k for k in forced)
    assert open(os.path.join(ENUM, "k6_forced.txt")).read() == forced_txt
    # prior k6_signatures.txt cross-check
    prior = {}
    for ln in open(os.path.join(DATA, "inherited", "k6_signatures.txt")):
        p = ln.split()
        assert p[0].startswith("sig=")
        key = tuple(int(x) for x in p[0][5:-1].split(","))
        d = {x.split("=")[0]: x.split("=")[1] for x in p[1:]}
        prior[key] = d
    assert set(prior) == set(by)
    nob = [k for k in prior if prior[k]["status"] == "NO_NEARMISS_BOUND"]
    neq = [k for k in prior if prior[k]["status"] == "NO_NEARMISS_EQUALITY"]
    rea = [k for k in prior if prior[k]["status"] == "REALIZED"]
    assert len(nob) == 26 and len(neq) == 1 and len(rea) == 34
    assert set(nob) | set(neq) == set(forced)
    assert set(rea) == set(nonforced)
    assert neq == [(3, 19, 56)]
    for key, d in prior.items():
        de = R + (2 * K - 2) * key[0] + (K - 3) * key[1] - 4 * key[2]
        assert int(d["defect"]) == de
        assert int(d["rho_max"]) == DMAX - de
        assert int(d["m_p4zero"]) == KP1 + key[0] + key[1] + key[2]
        assert int(d["minV"]) == min(x[6] for x in by[key])
    for key in rea:
        assert (key[0], key[1], key[2]) in [tuple(s) for s in WITNESSES]
        d = prior[key]
        mW, rhoW, _ = WITNESSES[(key[0], key[1], key[2])]
        assert int(d["witness_m"]) == mW and int(d["witness_rho"]) == rhoW
    log("  61 signatures = 27 forced-both + 34 nonforced; prior k6_signatures.txt "
        "(26 NO_NEARMISS_BOUND + 1 NO_NEARMISS_EQUALITY + 34 REALIZED) matches")

    # ---- 3. all_tuples and analyze_k output byte-equality ----
    log("== 3. analyze_k outputs byte-equality ==")
    tuple_lines = []
    tups = {}
    for key in sorted(by):
        a, a3, a4 = key
        ts = sorted(set((a + x[5], x[6], x[7]) for x in by[key]))
        tups[key] = ts
        for g, V, W in ts:
            tuple_lines.append("%d %d %d %d %d %d\n" % (a, a3, a4, g, V, W))
    assert "".join(tuple_lines) == open(os.path.join(ENUM, "k6_all_tuples.txt")).read()
    assert sum(len(v) for v in tups.values()) == 237
    assert open(os.path.join(ENUM, "k6_survD3.txt")).read() == ""
    assert open(os.path.join(ENUM, "k6_cases_full.txt")).read() == ""
    assert open(os.path.join(ENUM, "k6_allowed_full.txt")).read() == ""
    alog = open(os.path.join(PKG, "logs", "analyze_k6.log")).read()
    assert "VALIDATED nsol=12510 signatures=61" in alog
    assert "FORCED 27 NONFORCED 34" in alog
    assert "BOUNDA kills=26 leaves=1" in alog
    assert "D3 kills=1 leaves_sigs=0 cases_p4zero=0 total_cases=0 pmax1_sigs=0" in alog
    assert "SUMMARY_LINE K=6 auxsols=12510 signatures=61" in \
        open(os.path.join(PKG, "logs", "analyze_k6.err")).read()
    log("  k6_all_tuples (237 distinct tuples), empty forced/survivor files and "
        "analyze_k log match independent construction")

    # ---- 4. forced-both reduction: bound A + sharp D3 ----
    log("== 4. forced-both reduction (Lemma 1-2): 27 -> 0 cases ==")
    kills = []
    survivors = []
    for key in forced:
        a, a3, a4 = key
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        ss = by[key]
        assert all(x[1] + x[5] == MAXA for x in ss)  # g = MAXA, loss = 0
        assert all(x[6] >= 1 for x in ss)
        minW = min(x[7] for x in ss)
        nA = K + 2 - a
        cA = comb(nA, 3) if nA >= 3 else 0
        bA = C3TOT - cA + max(0, rmax - 1)
        if minW > bA:
            kills.append((key, de, rmax, minW, bA))
        else:
            survivors.append((key, de, rmax, minW, bA))
    assert len(kills) == 26 and len(survivors) == 1
    assert survivors[0][:2] == ((3, 19, 56), 24)
    assert survivors[0][3] == 55 and survivors[0][4] == 55
    # boundary signature: exact sharp D3 / refined Theorem A bound for rho=0..10
    key = (3, 19, 56)
    a, a3, a4 = key
    de = 24
    rmax = DMAX - de
    assert rmax == 10
    m0 = KP1 + a + a3 + a4
    assert m0 == 85
    Lm4 = 3 * K + 2 * a + a3
    assert rmax // Lm4 == 0  # p4 = 0 only
    ss = by[key]
    assert len(ss) == 56
    assert all((x[5], x[6], x[7], x[8], x[9], x[10]) == (18, 1, 55, 0, 1, 1)
               for x in ss)
    assert all(x[1] + x[5] == 21 for x in ss)
    assert all(x[6] == 1 for x in ss)
    boundary_tab = []
    for rho in range(rmax + 1):
        tau = m0 - rho
        T = 2 * m0 - rho
        b0 = (2 * tau) // 3 + 1
        L = T - 3 * b0
        mup = K - a  # loss = 0
        dd = d3ub(mup, max(0, L))
        d3rhs = C3TOT - comb(mup + 2, 3) + dd - 1  # V = 1
        refbound = C3TOT - comb(8 - a, 3) + max(0, L)
        assert 55 > d3rhs and 55 > refbound
        boundary_tab.append((rho, tau, T, b0, L, dd, d3rhs, refbound))
    assert max(x[6] for x in boundary_tab) == 53
    assert max(x[7] for x in boundary_tab) == 54
    assert open(os.path.join(DATA, "k6_forced_cases_search.txt")).read() == ""
    log("  bound A kills 26; survivor (3,19,56) def=24 rho<=10 minW=55>boundA=55;")
    log("  sharp D3 (exact D3 table) max rhs=53 < 55; refined Theorem A max=54 < 55")
    log("  forced search cases: 0 (vacuous)")

    # ---- 5. nonforced reduction (general-K Lemmas 1-3) ----
    log("== 5. nonforced reduction (Lemmas 1-3): 433 -> 272 cases ==")
    raw_cases = 0
    raw_p4 = defaultdict(int)
    raw_sigs = set()
    d3_cases = 0
    d3_p4 = defaultdict(int)
    d3_sigs = set()
    r_cases = 0
    r_p4 = defaultdict(int)
    r_sigs = set()
    red_cases = []
    red_allowed = {}
    red_cases_bytes_expected = []
    for key in sorted(by):
        if key in forced:
            continue
        a, a3, a4 = key
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        assert pm == 0, (key, pm)
        ts = tups[key]
        for p4 in range(pm + 1):
            rhimax = rmax - p4 * Lm4
            mbase = KP1 + a + a3 + a4 + p4
            for rho in range(rhimax + 1):
                raw_cases += 1
                raw_p4[p4] += 1
                raw_sigs.add(key)
                m = mbase
                tau = m - rho
                T = 2 * m - rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                good1 = []
                good2 = []
                for g, V, W in ts:
                    if V >= 1:
                        mup = K - a - (MAXA - g)
                        if mup < 0:
                            mup = 0
                        Cm = comb(mup + 2, 3)
                        dd = d3ub(mup, max(0, L))
                        ok1 = (V + W <= C3TOT - Cm + dd)
                    else:
                        ok1 = True
                    if ok1:
                        good1.append((g, V, W))
                        A = a + (MAXA - g)
                        if A == 0:
                            e1min = (tau + 1) // 2
                        else:
                            e1min = max(1, K + 1 - A)
                        Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
                        if Rb < 0:
                            Rb = 0
                        if W <= Rb:
                            good2.append((g, V, W))
                if good1:
                    d3_cases += 1
                    d3_p4[p4] += 1
                    d3_sigs.add(key)
                if good2:
                    r_cases += 1
                    r_p4[p4] += 1
                    r_sigs.add(key)
                    red_cases.append((a, a3, a4, de, rho, p4))
                    red_allowed[(a, a3, a4, rho, p4)] = [(g - a, V, W)
                                                         for g, V, W in good2]
                    red_cases_bytes_expected.append(
                        "nonforced %d %d %d %d %d %d %d\n" %
                        (a, a3, a4, de, rho, p4, len(good2)))
    exp_json = dict(
        K=6, d3mode="exact", nsigs=61, nforced=27, nnonforced=34,
        distinct_all_tuples=237,
        raw=dict(sigs=34, cases=433, p4={"0": 433}),
        d3gen=dict(sigs=34, cases=433, p4={"0": 433}),
        range=dict(sigs=28, cases=272, p4={"0": 272}),
        eliminated=dict(cases=161, sigs=6, d3_cases=0, d3_sigs=0,
                        range_cases=161, range_sigs=6))
    saved_json = json.load(open(os.path.join(ENUM, "reduction_summary.json")))
    assert saved_json == exp_json
    assert raw_cases == 433 and len(raw_sigs) == 34
    assert d3_cases == 433 and len(d3_sigs) == 34
    assert r_cases == 272 and len(r_sigs) == 28
    assert raw_p4 == {0: 433} and r_p4 == {0: 272}
    # reduced files written by reduce_nonforced.py
    assert open(os.path.join(ENUM, "k6_nonforced_cases_reduced.txt")).read() == \
        "".join(red_cases_bytes_expected)
    allowed_red_lines = []
    for kk in sorted(red_allowed):
        a, a3, a4, rho, p4 = kk
        for U, V, W in red_allowed[kk]:
            allowed_red_lines.append("%d %d %d %d %d nonforced %d %d %d\n" %
                                     (a, a3, a4, rho, p4, U, V, W))
    assert open(os.path.join(ENUM, "k6_nonforced_allowed_reduced.txt")).read() == \
        "".join(allowed_red_lines)
    # canonical search-ready files
    canon_rows = sorted(red_cases, key=lambda c: (c[0], c[1], c[2], c[5], c[4]))
    case_lines = []
    allow_lines = []
    case_records = []
    for a, a3, a4, de, rho, p4 in canon_rows:
        tl = red_allowed[(a, a3, a4, rho, p4)]
        ming = min(U + a for U, V, W in tl)
        dmax = MAXA - ming
        assert 0 <= dmax <= MAXA
        case_lines.append("nonforced %d %d %d %d %d %d %d %d\n" %
                          (a, a3, a4, de, rho, p4, dmax, len(tl)))
        for U, V, W in tl:
            allow_lines.append("%d %d %d %d %d nonforced %d %d %d\n" %
                               (a, a3, a4, rho, p4, U, V, W))
        case_records.append((a, a3, a4, de, rho, p4, dmax, len(tl)))
    cases_txt = "".join(case_lines)
    allow_txt = "".join(allow_lines)
    assert sha_text(cases_txt) == PIN_NONFORCED_CASES_SHA
    assert sha_text(allow_txt) == PIN_NONFORCED_ALLOWED_SHA
    assert open(os.path.join(DATA, "k6_nonforced_cases.txt")).read() == cases_txt
    assert open(os.path.join(DATA, "k6_nonforced_allowed.txt")).read() == allow_txt
    log("  raw 433/34 -> D3gen 433/34 -> range 272/28 (eliminated 161 cases / 6 sigs)")
    log("  p4=0 only for all raw cases (rmax < Lm4); dmax in {0,1}; allowed nallow=1")
    log("  cases SHA %s / allowed SHA %s" % (PIN_NONFORCED_CASES_SHA,
                                             PIN_NONFORCED_ALLOWED_SHA))

    # ---- 6. exact search verification ----
    log("== 6. exact search over all 272 reduced cases (8 deterministic shards) ==")
    assert len(case_records) == 272
    case_index = {}
    exp_shard_keys = [set() for _ in range(8)]
    for idx, rec in enumerate(case_records):
        key = rec[:6]
        assert key not in case_index
        case_index[key] = idx
        exp_shard_keys[idx % 8].add(key)
    seen_keys = {}
    canon_lines = {}
    total_nodes = 0
    shard_stats = []
    for si in range(8):
        fn = os.path.join(OUT, "nonforced_shards", "shard_%02d_of_8.txt" % si)
        assert sha(fn) == PINS["outputs/nonforced_shards/shard_%02d_of_8.txt" % si]
        nlines = 0
        nodes_s = 0
        with open(fn) as f:
            for lineno, ln in enumerate(f, 1):
                s = ln.rstrip("\n")
                assert not s.endswith(" ") and "CAPPED" not in s
                m = CASE_RE.match(s)
                assert m, (si, lineno, s[:120])
                a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
                D = list(map(int, m.group(11).split(",")))
                key = (a2, a3, a4, de, rho, p4)
                assert key in case_index, (si, key)
                assert case_index[key] % 8 == si, (si, key)
                assert key not in seen_keys, (si, key)
                assert de == R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4
                exp_dmax, exp_nallow = case_records[case_index[key]][6:8]
                assert dmax == exp_dmax, (key, dmax, exp_dmax)
                assert len(D) == K + 1 == 7, (key, len(D))
                assert D[0] == 1 and all(x >= 0 for x in D)
                assert sum(D) == nd, (key, sum(D), nd)
                assert lv == 0 and fd == 0, (key, lv, fd)
                seen_keys[key] = s
                canon_lines[key] = s
                nodes_s += nd
                nlines += 1
        assert nlines == 34, (si, nlines)
        assert set(k for k in seen_keys if case_index[k] % 8 == si) == exp_shard_keys[si]
        shard_stats.append((si, nlines, nodes_s))
        total_nodes += nodes_s
        slog = open(os.path.join(PKG, "logs", "shard_%02d_of_8.stderr" % si)).read()
        assert ("shard %d done: processed=34 skipped=0" % si) in slog
    assert len(seen_keys) == 272
    assert set(seen_keys) == set(case_index)
    assert total_nodes == 621, total_nodes
    canon_txt = "\n".join(canon_lines[rec[:6]] for rec in case_records) + "\n"
    canon_sha = sha_text(canon_txt)
    assert canon_sha == PIN_CANON_OUT_SHA, canon_sha
    log("  8/8 shards complete; 272/272 unique keys; nodes=%d; leaves=0; found=0; capped=0"
        % total_nodes)
    log("  canonical case-order output SHA-256 %s" % canon_sha)
    log("  depth sums: %d" % sum(sum(map(int, canon_lines[rec[:6]].split("D=[")[1].rstrip("]").split(","))) for rec in case_records))
    for si, nl, ns in shard_stats:
        log("    shard %02d: %d cases, %d nodes" % (si, nl, ns))
    # forced shard dir must be empty
    fsd = os.path.join(OUT, "forced_shards")
    assert os.path.isdir(fsd) and os.listdir(fsd) == []
    log("  forced search outputs empty (0 forced cases)")

    # ---- 7. independent witness verification ----
    log("== 7. independent verification of the 34 near-miss witnesses ==")
    assert set(tuple(k[:3]) for k in WITNESSES) == set(nonforced)
    wlines = []
    for sig in sorted(WITNESSES):
        m, rho, Delta = WITNESSES[sig]
        r = evaluate_concentrated_depth4(m, rho, Delta)
        assert (r["alpha2"], r["alpha3"], r["alpha4"]) == sig, sig
        assert r["W0"] < 0, (sig, r["W0"])
        assert r["W"] > 0, (sig, r["W"])
        assert r["p4"] > 0, (sig, r["p4"])
        assert r["K"] == K
        assert r["g"] == r["alpha2"] + r["U"]
        assert (sig[0], sig[1], sig[2], r["g"], r["V"], r["Waux"]) in set(
            (k[0], k[1], k[2], g, V, W)
            for k in tups for (g, V, W) in [(gg, vv, ww) for gg, vv, ww in tups[k]])
        wlines.append(f"WITNESS sig=({sig[0]},{sig[1]},{sig[2]}) m={m} rho={rho} "
                      f"Delta=({','.join(map(str, Delta))}) W0={r['W0']} W={r['W']} "
                      f"p4={r['p4']} d4={r['d4']} L={r['L']}")
    wsha = sha_text("\n".join(wlines) + "\n")
    assert wsha == PIN_WITNESS_SHA, wsha
    log("  34/34 witnesses verified from the definition (reachability, conductor c=4m-rho,")
    log("  primitive set, concentration, Apéry levels, signature, p4>0, W0<0, W>0)")
    log("  witness canonical SHA-256 %s (matches prior K=6 verifier)" % wsha)

    # ---- 8. structural exclusion of the 27 forced-both signatures ----
    log("== 8. structural exclusion (Theorem A/B) of the 27 forced-both signatures ==")
    log("  26 signatures: minW > 56 - C(8-a2,3) + max(0, 34-defect-1) (exact table):")
    for key, de, rmax, minW, bA in sorted(kills):
        log("    sig=(%d,%d,%d) def=%d rho_max=%d minW=%d > bound=%d"
            % (key + (de, rmax, minW, bA)))
    log("  boundary (3,19,56): all 56 SOL force U=18,V=1,o=0,r=1,W=55,q0=1;")
    for row in boundary_tab:
        rho, tau, T, b0, L, dd, d3rhs, refbound = row
        log("    rho=%2d tau=%d T=%d b0=%d L=%2d D3(3,L)=%d D3-rhs=%d ref-bound=%d"
            % row)
    log("  => no near-miss realization for all 27; forced-both reduction leaves 0 cases")

    # ---- 9. controls ----
    log("== 9. positive controls ==")
    # brute regeneration byte-identical
    reals = brute_k6.brute()
    groups = {}
    for rec in reals:
        groups.setdefault(tuple(rec[:5]), []).append(rec)
    brute_txt = []
    for key in sorted(groups):
        brute_txt.append("GRP %d %d %d %d %d %d" % (key + (len(groups[key]),)))
        for rec in sorted(groups[key]):
            a2, a3, a4, rho, p4, m, U, V, Waux, Delta, W0, Wwilf, g = rec
            brute_txt.append("REAL %d %d %d %d %d %d %d %d %d %s" %
                             (a2, a3, a4, rho, p4, m, U, V, Waux,
                              ",".join(map(str, Delta))))
    assert "\n".join(brute_txt) + "\n" == \
        open(os.path.join(CTRL, "brute_k6.txt")).read()
    assert len(reals) == 82 and len(groups) == 20

    def parse_ctrl(fn):
        d = {}
        for ln in open(fn):
            m = CASE_RE.match(ln.rstrip("\n"))
            assert m, (fn, ln)
            a2, a3, a4, de, rho, p4 = map(int, m.groups()[:6])
            key = (a2, a3, a4, rho, p4)
            assert key not in d
            D = list(map(int, m.group(11).split(",")))
            nd = int(m.group(8))
            assert len(D) == 7 and D[0] == 1 and sum(D) == nd
            d[key] = (int(m.group(7)), nd, int(m.group(9)), int(m.group(10)))
        return d

    bnone = parse_ctrl(os.path.join(CTRL, "brute_none_out.txt"))
    btuple = parse_ctrl(os.path.join(CTRL, "brute_tuple_out.txt"))
    for label, got in [("brute_none", bnone), ("brute_tuple", btuple)]:
        assert set(got) == set(groups)
        for key in groups:
            assert got[key][3] == len(groups[key]), (label, key)
    assert sum(v[1] for v in bnone.values()) == 1855
    assert sum(v[2] for v in bnone.values()) == 179
    assert sum(v[3] for v in bnone.values()) == 82
    assert sum(v[1] for v in btuple.values()) == 1362
    assert sum(v[2] for v in btuple.values()) == 82
    assert sum(v[3] for v in btuple.values()) == 82
    brute_deltas = {}
    for key, recs in groups.items():
        brute_deltas[key] = set(tuple(rec[9]) for rec in recs)
    for label in ["brute_none", "brute_tuple"]:
        txt = open(os.path.join(CTRL, label + ".stdout")).read()
        fl = [x for x in txt.splitlines() if x.startswith("FOUND")]
        assert len(fl) == 66
        for l in fl:
            mm = FOUND_RE.match(l)
            assert mm, l
            a2, a3, a4, p4, m, rho = map(int, mm.groups()[:6])
            D = tuple(map(int, mm.group(7).split(",")))
            assert D in brute_deltas[(a2, a3, a4, rho, p4)], (label, l)
    rnone = parse_ctrl(os.path.join(CTRL, "reduced_none_out.txt"))
    assert set(rnone) == set((rec[0], rec[1], rec[2], rec[4], rec[5]) for rec in case_records)
    assert len(rnone) == 272
    assert all(v[2] == 0 and v[3] == 0 for v in rnone.values())
    assert sum(v[1] for v in rnone.values()) == 9120
    # inherited p4zero_all byte-identical rerun
    p4r = open(os.path.join(PKG, "logs", "p4zero_all_rerun.out")).read()
    assert p4r == open(os.path.join(DATA, "inherited", "p4zero_all.out")).read()
    assert "TOTAL cases=433 nodes=148742945 leaves=73233153 found=0" in p4r
    assert p4r.count("found=0") == 35 and p4r.count("SIG ") == 34
    clog = open(os.path.join(PKG, "logs", "controls.log")).read()
    assert "K6_GENERAL_CONTROLS_PASSED" in clog
    log("  brute: 82 realizations / 20 groups; engine NONE 20 cases/1855 nodes/179 leaves/82 found")
    log("  engine tuple-allowed 20 cases/1362 nodes/82 leaves/82 found; printed FOUNDs exact")
    log("  reduced-case NONE control: 272 cases / 9120 nodes / leaves=found=0")
    log("  inherited p4zero_all rerun: 433 cases / 148742945 nodes / 73233153 leaves / found=0")
    log("  byte-identical to prior saved output SHA abb56f3b...")

    # ---- 10. summary / certificate ----
    cert = dict(
        K=6, signature_count=61, forced_both=27, nonforced=34,
        aux_solutions=12510, distinct_tuples=237,
        stream_sha256=PIN_STREAM_SHA,
        signature_list_sha256=PIN_SIGLIST_SHA,
        witness_sha256=PIN_WITNESS_SHA,
        forced_boundA_kills=26, forced_D3_kills=1, forced_cases=0,
        nonforced_raw_cases=433, nonforced_raw_sigs=34,
        nonforced_d3gen_cases=433, nonforced_d3gen_sigs=34,
        nonforced_range_cases=272, nonforced_range_sigs=28,
        nonforced_eliminated_cases=161, nonforced_eliminated_sigs=6,
        search_cases=272, search_nodes=total_nodes, search_leaves=0,
        search_found=0, search_capped=0, shards=8,
        canonical_output_sha256=canon_sha,
        nonforced_cases_sha256=PIN_NONFORCED_CASES_SHA,
        nonforced_allowed_sha256=PIN_NONFORCED_ALLOWED_SHA,
        inherited_p4zero_all_cases=433,
        inherited_p4zero_all_nodes=148742945,
        inherited_p4zero_all_leaves=73233153,
        inherited_p4zero_all_found=0,
        claim="all 61 concentrated depth-4 K=6 signatures admit no W<0 realization; "
              "every concentrated depth-4 K=6 numerical semigroup satisfies W>=0",
    )
    cert_path = os.path.join(OUT, "verify_certificate.json")
    if write_cert:
        with open(cert_path, "w") as f:
            json.dump(cert, f, indent=2, sort_keys=True)
            f.write("\n")
    else:
        assert os.path.exists(cert_path), "verify_certificate.json missing (run --write-cert)"
        saved = json.load(open(cert_path))
        assert saved == cert, (saved, cert)
    log("== SUMMARY ==")
    log("  K6_GENERAL_VERIFY_PASSED: 61 signatures = 27 forced-both (0 reduced cases) + "
        "34 nonforced (433 raw -> 272 reduced cases)")
    log("  exact search: 272/272 cases, nodes=%d, leaves=0, found=0, capped=0" % total_nodes)
    log("  THEOREM: all 61 concentrated depth-4 K=6 signatures admit no W<0 realization")
    return 0


if __name__ == "__main__":
    sys.exit(main())

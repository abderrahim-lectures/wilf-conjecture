#!/usr/bin/env python3
"""D8 independent audit of D3's K8_189 package.

Fresh implementation from the saved read-only inputs and exact definitions:
  * input copies match the recorded SHA-256 pins and the .ultramath originals
    when present; rebuild k8_signatures_all / k8_all_tuples / k8_189_sigs
    from sols_k8.txt (505,407 SOL, exact constraints) and compare bytes;
  * classification: 415 = 191 forced-both + 224 nonforced; target 189 =
    nonforced minus the 35 open list = the 189 witness signatures;
  * general-K Lemmas 1-3 reduction with exact D3 tables: raw 4,963 ->
    D3gen 4,963 -> range 3,968 cases / 171 sigs, p4 raw {0:4843,1:120} ->
    range {0:3932,1:36} (note p4=1 cases are present and have W<0, e.g.
    (1,35,117),rho=0,p4=1: W=-2); independent cases/allowed bytes match
    data/k8_189_cases.txt / k8_189_allowed.txt;
  * CASE8 shard outputs: exact grammar, key in deterministic idx%32 shard,
    unique, def/rho/p4/dmax/m match case row, D length 9, D[0]=1,
    sum(D)=nodes, leaves=found=0, no CAPPED; reports COMPLETE or WALL with
    exact unique/residual/nodes/SHA; canonical SHA in case order;
  * fresh -O2 rebuild of inherited search_k.cpp byte-identical to package
    build/search_k; control logs summary checked.
Writes logs/k8_189_audit.json / .log and prints K8_189_D8_AUDIT_PASSED.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
K8 = os.path.join(REPO, "research", "topheavy-beyond-11", "K8_189")
PRIOR = os.path.join(REPO, ".ultramath", "smxy17cya", "m5")
LOGDIR = os.path.join(PKG, "logs")
WORK = os.path.join(PKG, "work", "k8_audit")
os.makedirs(LOGDIR, exist_ok=True)
os.makedirs(WORK, exist_ok=True)

K = 8
MAXA = 36
R = 300
DMAX = 83
C3TOT = 120

INPUT_SHA = {
    "sols_k8.txt": "a3c8174279895a49d33018b0de0f2b549dfc2ca6c1f41a32c05a4acc62686e2d",
    "k8_nonforced224.txt": "c1fa85002e6da60cd07eb6068f434d6d5cc66e9d28e084617c0f1df0e74486f1",
    "k8_remaining35_valid.txt": "3043a9e911c840ee443769c59e58cd871c67583ba8e88ce7239531e3828a3605",
    "k8_forced191.txt": "3c850a799508aa982e0cf59946cb0c5822b10c1cf24723052b767f2264be8140",
    "k8_witnesses_canonical.txt": "79e71c331ea4c5a7ef9b6711710843a8534751e167c5afe32497497a2e450788",
    "allowed_k8.txt": "00fbd4ab3db8399ca376f259ad5a36a1b8379419a05c4d415b397606eca10cd6",
    "cases_k8.txt": "3e329673f84995fc53cbf6706963713bca160397ca30c0c87b5abf4ee2581c54",
    "k8_open_canonical.txt": "e8c4cf1ff1cf4e69dc9d1fe73a0185d08e592bb153f1298463f5188087951486",
    "k8_trans_valid_all.out": "4da841f2fb8d020b0519b8579b5771e4f1bdba2f5cb5e2103007d67e7fe4dd7d",
}
EXP_CASES_SHA = "d844705f2f684ed16d2bf83dc7fe2f0879a3dda6b62096b8f04181c0acf2f6f5"
EXP_ALLOWED_SHA = "7e8d31ee6fd5db91411b7ec46bb3236bdf19ac8f648e529cd921da0e475ed34f"
EXP_SIGS_SHA = "8d78fe85d242232c23116525000cf5913b05f0c095a9a6ead310c8feb0f63624"
EXP_ALLTUPS_SHA = "44a47e2dde691ca8e2a2eb40ea34aad16db91f453ffdcad9874f007da0350fbf"
EXP_SIGALL_SHA = "33b943d1257f5b2e6a44052044f217945e1a381e4724386164bd85f606de3a16"

CANON_RE = re.compile(
    r"^CASE8 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) "
    r"nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sha_text(t):
    return hashlib.sha256(t.encode()).hexdigest()


def load_d3():
    d3 = {}
    for m in range(1, 6):
        for ln in open(os.path.join(K8, "data", "d3", "d3_m%d_60.txt" % m)):
            a, b, c = map(int, ln.split())
            assert a == m
            d3[(a, b)] = c
    for ln in open(os.path.join(K8, "data", "d3", "d3_m6.txt")):
        a, b, c = map(int, ln.split())
        assert a == 6
        d3[(a, b)] = c
    for ln in open(os.path.join(K8, "data", "d3", "d3_m6_27_60.txt")):
        s = ln.strip()
        if not s:
            continue
        p = s.split()
        d3[(6, int(p[0].split("=")[1]))] = int(p[1].split("=")[1])
    return d3


def d3ub_factory(d3):
    def d3ub(m, L):
        if L <= 0 or m <= 0:
            return 0
        if m > L:
            m = L
        if m <= 6:
            if (m, L) in d3:
                return d3[(m, L)]
            if m <= 4:
                return [0, 1, 4, 10, 20][m]
        return min(comb(m + 2, 3), L)
    return d3ub


def main():
    log = []

    def out(s):
        print(s)
        log.append(s)

    out("== D8 independent audit of K8_189 (D3) ==")
    # inputs
    INP = os.path.join(K8, "data", "inputs")
    for fn, h in INPUT_SHA.items():
        assert sha_file(os.path.join(INP, fn)) == h, fn
    # byte-compare with .ultramath originals when present
    prior_map = {
        "sols_k8.txt": "work/sols_k8.txt",
        "k8_nonforced224.txt": "work/k8_nonforced224.txt",
        "k8_remaining35_valid.txt": "work/_remaining35_valid.txt",
        "k8_witnesses_canonical.txt": "outputs/k8_witnesses_canonical.txt",
        "k8_trans_valid_all.out": "outputs/k8_trans_valid_all.out",
        "allowed_k8.txt": "work/allowed_k8.txt",
        "cases_k8.txt": "work/cases_k8.txt",
    }
    matched_prior = 0
    for fn, rel in prior_map.items():
        p = os.path.join(PRIOR, rel)
        if os.path.exists(p):
            assert open(os.path.join(INP, fn), "rb").read() == open(p, "rb").read(), fn
            matched_prior += 1
    # engine source/binary
    assert open(os.path.join(K8, "src", "inherited", "search_k.cpp"), "rb").read() == \
        open(os.path.join(PRIOR, "work", "search_k.cpp"), "rb").read()
    fresh_bin = os.path.join(WORK, "search_k")
    r = subprocess.run(["g++", "-O2", "-std=c++17", "-o", fresh_bin,
                        os.path.join(K8, "src", "inherited", "search_k.cpp")],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    assert sha_file(fresh_bin) == sha_file(os.path.join(K8, "build", "search_k"))
    out("inputs: 9 pinned hashes OK (%d byte-identical to prior originals); "
        "fresh search_k -O2 build SHA %s == package build" %
        (matched_prior, sha_file(fresh_bin)[:12]))

    # sols parsing
    sols = defaultdict(list)
    nsol = 0
    nsig_stream = 0
    for ln in open(os.path.join(INP, "sols_k8.txt")):
        if ln.startswith("SOL "):
            p = ln.split()
            v = list(map(int, p[1:]))
            assert len(v) == 15 and v[0] == K
            _, a, a3, a4, de, U, V, W, o, rr, q0, z, q, S2, S3 = v
            assert a >= 0 and a + U <= MAXA
            assert U >= 0 and V >= 0 and W >= 0
            assert 0 <= o <= min(U, V) and rr == V - o
            assert a3 == U + rr and a4 == W + q0
            assert de == R + 14 * a + 5 * a3 - 4 * a4 and 0 <= de <= DMAX
            assert S2 == R + 5 * (a + U) - 4 * (V + W) and S2 >= 0
            assert S3 == 9 * (a + rr) - 4 * q0 and S3 >= 0
            assert de == S2 + S3 + 4 * o
            sols[(a, a3, a4)].append((U, V, W, de))
            nsol += 1
        elif ln.startswith("SIG "):
            nsig_stream += 1
        elif ln.strip():
            assert ln.startswith("K=") or ln.startswith("SIG ") or "SOL" in ln[:10], ln[:80]
    assert nsol == 505407 and len(sols) == 415 and nsig_stream == 415
    forced = {s for s, l in sols.items()
              if all(s[0] + U == MAXA and V >= 1 for U, V, W, de in l)}
    nonforced = set(sols) - forced
    assert len(forced) == 191 and len(nonforced) == 224
    saved_forced = {tuple(map(int, l.split()[:3])) for l in open(os.path.join(INP, "k8_forced191.txt")) if l.strip()}
    saved_nonf = {tuple(map(int, l.split()[:3])) for l in open(os.path.join(INP, "k8_nonforced224.txt")) if l.strip()}
    assert saved_forced == forced and saved_nonf == nonforced
    rem35 = {tuple(map(int, l.split())) for l in open(os.path.join(INP, "k8_remaining35_valid.txt")) if l.strip()}
    assert len(rem35) == 35 and rem35 <= nonforced
    witsigs = set()
    for l in open(os.path.join(INP, "k8_witnesses_canonical.txt")):
        if l.strip():
            tok = l.split()
            assert tok[0] == "WITNESS"
            witsigs.add(tuple(map(int, tok[1].strip("()").split(","))))
    assert len(witsigs) == 189 and witsigs == nonforced - rem35
    target = sorted(witsigs)
    # rebuild data files from sols
    sig_lines = []
    tup_lines = []
    for sig in target:
        a, a3, a4 = sig
        de = R + 14 * a + 5 * a3 - 4 * a4
        assert 0 <= de <= DMAX
        lst = sols[sig]
        assert all(x[3] == de for x in lst)
        sig_lines.append("%d %d %d def=%d cnt=%d minW=%d maxW=%d minV=%d maxA2U=%d allA2Umax=%d\n" %
                         (a, a3, a4, de, len(lst), min(W for U, V, W, _ in lst),
                          max(W for U, V, W, _ in lst), min(V for U, V, W, _ in lst),
                          max(a + U for U, V, W, _ in lst),
                          1 if all(a + U == MAXA for U, V, W, _ in lst) else 0))
        for g, V, W in sorted({(a + U, V, W) for U, V, W, _ in lst}):
            tup_lines.append("%d %d %d %d %d %d\n" % (a, a3, a4, g, V, W))
    assert "".join(sig_lines) == open(os.path.join(K8, "data", "k8_signatures_all.txt")).read()
    assert "".join(tup_lines) == open(os.path.join(K8, "data", "k8_all_tuples.txt")).read()
    assert "".join("%d %d %d\n" % s for s in target) == open(os.path.join(K8, "data", "k8_189_sigs.txt")).read()
    assert sha_file(os.path.join(K8, "data", "k8_189_sigs.txt")) == EXP_SIGS_SHA
    assert sha_file(os.path.join(K8, "data", "k8_all_tuples.txt")) == EXP_ALLTUPS_SHA
    assert sha_file(os.path.join(K8, "data", "k8_signatures_all.txt")) == EXP_SIGALL_SHA
    out("sols: 505,407 SOL valid / 415 SIG (191 forced + 224 nonforced); "
        "189 = nonforced - 35 witnesses = 189 witness signatures; 189 sig/tuple files byte-identical")

    # reduction
    d3 = load_d3()
    d3ub = d3ub_factory(d3)
    rows = []
    groups = {}
    p4raw = Counter()
    p4rng = Counter()
    raw = d3g = rng = 0
    for sig in target:
        a, a3, a4 = sig
        de = R + 14 * a + 5 * a3 - 4 * a4
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        ts = sorted({(a + U, V, W) for U, V, W, _ in sols[sig]})
        for p4 in range(pm + 1):
            rhimax = rmax - p4 * Lm4
            if rhimax < 0:
                continue
            mbase = K + 1 + a + a3 + a4 + p4
            for rho in range(rhimax + 1):
                raw += 1
                p4raw[p4] += 1
                tau = mbase - rho
                T = 2 * mbase - rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                good1 = False
                good2 = []
                for g, V, W in ts:
                    if V >= 1:
                        mup = K - a - (MAXA - g)
                        if mup < 0:
                            mup = 0
                        ok1 = V + W <= C3TOT - comb(mup + 2, 3) + d3ub(mup, max(0, L))
                    else:
                        ok1 = True
                    if ok1:
                        good1 = True
                        A = a + (MAXA - g)
                        e1min = (tau + 1) // 2 if A == 0 else max(1, K + 1 - A)
                        Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
                        if Rb < 0:
                            Rb = 0
                        if W <= Rb:
                            good2.append((g - a, V, W))
                if good1:
                    d3g += 1
                if good2:
                    rng += 1
                    p4rng[p4] += 1
                    rows.append((a, a3, a4, de, rho, p4, len(good2)))
                    groups[(a, a3, a4, rho, p4)] = good2
    assert raw == 4963 and d3g == 4963 and rng == 3968, (raw, d3g, rng)
    assert dict(p4raw) == {0: 4843, 1: 120}, p4raw
    assert dict(p4rng) == {0: 3932, 1: 36}, p4rng
    assert len({(r[0], r[1], r[2]) for r in rows}) == 171
    # check all reduced rows have W<0
    for a, a3, a4, de, rho, p4, na in rows:
        W = de - 84 + rho + p4 * (24 + 2 * a + a3)
        assert W < 0, (a, a3, a4, rho, p4, W)
    rows.sort(key=lambda r: (r[0], r[1], r[2], r[4], r[5]))
    cases_lines = []
    allowed_lines = []
    for a, a3, a4, de, rho, p4, na in rows:
        grp = groups[(a, a3, a4, rho, p4)]
        ming = min(a + U for U, V, W in grp)
        dmax = MAXA - ming
        cases_lines.append("nonforced %d %d %d %d %d %d %d %d\n" %
                           (a, a3, a4, de, rho, p4, dmax, na))
        for U, V, W in sorted(grp, key=lambda t: (a + t[0], t[1], t[2])):
            allowed_lines.append("%d %d %d %d %d nonforced %d %d %d\n" %
                                 (a, a3, a4, rho, p4, U, V, W))
    cbytes = "".join(cases_lines)
    abytes = "".join(allowed_lines)
    assert cbytes == open(os.path.join(K8, "data", "k8_189_cases.txt")).read()
    assert abytes == open(os.path.join(K8, "data", "k8_189_allowed.txt")).read()
    assert sha_text(cbytes) == EXP_CASES_SHA
    assert sha_text(abytes) == EXP_ALLOWED_SHA
    out("reduction: raw %d -> D3gen %d -> range %d / 171 sigs; p4 raw %s -> range %s; "
        "all W<0; cases/allowed byte-identical (SHA %s / %s)" %
        (raw, d3g, rng, dict(sorted(p4raw.items())), dict(sorted(p4rng.items())),
         EXP_CASES_SHA[:8], EXP_ALLOWED_SHA[:8]))

    # output audit
    rows_keys = []
    case_info = {}
    for a, a3, a4, de, rho, p4, na in rows:
        key = (a, a3, a4, de, rho, p4)
        rows_keys.append(key)
        case_info[key] = dict(a=a, a3=a3, a4=a4, de=de, rho=rho, p4=p4,
                              dmax=MAXA - min(a + U for U, V, W in groups[(a, a3, a4, rho, p4)]),
                              nallow=na, m=K + 1 + a + a3 + a4 + p4)
    NS = 32
    exp_by_shard = [set() for _ in range(NS)]
    for idx, key in enumerate(rows_keys):
        exp_by_shard[idx % NS].add(key)
    seen = {}
    raw_by_key = {}
    total_nodes = total_leaves = total_found = total_capped = 0
    shard_stats = []
    for si in range(NS):
        fn = os.path.join(K8, "outputs", "shard_%02d_of_%d.txt" % (si, NS))
        done = nodes_s = capped_s = 0
        sha_s = None
        if os.path.exists(fn):
            data = open(fn, "rb").read()
            assert not data or data.endswith(b"\n")
            sha_s = hashlib.sha256(data).hexdigest()
            for lineno, rawln in enumerate(data.decode().splitlines(), 1):
                if not rawln.strip():
                    continue
                m = CANON_RE.match(rawln)
                assert m, (fn, lineno, rawln[:120])
                a, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
                D = list(map(int, m.group(11).split(",")))
                key = (a, a3, a4, de, rho, p4)
                assert key in case_info, ("foreign", key)
                assert key in exp_by_shard[si], ("wrong shard", key, si)
                assert key not in seen, ("duplicate", key)
                ci = case_info[key]
                assert (dmax, K + 1 + a + a3 + a4 + p4) == (ci["dmax"], ci["m"]), (key, dmax)
                assert len(D) == 9 and D[0] == 1 and all(x >= 0 for x in D) and sum(D) == nodes
                assert nodes >= 1
                assert leaves == 0 and found == 0, ("nonzero", key, leaves, found)
                seen[key] = si
                raw_by_key[key] = rawln
                total_nodes += nodes
                total_leaves += leaves
                total_found += found
                nodes_s += nodes
                done += 1
        shard_stats.append(dict(shard=si, expected=len(exp_by_shard[si]), done=done,
                                residual=len(exp_by_shard[si]) - done, nodes=nodes_s,
                                sha256=sha_s))
    n_done = len(seen)
    complete = (n_done == len(rows_keys) and total_leaves == 0 and total_found == 0)
    h = hashlib.sha256()
    for key in rows_keys:
        if key in raw_by_key:
            h.update((raw_by_key[key] + "\n").encode())
    canon = h.hexdigest()
    out("outputs: unique=%d/%d residual=%d nodes=%d leaves=%d found=%d capped=%d canonical_sha=%s %s" %
        (n_done, len(rows_keys), len(rows_keys) - n_done, total_nodes, total_leaves,
         total_found, total_capped, canon, "COMPLETE" if complete else "WALL"))
    # controls log summary
    clog = open(os.path.join(K8, "logs", "controls.log")).read()
    assert "[A] reproduced 11/11" in clog and "[B] K=3,4 brute pruning cross-check passed: 84" in clog
    assert "[C] K=8 direct brute cross-check passed: 123123 Delta sets, 8" in clog
    assert "ALL CONTROLS PASSED" in clog
    out("controls log: [A] 11/11 sample exact; [B] 84 K=3,4 cross-check; [C] 123,123 K=8 Delta sets, 8 positive groups -> PASSED")
    out("K8_189_D8_AUDIT_PASSED")
    res = dict(inputs_sha=INPUT_SHA, nsol=nsol, signatures_total=415,
               forced=191, nonforced=224, target189=189, raw=raw, d3gen=d3g,
               range_cases=rng, range_sigs=171,
               p4_raw={str(k): v for k, v in sorted(p4raw.items())},
               p4_range={str(k): v for k, v in sorted(p4rng.items())},
               cases_sha=EXP_CASES_SHA, allowed_sha=EXP_ALLOWED_SHA,
               search_cases=len(rows_keys), unique_completed=n_done,
               residual=len(rows_keys) - n_done, nodes=total_nodes,
               leaves=total_leaves, found=total_found, capped=total_capped,
               complete=complete, canonical_sha=canon,
               shards_detail=shard_stats,
               status="K8_189_D8_AUDIT_PASSED")
    with open(os.path.join(LOGDIR, "k8_189_audit.json"), "w") as f:
        json.dump(res, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(LOGDIR, "k8_189_audit.log"), "w") as f:
        f.write("\n".join(log) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

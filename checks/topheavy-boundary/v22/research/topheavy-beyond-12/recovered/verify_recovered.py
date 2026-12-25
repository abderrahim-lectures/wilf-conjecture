#!/usr/bin/env python3
"""Exact verifier for the recovered top-heavy-beyond-12 member packages that
were still under .ultramath/smy1s4cae/ when chat-8741f93400 ended.

It re-checks, with exact Python integers and SHA-256 only:
  m2  direct Kunz cells q=7,8,9 m=39: row meta/shard hashes, verify_rows logs,
      complete search logs for q=7 and q=8, and the exact q=9 partial wall;
  m1  (7,43): runs its saved-only verifier (sources, 14,104,928-row list,
      283-shard partition, journal/macro wall state);
  m3  (5,39): exact reduction file hashes/counts, chunk manifests, and the
      exact completed-chunk search wall (current state, superseding the stale
      saved summary);
  m10 (10,38): row meta file hash, all 390 shard file size/hash pins,
      verify_rows_all390 log, and the exact 223/390 search wall;
  m8  K=12 forced-both updated outputs: exact key/shard grammar, zero
      leaves/found/capped, counts/nodes and canonical case-order SHA.

No floating point is used. Large data files are read in place from
.ultramath/smy1s4cae/ (never modified).
"""
import argparse, glob, gzip, hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
OLD = os.path.join(REPO, ".ultramath", "smy1s4cae")


def die(msg):
    raise SystemExit("VERIFY_RECOVERED_FAILED: " + msg)


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def check_sha(p, exp, label=None):
    got = sha256_file(p)
    if got != exp:
        die(f"sha mismatch {label or p}: {got} != {exp}")


def parse_meta(path):
    lines = open(path).read().splitlines()
    hdr = lines[0].split()
    q = int(hdr[0].split("=")[1]); m = int(hdr[1].split("=")[1])
    minL = int(hdr[2].split("=")[1])
    kv = {}
    for ln in lines[1:7]:
        k, v = ln.split("=", 1); kv[k] = v
    for k in ("rows", "bytes", "shards", "chunk", "last_shard_rows"):
        kv[k] = int(kv[k])
    per = {}
    for ln in lines[7:]:
        name, sz, nr, h = ln.split()
        per[name] = (int(sz), int(nr), h)
    if len(per) != kv["shards"]:
        die(f"meta shard entries {path}")
    return q, m, minL, kv, per, sha256_file(path)


DONE_RE = re.compile(r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=(\S+)$")


def parse_done(p, q, exp_rows):
    raw = open(p, "rb").read()
    txt = raw.decode().strip().splitlines()
    if len(txt) != 1:
        die(f"bad DONE file {p}")
    m = DONE_RE.match(txt[0])
    if not m:
        die(f"malformed DONE {p}: {txt[0][:80]}")
    qq, rows, nodes, leaves, valid, found, tok = m.groups()
    if int(qq) != q or int(rows) != exp_rows or leaves != "0" or valid != "0" or found != "0":
        die(f"bad DONE content {p}: {txt[0]}")
    return raw, int(rows), int(nodes)


def verify_m2(do_hash=True):
    base = os.path.join(OLD, "m2")
    # source / binary pins from m2/scripts/dk.py
    bins = {
        "fast_search": "72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb",
        "gen_rows": "64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba",
        "gen_rows_stream": "e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8",
        "fast_search_noblev": "e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894",
        "verify_rows": "ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc",
        "compare_multiset": "97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc",
    }
    srcs = {
        "gen_rows.cpp": "8fda92d61cf9738e4650836f102f69d32a41e051df7760202fa465b33d1d8378",
        "gen_rows_stream.cpp": "bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a",
        "fast_search.cpp": "3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a",
        "fast_search_noblev.cpp": "773a0506c02f6633e5a10d29e2faff2aa6ba6b8796d6e0044570f49976129143",
        "verify_rows.cpp": "28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b",
        "compare_multiset.cpp": "1356e5f8af4904431c1718ef4dfaba151d5bb2c2f7e2abed6c09b57ea38dacb4",
    }
    for k, h in bins.items(): check_sha(os.path.join(base, "bin", k), h, "m2 bin " + k)
    for k, h in srcs.items(): check_sha(os.path.join(base, "src", k), h, "m2 src " + k)

    pins = {
        7: dict(meta_sha="df6d4b9949ce47c2f50a846eafe139fb5f5b8732026367aaec14404d63cd60b0",
                rows=4361364, nodes=2123649935, shards=9,
                canon="343791616a040e67f8c68ff111438a9805d18e229dae7cb05fef48a0f3987c7b",
                norm="e61933226da3fc01ad9847eb11cbb1c2133bd2854a011549ac4a6508a81c7871",
                man="0a580267cbad03a75028d2e6636ea02c17ce422cf988ae9fa28fd9743f8452da"),
        8: dict(meta_sha="e20c4baf52cbe8abea9ac9cf77b386946722f884373272c9352a188aeb606819",
                rows=18686322, nodes=6235129936, shards=38,
                canon="11312ac85d5943404d3a5119a791d5505b86423fb6c69ef1adbb08d8116ca453",
                norm="2bd53fe667d6ba01c0ea39ab95acfbaed762c8686ba7e7b8c09738140aa547e5",
                man="017083eaa7250baeeea4f5731362764e47f7a7d4a7d27d096384e0b8c6a72dc4"),
        9: dict(meta_sha="02c8ea2afb81b6820a4b698e083e434b12fd06a22e26f3435b0c44307b68a3f8",
                rows=77300080, shards=155,
                prefix_shards=68, prefix_rows=34000000, prefix_nodes=4191919112,
                prefix_canon="5b8af2a0e078248e06f41cd92a93e038eb90ae7bd643c7f9ed69c44314564c9b",
                prefix_norm="52fa8fd35e72ba3b5614518f3052fba95cb9f86c050d6b446cb262bf143b5a1b",
                prefix_man="a705ce9d9f961e308ba95b7b762dac92da40bb8e47a9d3c10d0569afb39051a2",
                prefix_rows_sha="b9bd3c69cf363c9a6a45549e66e20a89ce568180aad2255d1776def54c24a673",
                extra_shard=69, extra_rows=500000, extra_nodes=62714495),
    }
    for q in (7, 8, 9):
        d = os.path.join(base, "work", f"q{q}")
        qq, m, minL, kv, per, meta_sha = parse_meta(os.path.join(d, "meta.txt"))
        if (qq, m, minL) != (q, 39, 3 * q) or kv["shards"] != pins[q]["shards"] or kv["rows"] != pins[q]["rows"]:
            die(f"m2 q{q} meta header")
        if meta_sha != pins[q]["meta_sha"]:
            die(f"m2 q{q} meta sha {meta_sha}")
        if do_hash:
            g = hashlib.sha256(); nrows = nbytes = 0
            for i in range(kv["shards"]):
                name = f"s_{i:04d}.txt"; p = os.path.join(d, "shards", name)
                sz, nr, h = per[name]
                b = open(p, "rb").read()
                if len(b) != sz or b.count(b"\n") != nr or hashlib.sha256(b).hexdigest() != h:
                    die(f"m2 q{q} shard {name} hash/size/rows")
                g.update(b); nbytes += len(b); nrows += nr
            if nrows != kv["rows"] or nbytes != kv["bytes"] or g.hexdigest() != kv["sha256"]:
                die(f"m2 q{q} global row sha/count")
        vr = open(os.path.join(d, "logs", "verify_rows_all.log")).read().strip().splitlines()
        want_vr = f"VERIFY_ROWS_ALL_PASS q={q} rows={pins[q]['rows']} shards={pins[q]['shards']}"
        if len(vr) != pins[q]["shards"] + 1 or vr[-1] != want_vr:
            die(f"m2 q{q} verify_rows log")
        if q in (7, 8):
            tot_rows = tot_nodes = 0; canon = hashlib.sha256(); norm = hashlib.sha256(); man = []
            for i in range(kv["shards"]):
                p = os.path.join(d, "logs", f"s_{i:04d}.out")
                raw, rows, nodes = parse_done(p, q, per[f"s_{i:04d}.txt"][1])
                tot_rows += rows; tot_nodes += nodes; canon.update(raw)
                norm.update(f"DONE q={q} rows={rows} nodes={nodes} leaves=0 valid=0 found=0\n".encode())
                man.append(f"{hashlib.sha256(raw).hexdigest()}  s_{i:04d}.out\n")
            P = pins[q]
            if tot_rows != P["rows"] or tot_nodes != P["nodes"]:
                die(f"m2 q{q} totals rows={tot_rows} nodes={tot_nodes}")
            if canon.hexdigest() != P["canon"] or norm.hexdigest() != P["norm"] or \
               hashlib.sha256("".join(man).encode()).hexdigest() != P["man"]:
                die(f"m2 q{q} log hashes")
            print(f"M2 q={q} m=39 COMPLETE-EXCLUDED rows={tot_rows} nodes={tot_nodes} shards={kv['shards']} leaves=valid=found=0 meta_sha={meta_sha}")
        else:
            P = pins[9]; K = P["prefix_shards"]
            tot_rows = tot_nodes = 0; canon = hashlib.sha256(); norm = hashlib.sha256(); man = []
            rows_sha = hashlib.sha256()
            for i in range(K):
                p = os.path.join(d, "logs", f"s_{i:04d}.out")
                raw, rows, nodes = parse_done(p, q, 500000)
                tot_rows += rows; tot_nodes += nodes; canon.update(raw)
                norm.update(f"DONE q={q} rows={rows} nodes={nodes} leaves=0 valid=0 found=0\n".encode())
                man.append(f"{hashlib.sha256(raw).hexdigest()}  s_{i:04d}.out\n")
                if do_hash:
                    rows_sha.update(open(os.path.join(d, "shards", f"s_{i:04d}.txt"), "rb").read())
            if tot_rows != P["prefix_rows"] or tot_nodes != P["prefix_nodes"]:
                die(f"m2 q9 prefix totals rows={tot_rows} nodes={tot_nodes}")
            if canon.hexdigest() != P["prefix_canon"] or norm.hexdigest() != P["prefix_norm"] or \
               hashlib.sha256("".join(man).encode()).hexdigest() != P["prefix_man"]:
                die("m2 q9 prefix hashes")
            if do_hash and rows_sha.hexdigest() != P["prefix_rows_sha"]:
                die("m2 q9 prefix rows sha")
            p69 = os.path.join(d, "logs", f"s_{P['extra_shard']:04d}.out")
            raw69, rows69, nodes69 = parse_done(p69, q, P["extra_rows"])
            if rows69 != P["extra_rows"] or nodes69 != P["extra_nodes"]:
                die("m2 q9 extra shard 69 content")
            rs = rows_sha.hexdigest() if do_hash else "skipped(--no-hash-rows)"
            print(f"M2 q=9 m=39 PARTIAL-WALL prefix_shards={K}/155 rows={tot_rows} nodes={tot_nodes} "
                  f"residual_rows={P['rows']-tot_rows} prefix_canon={canon.hexdigest()} rows_sha={rs} "
                  f"extra_shard69_rows={rows69} extra_nodes={nodes69}")


def verify_m1():
    base = os.path.join(OLD, "m1", "D7_q7_L43")
    vlog = os.path.join(base, "logs", "verify_rows.out")
    rlog = os.path.join(base, "logs", "check_rep_bound.out")
    if open(vlog).read().strip() != "VERIFY_ROWS PASS q=7 rows=14104928":
        die("m1 verify_rows.out")
    if open(rlog).read().strip() != "REP_BOUND PASS q=7 rows=14104928 max_slots=10 max_occ=7 max_bound=19448 arg_m=76 arg_rho=53":
        die("m1 check_rep_bound.out")
    p = subprocess.run([sys.executable, os.path.join(base, "scripts", "verify_all.py"),
                        "--saved-only", "--skip-controls"], capture_output=True, text=True)
    if p.returncode != 0:
        die("m1 verify_all failed: " + (p.stdout + p.stderr)[-1500:])
    want = ("[verify] WALL complete=False shards=109/283 rows=5469000/14104928 residual_rows=8635928 "
            "nodes=7641181126 leaves=0 valid=0 found=0 "
            "state_rows_sha256=448368aac934c5767802fd071f636f3b6f83ea40b0a6a1f8c12eea291592f679 "
            "completed_shards_log_sha256=38211368bd0ea2fa76c10dfaf680cef1cd0a4c316d2c71817cd222b8b44d3051")
    if want not in p.stdout or "VERIFY_ALL_PASSED WALL" not in p.stdout:
        die("m1 wall line mismatch: " + p.stdout[-1500:])
    absent = not (os.path.exists(os.path.join(base, "logs", "controls_q7_mle15_unpruned.out")) and
                  os.path.exists(os.path.join(base, "logs", "controls_q7_mle15_pruned.out")))
    print("M1 (7,43) PARTIAL-WALL shards=109/283 rows=5469000/14104928 residual_rows=8635928 "
          "nodes=7641181126 state_rows_sha256=448368aac934c5767802fd071f636f3b6f83ea40b0a6a1f8c12eea291592f679 "
          "completed_shards_log_sha256=38211368bd0ea2fa76c10dfaf680cef1cd0a4c316d2c71817cd222b8b44d3051 "
          f"saved_control_logs_absent={absent}")


def verify_m3(do_hash=True):
    base = os.path.join(OLD, "m3", "D5_q5_L39", "cells", "q5_L39")
    full = os.path.join(base, "sigs_q5_L39.txt")
    pins = [
        ("sigs_q5_L39.txt", "7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75", 17931541),
        ("sigs_q5_L39_lp_surv.txt", "4050c7da105c06e0a65c8b66215dc6a2b9107048e84913876e3b7aba73495c88", 71262),
        ("sharp_feasible_q5_L39.txt", "e79d09a038b6ea920a7d70927de6c50113ef7799841cd00fe92687decec07c93", 48024),
        ("width_feasible_q5_L39.txt", "f3092cae0a27e5785c7a23f34bcd99381bb7048b7da433c553422ae96319bcbe", 39212),
        ("width_fail_q5_L39.txt", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", 0),
    ]
    for name, h, nlines in pins:
        p = os.path.join(base, name)
        if do_hash:
            check_sha(p, h, "m3 " + name)
        if nlines:
            n = sum(1 for _ in open(p, "rb"))
            if n != nlines:
                die(f"m3 {name} lines {n} != {nlines}")
    for name, h in [("farkas_q5_L39.jsonl.gz", "15f3d0f08bf85b89d9d81343b63356fb81580507505868cbb6773fd708b7152d"),
                    ("survkeys_q5_L39.jsonl", "2ba52f25f50fd6776f4690de3501f8ebd8a70013158e05750968ad7a67abb5fc")]:
        if do_hash:
            check_sha(os.path.join(base, name), h, "m3 " + name)
    # sharp and width chunk manifests
    for ln in open(os.path.join(base, "sharp_chunks", "chunks_manifest.txt")):
        tok = ln.split(); vals = dict(x.split("=") for x in tok[1:])
        p = os.path.join(base, "sharp_chunks", f"chunk_{int(tok[0]):02d}.txt")
        if do_hash:
            check_sha(p, vals["sha256"], f"m3 sharp_chunks/{tok[0]}")
        if sum(1 for _ in open(p, "rb")) != int(vals["rows"]):
            die(f"m3 sharp_chunks/{tok[0]} rows")
    wcert = wfeas = wrows = 0
    for ln in open(os.path.join(base, "width_chunks", "chunks_manifest.txt")):
        tok = ln.split(); vals = dict(x.split("=") for x in tok[1:])
        tag = tok[0]; p = os.path.join(base, "width_chunks", tag, "sharp_feasible_q5_L39.txt")
        if do_hash:
            check_sha(p, vals["sha256"], f"m3 width_chunks/{tag}/sharp_feasible")
        if sum(1 for _ in open(p, "rb")) != int(vals["rows"]):
            die(f"m3 width_chunks/{tag} rows")
        import json as _json
        summ = _json.load(open(os.path.join(base, "width_chunks", tag, "width_lp_summary.json")))["q5_L39"]
        if summ["failed"] != 0 or summ["rows"] != int(vals["rows"]):
            die(f"m3 width_chunks/{tag} summary")
        wcert += summ["certified"]; wfeas += summ["feasible"]; wrows += summ["rows"]
    if (wrows, wcert, wfeas) != (48024, 8812, 39212):
        die(f"m3 width totals {(wrows, wcert, wfeas)}")
    # search chunks: exact completed chunk state
    ch = os.path.join(base, "search_chunks")
    man = {}
    for ln in open(os.path.join(ch, "chunks_manifest.txt")):
        tok = ln.split(); i = int(tok[0]); vals = dict(x.split("=") for x in tok[1:])
        man[i] = (int(vals["start"]), int(vals["end"]), int(vals["rows"]), vals["sha256"])
    if len(man) != 26372 or sum(v[2] for v in man.values()) != 39212:
        die("m3 chunk manifest size")
    if do_hash:
        for i, (st, en, nr, h) in man.items():
            if sha256_file(os.path.join(ch, f"chunk_{i:04d}.txt")) != h:
                die(f"m3 chunk txt sha {i}")
    row_re = re.compile(r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$")
    done_re = re.compile(r"^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$")
    canon = hashlib.sha256(); comp = rows = nodes = 0; res_chunks = res_rows = 0
    for i in range(len(man)):
        st, en, nr, h = man[i]
        p = os.path.join(ch, f"chunk_{i:04d}.out")
        txt = open(p).read() if os.path.exists(p) else ""
        if not any(l.strip().startswith("DONE ") for l in txt.splitlines()):
            res_chunks += 1; res_rows += nr; continue
        seen = cn = cl = cv = cf = 0; done = None
        for line in txt.splitlines():
            line = line.strip()
            m = row_re.match(line)
            if m:
                if int(m.group(1)) != seen: die(f"m3 chunk row index {i}")
                seen += 1
                nn, ll, vv, ff = map(int, m.group(2, 3, 4, 5))
                cn += nn; cl += ll; cv += vv; cf += ff
                canon.update(f"{st + seen - 1} {nn} {ll} {vv} {ff}\n".encode())
                continue
            d = done_re.match(line)
            if d:
                done = tuple(map(int, d.groups()[:5]))
        if seen != nr or done != (nr, cn, cl, cv, cf) or cl or cv or cf:
            die(f"m3 chunk {i} totals")
        comp += 1; rows += nr; nodes += cn
    if (comp, rows, nodes, res_chunks, res_rows) != (629, 13469, 6505200560, 25743, 25743):
        die(f"m3 search wall totals {(comp, rows, nodes, res_chunks, res_rows)}")
    if canon.hexdigest() != "214b2db535b08146f2cabc1811fa0f697b19cf44319563cd475d38ecf717682a":
        die(f"m3 canonical partial sha {canon.hexdigest()}")
    print(f"M3 (5,39) PARTIAL-WALL completed_chunks={comp}/26372 rows={rows}/39212 nodes={nodes} "
          f"residual_chunks={res_chunks} residual_rows={res_rows} canonical_partial_sha256={canon.hexdigest()}")


def verify_m10(do_hash=True):
    base = os.path.join(OLD, "m10", "D1_q10_m38")
    d = os.path.join(base, "work", "m38")
    meta = os.path.join(d, "rows_q10_m38.meta.txt")
    if sha256_file(meta) != "850e2a364e9838fbee7ddda7864e4db9746d2e37366d8dc9bdf5df7b2913f238":
        die("m10 meta sha")
    lines = open(meta).read().splitlines()
    hdr = lines[0].split(); kv = dict(ln.split("=", 1) for ln in lines[1:7])
    if hdr != ["q=10", "m=38", "minL=30"] or int(kv["rows"]) != 194586675 or int(kv["shards"]) != 390 \
       or kv["sha256"] != "7fe73ed5df4d1dcbbe59ef9bd0cea48bd3f23883f4e5e72cd1ddf745b8c07e0a":
        die("m10 meta content")
    if do_hash:
        g = hashlib.sha256(); nrows = nbytes = 0
        for ln in lines[7:]:
            name, sz, nr, h = ln.split(); p = os.path.join(d, "shards_rows_q10_m38", name)
            b = open(p, "rb").read()
            if len(b) != int(sz) or b.count(b"\n") != int(nr) or hashlib.sha256(b).hexdigest() != h:
                die(f"m10 shard {name}")
            g.update(b); nrows += int(nr); nbytes += len(b)
        if nrows != 194586675 or nbytes != 12024625470 or g.hexdigest() != kv["sha256"]:
            die("m10 global row hash/count")
    vr = open(os.path.join(base, "logs", "verify_rows_all390.log")).read().strip().splitlines()
    if len(vr) != 391 or vr[-1] != "VERIFY_ROWS_ALL_PASS q=10 shards=390 rows=194586675":
        die("m10 verify_rows log")
    logdir = os.path.join(d, "logs_rows_q10_m38")
    K = 0
    while os.path.exists(os.path.join(logdir, f"s_{K:04d}.out")): K += 1
    if K != 223: die(f"m10 prefix K={K}")
    tot_rows = tot_nodes = 0; canon = hashlib.sha256(); man = []
    for i in range(K):
        p = os.path.join(logdir, f"s_{i:04d}.out")
        raw, rows, nodes = parse_done(p, 10, 500000)
        tot_rows += rows; tot_nodes += nodes; canon.update(raw)
        man.append(f"{hashlib.sha256(raw).hexdigest()}  s_{i:04d}.out\n")
    if tot_rows != 111500000 or tot_nodes != 11448121728:
        die(f"m10 wall totals {tot_rows} {tot_nodes}")
    if canon.hexdigest() != "d8e344130555a495369a73c6e4d323f2fa44fdb87e9e81da2670b5b9a0e347ba":
        die("m10 canonical log sha")
    man_sha = hashlib.sha256("".join(man).encode()).hexdigest()
    if man_sha != "ea041b33cc6879d8537cbb618570aa7af2125807bef58b80e9e1ca891628c8ec":
        die("m10 manifest sha")
    extra = sorted(p for p in glob.glob(os.path.join(logdir, "s_*.out"))
                   if int(os.path.basename(p)[2:6]) >= K)
    if extra:
        die("m10 extra nonprefix logs")
    print(f"M10 (10,38) PARTIAL-WALL prefix_shards={K}/390 rows={tot_rows}/194586675 nodes={tot_nodes} "
          f"residual_shards={390-K} residual_rows={194586675-tot_rows} canonical_log_sha={canon.hexdigest()} "
          f"log_manifest_sha={man_sha}")


def verify_m8():
    base = os.path.join(OLD, "m8", "K12_forced")
    # source/binary/data pins from m8 verifier
    pins = {
        "scripts/search_k12_gen.cpp": "34734fa13b5f88e431fc68b7882f373e43b73f34cf6e0e30200b96c89c0f8c1c",
        "bin/search_k12_gen": "0a9764b4771850dfb3fe03e3ac3f062fe6a03b96c61ee103b6622396cc2adbc1",
        "data/k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
        "data/k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
        "data/k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
        "data/k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
        "data/k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
        "data/k12_forced_cases_search.txt": "3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18",
    }
    for rel, h in pins.items(): check_sha(os.path.join(base, rel), h, "m8 " + rel)
    rows = [ln.split() for ln in open(os.path.join(base, "data/k12_forced_cases_search.txt")) if ln.strip()]
    if len(rows) != 116858: die("m8 case count")
    keys = [tuple(map(int, q[1:7])) for q in rows]
    exp = [0] * 48
    key_idx = {k: i for i, k in enumerate(keys)}
    for i in range(len(keys)): exp[i % 48] += 1
    PAT = re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
    seen = {}; saved = {}; total_nodes = 0; bad = []
    for si in range(48):
        fn = os.path.join(base, "outputs/shards", f"shard_{si:02d}_of_48.txt")
        nodes_s = 0; n = 0
        for ln in open(fn):
            s = ln.rstrip("\n")
            if not s: continue
            m = PAT.match(s)
            if not m: bad.append(("parse", si, s[:60])); continue
            key = tuple(map(int, m.groups()[:6]))
            dmax = int(m.group(7)); nd = int(m.group(8)); lv = int(m.group(9)); fd = int(m.group(10))
            tail = m.group(12)
            if dmax != 0 or lv or fd or "CAPPED" in tail: bad.append(("bad-line", si, key))
            if key in seen: bad.append(("dup", key))
            seen[key] = si; saved[key] = s; nodes_s += nd; n += 1
            if key not in key_idx or key_idx[key] % 48 != si: bad.append(("foreign/shard", key, si))
        if n > exp[si]: bad.append(("shard-over", si, n, exp[si]))
        total_nodes += nodes_s
    if bad: die(f"m8 output errors {bad[:3]}")
    if len(seen) != 106675 or total_nodes != 75898331:
        die(f"m8 totals {len(seen)} {total_nodes}")
    h = hashlib.sha256()
    for key in keys:
        if key in saved: h.update((saved[key] + "\n").encode())
    if h.hexdigest() != "8f200f7717421ec27ba9b278958d61b299e1c5b40464b0ddb36c7054a3b6471a":
        die(f"m8 canonical sha {h.hexdigest()}")
    print(f"M8 K12-FORCED PARTIAL-WALL unique_completed={len(seen)}/116858 residual={116858-len(seen)} "
          f"nodes={total_nodes} leaves=0 found=0 capped=0 canonical_case_order_sha256={h.hexdigest()}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-hash-rows", action="store_true", help="skip hashing multi-GB row shards")
    args = ap.parse_args()
    verify_m2(do_hash=not args.no_hash_rows)
    verify_m1()
    verify_m3(do_hash=not args.no_hash_rows)
    verify_m10(do_hash=not args.no_hash_rows)
    verify_m8()
    print("VERIFY_RECOVERED_PASSED")


if __name__ == "__main__":
    main()

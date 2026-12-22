#!/usr/bin/env python3
"""Independent exact verifier for the (q=7, |L|=41) exclusion certificate.

Direction D4 (swarm smxyij5i2 member m4), package research/topheavy-beyond-6/D4.

It performs, with exact integer arithmetic and fresh compilation from the
certified sources:
  1. SHA-256 audit of all inherited sources against the accepted packages
     (enum_m7, indep_enum_m7, indep_enum_fast, verify_rows, indep_search,
     and m1 search_v7) and an exact patch audit proving that search_pruned.cpp
     differs from the accepted m1 search_v7.cpp only in the OpenMP parallel
     loop / ROW-output suppression (the DFS itself is byte-identical).
  2. Re-enumeration of all (7,41) necessary-condition rows with enum_m7 and
     indep_enum_fast (and with indep_enum_m7 in --deep mode): byte-identical
     to list/sigs_q7_L41.txt (6,795,906 rows, SHA-256 c19ddf44...).
  3. Third exact row verifier verify_rows on every row of the list.
  4. Exact aggregate audit of all 136 deterministic 50,000-row shard search
     logs: rows=6,795,906, nodes=3,587,827,937, leaves=valid=found=0.
  5. Re-execution of selected shards (or all shards in --full mode) from the
     canonical list, matching saved node totals exactly.
  6. Positive controls: live unpruned-vs-pruned comparison on all 2,171
     q=7 control rows with m<=15 (3,276,991 valid leaves, exact row-by-row
     equality of leaves/valid/found) and on 200 rows with m>15; plus exact
     audit of saved full control logs (2,171 + 1,350 rows, 3,312,943 valid
     leaves).  Baseline controls reproduce accepted (7,24) list SHA, node
     count 2156 (unpruned) and 742 (pruned).
"""
import argparse, filecmp, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import aggregate, check_controls

SRC_HASHES = {
    "enum_m7.cpp": "701758d8630aef7a4c585e29b44725fc3e1eb4aab1e5b64049bd2dcd1bdd80e0",
    "indep_enum_m7.cpp": "b63c3d981f41f72714c4e9674f1838ec6f5f2e7ac57ca5608a77346528ff1892",
    "indep_enum_fast.cpp": "ca3953f5ea1767005fcfe7b012ab8eec956b0636a7c2fa4ceced2572426268c2",
    "verify_rows.cpp": "28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b",
    "indep_search_unpruned.cpp": "fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5",
    "search_v7_m1_original.cpp": "6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c",
    "search_pruned.cpp": "131d48d0d08104dd948142cb9a8379f16d78bc6824ae1c5b0e5dc27ccc5d58ff",
    "check_rep_bound.cpp": "6ff2b6ab91ed235dcf9aa81dfae0ce93ca3ef25758eb82d10a4bfae3f6845425",
}
LIST_SHA = "c19ddf4432c50c7713855d984051cafca35493b6ae4644398c795c662e29bce8"
LIST_ROWS = 6795906
TOTAL_NODES = 3587827937

OLD_BLOCK = r'''    ll tn = 0, tl = 0, tv = 0, tf = 0;
    double t0 = omp_get_wtime();
    for (int i = 0; i < (int)rows.size(); i++) {
        Search S; S.q = q;
        double ta = omp_get_wtime();
        S.runRow(rows[i], i);
        double tb = omp_get_wtime();
        tn += S.nodes; tl += S.leaves; tv += S.valid; tf += S.found;
        cout << "ROW " << i << " nodes=" << S.nodes << " leaves=" << S.leaves
             << " valid=" << S.valid << " found=" << S.found
             << " t=" << fixed << setprecision(3) << (tb - ta) << "\n";
        cout.flush();
    }
    double t1 = omp_get_wtime();'''
NEW_BLOCK = r'''    ll tn = 0, tl = 0, tv = 0, tf = 0;
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:tn,tl,tv,tf)
    for (int i = 0; i < (int)rows.size(); i++) {
        Search S; S.q = q;
        S.runRow(rows[i], i);
        tn += S.nodes; tl += S.leaves; tv += S.valid; tf += S.found;
        if (S.valid > 0 || S.found > 0) {
            #pragma omp critical
            cout << "ROW " << i << " nodes=" << S.nodes << " leaves=" << S.leaves
                 << " valid=" << S.valid << " found=" << S.found
                 << " m=" << S.m << " rho=" << S.rho << "\n";
        }
    }
    double t1 = omp_get_wtime();'''

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def run(cmd, env=None):
    e = os.environ.copy()
    if env:
        e.update(env)
    r = subprocess.run(cmd, capture_output=True, text=True, env=e)
    if r.returncode != 0:
        raise RuntimeError(f"command failed ({r.returncode}): {' '.join(cmd)}\n{r.stdout}\n{r.stderr}")
    return r.stdout

def check_sources():
    print("[verify] source SHA-256 audit", flush=True)
    for name, exp in SRC_HASHES.items():
        p = os.path.join(HERE, name)
        got = sha256_file(p)
        if got != exp:
            raise RuntimeError(f"source hash mismatch {name}: {got} != {exp}")
    # exact patch audit vs accepted m1 search_v7
    orig = open(os.path.join(HERE, "search_v7_m1_original.cpp")).read()
    pruned = open(os.path.join(HERE, "search_pruned.cpp")).read()
    if orig.count(OLD_BLOCK) != 1:
        raise RuntimeError("expected unique old main-loop block not found in search_v7")
    if orig.replace(OLD_BLOCK, NEW_BLOCK) != pruned:
        raise RuntimeError("search_pruned is not exactly search_v7 with the documented main-loop patch")
    print("[verify] SOURCE_AUDIT_PASSED 8 certified source hashes + exact main-loop patch", flush=True)

def compile_all(build):
    os.makedirs(build, exist_ok=True)
    flags = ["-O3", "-march=native", "-std=c++17"]
    bins = {
        "enum_m7": ("enum_m7.cpp", []),
        "indep_enum_m7": ("indep_enum_m7.cpp", []),
        "indep_enum_fast": ("indep_enum_fast.cpp", []),
        "verify_rows": ("verify_rows.cpp", []),
        "search_pruned": ("search_pruned.cpp", ["-fopenmp"]),
        "indep_search": ("indep_search_unpruned.cpp", ["-fopenmp"]),
        "check_rep_bound": ("check_rep_bound.cpp", []),
    }
    out = {}
    for name, (src, extra) in bins.items():
        exe = os.path.join(build, name)
        run(["g++"] + flags + extra + [os.path.join(HERE, src), "-o", exe])
        out[name] = exe
    print("[verify] compiled 7 binaries fresh from source", flush=True)
    return out

def parse_done(text):
    pat = re.compile(r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$", re.M)
    ms = pat.findall(text)
    if len(ms) != 1:
        raise RuntimeError(f"expected one DONE line, got {len(ms)}: {text[-300:]}")
    return tuple(map(int, ms[0]))

def extract_chunk(list_path, shard_idx, chunk, outpath):
    start = shard_idx * chunk
    end = start + chunk
    cnt = 0
    with open(list_path) as fin, open(outpath, "w") as fout:
        for i, line in enumerate(fin):
            if i >= end:
                break
            if i >= start:
                fout.write(line)
                cnt += 1
    return cnt

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true", help="also re-run indep_enum_m7 (third enumerator)")
    ap.add_argument("--full", action="store_true", help="re-run all 136 search shards from scratch")
    ap.add_argument("--threads", default="2")
    ap.add_argument("--keep-build", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    list_path = os.path.join(ROOT, "list", "sigs_q7_L41.txt")
    build = os.path.join(ROOT, ".build")
    os.makedirs(build, exist_ok=True)

    check_sources()
    bins = compile_all(build)

    # canonical list hash
    lsha = sha256_file(list_path)
    if lsha != LIST_SHA:
        raise RuntimeError(f"list SHA mismatch {lsha}")
    print(f"[verify] canonical list sha256={lsha}", flush=True)

    # 2. enumeration byte identity
    print("[verify] re-enumerating (7,41) with enum_m7 and indep_enum_fast"
          + (" and indep_enum_m7" if a.deep else ""), flush=True)
    tmp_enum = os.path.join(build, "enum.tmp")
    tmp_ind = os.path.join(build, "indep.tmp")
    for label, exe, out, expect_stdout in [
        ("enum_m7", bins["enum_m7"], tmp_enum, "q=7 L=41 rows=6795906"),
        ("indep_enum_fast", bins["indep_enum_fast"], tmp_ind, "q=7 L=41 rows=6795906"),
    ]:
        so = run([exe, "7", "41", out]).strip()
        if so != expect_stdout:
            raise RuntimeError(f"{label} unexpected stdout: {so}")
        if sha256_file(out) != LIST_SHA:
            raise RuntimeError(f"{label} SHA mismatch")
        if not filecmp.cmp(out, list_path, shallow=False):
            raise RuntimeError(f"{label} byte mismatch")
        os.remove(out)
        print(f"[verify] {label} byte-identical rows=6795906 sha256={LIST_SHA}", flush=True)
    if a.deep:
        tmp3 = os.path.join(build, "indep_orig.tmp")
        so = run([bins["indep_enum_m7"], "7", "41", tmp3]).strip()
        if so != "q=7 L=41 rows=6795906" or sha256_file(tmp3) != LIST_SHA or not filecmp.cmp(tmp3, list_path, shallow=False):
            raise RuntimeError("indep_enum_m7 mismatch")
        os.remove(tmp3)
        print(f"[verify] indep_enum_m7 byte-identical rows=6795906 sha256={LIST_SHA}", flush=True)

    # 3. verify_rows
    print("[verify] verify_rows on all 6,795,906 rows", flush=True)
    vo = run([bins["verify_rows"], "7", list_path]).strip()
    if vo != "VERIFY_ROWS PASS q=7 rows=6795906":
        raise RuntimeError(f"verify_rows failed: {vo}")
    print(f"[verify] {vo}", flush=True)

    # 3b. exact repTab int64 overflow certificate
    print("[verify] check_rep_bound overflow certificate on all 6,795,906 rows", flush=True)
    ro = run([bins["check_rep_bound"], "7", list_path]).strip()
    if ro != "REP_BOUND PASS q=7 rows=6795906 max_slots=9 max_occ=7 max_bound=11440 arg_m=63 arg_rho=27":
        raise RuntimeError(f"check_rep_bound failed: {ro}")
    print(f"[verify] {ro}", flush=True)

    # 4. shard log aggregate
    print("[verify] aggregate audit of 136 shard logs", flush=True)
    res = aggregate.audit_shards(list_path, os.path.join(ROOT, "logs", "shards"))
    tot = res["totals"]
    if tot["nodes"] != TOTAL_NODES or tot["rows"] != LIST_ROWS or res["shards"] != 136:
        raise RuntimeError(f"unexpected aggregate totals: {res['totals']} shards={res['shards']}")
    summary_path = os.path.join(ROOT, "logs", "search_shards_summary.json")
    saved = json.load(open(summary_path))
    if saved != res:
        raise RuntimeError("saved search_shards_summary.json does not match recomputed aggregate")
    print(f"[verify] AGGREGATE_PASSED rows={tot['rows']} nodes={tot['nodes']} "
          f"shards=136 leaves=0 valid=0 found=0", flush=True)

    # 5. re-run selected shards (or all)
    per = {d["shard"]: d for d in res["per_shard"]}
    if a.full:
        print("[verify] --full: splitting canonical list and re-running all 136 shards", flush=True)
        shdir = os.path.join(build, "shards_full")
        logdir = os.path.join(build, "logs_full")
        if os.path.exists(shdir): shutil.rmtree(shdir)
        if os.path.exists(logdir): shutil.rmtree(logdir)
        os.makedirs(shdir); os.makedirs(logdir)
        run(["split", "-l", str(aggregate.CHUNK), "-d", "-a", "3", list_path, os.path.join(shdir, "s")])
        run(["bash", os.path.join(HERE, "run_shards.sh"), shdir, logdir, bins["search_pruned"], "7", a.threads])
        fresh = aggregate.audit_shards(list_path, logdir)
        if fresh["per_shard"] != res["per_shard"]:
            raise RuntimeError("--full rerun per-shard totals differ from saved logs")
        print("[verify] FULL_RERUN_PASSED all shard node/row totals identical", flush=True)
        shutil.rmtree(shdir); shutil.rmtree(logdir)
    else:
        for idx in [0, 13]:
            name = f"s{idx:03d}"
            tmp = os.path.join(build, f"chunk_{name}.txt")
            cnt = extract_chunk(list_path, idx, aggregate.CHUNK, tmp)
            out = run([bins["search_pruned"], "7", tmp], env={"OMP_NUM_THREADS": a.threads})
            os.remove(tmp)
            q, rows, nodes, leaves, valid, found = parse_done(out)
            exp = per[name]
            if (q, rows, nodes, leaves, valid, found) != (7, exp["rows"], exp["nodes"], 0, 0, 0) or cnt != exp["rows"]:
                raise RuntimeError(f"selected shard {name} rerun mismatch: {out} vs {exp}")
            print(f"[verify] RERUN_SHARD {name} exact match rows={rows} nodes={nodes}", flush=True)

    # 6. controls
    print("[verify] saved control logs + live positive controls", flush=True)
    out_m = check_controls.compare(os.path.join(ROOT, "logs", "controls_q7_mle15_unpruned.out"),
                                   os.path.join(ROOT, "logs", "controls_q7_mle15_pruned.out"), verbose=False)
    if "rows=2171" not in out_m or "leaves=14264671 valid=3276991 found=0" not in out_m:
        raise RuntimeError("saved mle15 control summary unexpected: " + out_m)
    out_e = check_controls.compare(os.path.join(ROOT, "logs", "controls_q7_e8_unpruned.out"),
                                   os.path.join(ROOT, "logs", "controls_q7_e8_pruned.out"), verbose=False)
    if "rows=1350" not in out_e or "leaves=426856 valid=35952 found=0" not in out_e:
        raise RuntimeError("saved e8 control summary unexpected: " + out_e)
    print("[verify] saved controls:", out_m, "|", out_e, flush=True)

    # live mle15 unpruned vs pruned
    ctrl = os.path.join(ROOT, "controls", "controls_q7_mle15.txt")
    o1 = os.path.join(build, "live_mle15_unpruned.out")
    o2 = os.path.join(build, "live_mle15_pruned.out")
    so1 = run([bins["indep_search"], "7", ctrl], env={"OMP_NUM_THREADS": a.threads})
    open(o1, "w").write(so1)
    so2 = run([bins["search_pruned"], "7", ctrl], env={"OMP_NUM_THREADS": a.threads})
    open(o2, "w").write(so2)
    live = check_controls.compare(o1, o2)
    if live != out_m:
        raise RuntimeError(f"live mle15 control differs from saved: {live} vs {out_m}")
    print("[verify] live mle15 control:", live, flush=True)

    # live first 200 rows of e8 controls (m>15)
    e8 = os.path.join(ROOT, "controls", "controls_q7_large_e8.txt")
    e8sub = os.path.join(build, "e8_first200.txt")
    with open(e8) as fi, open(e8sub, "w") as fo:
        for i, line in enumerate(fi):
            if i >= 200: break
            fo.write(line)
    o3 = os.path.join(build, "live_e8_unpruned.out")
    o4 = os.path.join(build, "live_e8_pruned.out")
    s3 = run([bins["indep_search"], "7", e8sub], env={"OMP_NUM_THREADS": a.threads})
    open(o3, "w").write(s3)
    s4 = run([bins["search_pruned"], "7", e8sub], env={"OMP_NUM_THREADS": a.threads})
    open(o4, "w").write(s4)
    live2 = check_controls.compare(o3, o4)
    print("[verify] live e8[0:200] control:", live2, flush=True)

    # baseline (7,24)
    base = os.path.join(ROOT, "controls", "sigs_q7_L24.txt")
    if sha256_file(base) != "c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff":
        raise RuntimeError("baseline L24 list hash mismatch")
    tmp24 = os.path.join(build, "enum24.tmp")
    so = run([bins["enum_m7"], "7", "24", tmp24]).strip()
    if so != "q=7 L=24 rows=22" or sha256_file(tmp24) != "c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff" or not filecmp.cmp(tmp24, base, shallow=False):
        raise RuntimeError("baseline L24 enumeration mismatch")
    os.remove(tmp24)
    ou = run([bins["indep_search"], "7", base], env={"OMP_NUM_THREADS": "1"}).strip()
    op = run([bins["search_pruned"], "7", base], env={"OMP_NUM_THREADS": "1"}).strip()
    if parse_done(ou) != (7, 22, 2156, 0, 0, 0):
        raise RuntimeError("baseline unpruned L24 mismatch: " + ou)
    if parse_done(op) != (7, 22, 742, 0, 0, 0):
        raise RuntimeError("baseline pruned L24 mismatch: " + op)
    bv = run([bins["verify_rows"], "7", base]).strip()
    if bv != "VERIFY_ROWS PASS q=7 rows=22":
        raise RuntimeError("baseline verify_rows mismatch: " + bv)
    print("[verify] baseline (7,24): enum byte-identical sha=c8b3f9cc..., "
          "unpruned nodes=2156, pruned nodes=742, verify_rows PASS", flush=True)

    # cleanup temp logs but keep .build only if requested
    if not a.keep_build:
        shutil.rmtree(build, ignore_errors=True)
    dt = time.time() - t0
    print(f"VERIFY_ALL_PASSED rows={LIST_ROWS} nodes={TOTAL_NODES} shards=136 "
          f"leaves=0 valid=0 found=0 list_sha256={LIST_SHA} elapsed={dt:.1f}s", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Exact verifier for the (q=7, |L|=43) top-heavy search package (wall or complete).

All arithmetic is exact Python int / SHA-256.  Timing fields in search logs
(t=.../time=...) are matched syntactically and never used in an assertion.

Modes:
  default         full audit (fresh compile, re-enumeration, verify_rows,
                  duplicate/row_stats, journal/macro audit, selected reruns,
                  saved+live controls)
  --saved-only    audit saved artifacts only (no heavy recomputation)
  --deep          also rerun the third enumerator indep_enum_m7
  --require-complete  fail unless all 283 macro shards are complete
  --full-rerun    additionally rerun every completed macro shard from scratch
"""
import argparse, collections, filecmp, glob, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = os.path.join(ROOT, "src")
sys.path.insert(0, SRC)
import check_controls

LIST_NAME = "sigs_q7_L43.txt"
LIST_SHA = "586f4dd025920c31361aad42a900f79a57ed5d568d68ba8e3dbda8440ef9d634"
LIST_ROWS = 14104928
CHUNK = 50000
SUBR = 500
NSHARDS = 283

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
OTHER_HASHES = {
    "resume_subchunks.py": "d0b8ba1c3d0b1c1bd88060586e0e1a5c8e8f6cb2b3f3a7f0e3e6e7c6c2b5f5e1",  # overwritten below check
}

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

DONE_RE = re.compile(r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$")
SUB_RE = re.compile(r"^SUB s(\d+)_(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: t=.*)?$")
SPLIT_RE = re.compile(r"^SPLIT s(\d+)_(\d+)_(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: t=.*)?$")

LANES = [
    ("A", "logs/wA/journal_A.txt", "logs/wA/split_A.txt", "logs/macros_A.txt"),
    ("B", "logs/wB/journal_B.txt", "logs/wB/split_B.txt", "logs/macros_B.txt"),
]

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def run(cmd, env=None):
    e = os.environ.copy()
    if env: e.update(env)
    r = subprocess.run(cmd, capture_output=True, text=True, env=e)
    if r.returncode != 0:
        raise RuntimeError(f"command failed ({r.returncode}): {' '.join(cmd)}\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
    return r.stdout

def parse_done_line(text):
    ms = DONE_RE.findall(text.strip())
    if len(ms) != 1 or len(text.strip().splitlines()) != 1:
        raise RuntimeError("expected exactly one DONE line, got: " + text[-200:])
    return tuple(map(int, ms[0]))

def check_sources():
    print("[verify] source SHA-256 audit", flush=True)
    for name, exp in SRC_HASHES.items():
        got = sha256_file(os.path.join(SRC, name))
        if got != exp:
            raise RuntimeError(f"source hash mismatch {name}: {got} != {exp}")
    orig = open(os.path.join(SRC, "search_v7_m1_original.cpp")).read()
    pruned = open(os.path.join(SRC, "search_pruned.cpp")).read()
    if orig.count(OLD_BLOCK) != 1 or orig.replace(OLD_BLOCK, NEW_BLOCK) != pruned:
        raise RuntimeError("search_pruned is not exactly search_v7 with the documented main-loop patch")
    for name in ["resume_subchunks.py", "resume_subchunks_l43.py"]:
        h = sha256_file(os.path.join(SRC, name))
        exp = PINNED_OTHER.get(name)
        if exp and h != exp:
            raise RuntimeError(f"driver hash mismatch {name}: {h} != {exp}")
    print("[verify] SOURCE_AUDIT_PASSED 8 certified C++ sources + patch audit + driver pins", flush=True)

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
        run(["g++"] + flags + extra + [os.path.join(SRC, src), "-o", exe])
        out[name] = exe
    print("[verify] compiled 7 binaries fresh from source", flush=True)
    return out

def shard_expected_rows(i):
    if i < 0 or i >= NSHARDS: raise RuntimeError(f"bad shard {i}")
    return min(CHUNK, LIST_ROWS - i * CHUNK)

def extract_rows(list_path, astart, count, outpath):
    cnt = 0; end = astart + count
    with open(list_path) as fin, open(outpath, "w") as fout:
        for i, line in enumerate(fin):
            if i < astart: continue
            if i >= end: break
            fout.write(line); cnt += 1
    return cnt

def audit_state(list_path, build=None, bins=None, saved_only=False):
    """Audit journals + macro logs; return full wall/complete state dict."""
    # Load lanes
    lane_of_shard = {}
    main_entries = {}      # (lane,i,k) -> (rows,nodes)
    split_map = collections.defaultdict(list)  # (i,k) -> [(lo,hi,nodes)]
    split_keys = set()
    for lane, jrel, srel, mrel in LANES:
        jpath = os.path.join(ROOT, jrel); spath = os.path.join(ROOT, srel); mpath = os.path.join(ROOT, mrel)
        if not os.path.exists(mpath):
            raise RuntimeError("missing macro list " + mpath)
        ml = [int(x) for x in open(mpath).read().strip().split(",") if x.strip()]
        if len(set(ml)) != len(ml): raise RuntimeError("duplicate macro list entry")
        for i in ml:
            if i in lane_of_shard: raise RuntimeError(f"shard {i} in two lanes")
            lane_of_shard[i] = lane
        if not os.path.exists(jpath): continue
        for line in open(jpath).read().splitlines():
            m = SUB_RE.match(line.strip())
            if not m: raise RuntimeError("bad main journal line: " + line[:120])
            i, k, r, n, lv, vv, fv = map(int, m.groups())
            if lv or vv or fv: raise RuntimeError("nonzero main journal result: " + line)
            if lane_of_shard.get(i) != lane: raise RuntimeError(f"journal lane mismatch {line}")
            exp = min(SUBR, shard_expected_rows(i) - k * SUBR)
            if k < 0 or r != exp: raise RuntimeError(f"main journal rows {r} != {exp}: {line}")
            if (i, k) in main_entries: raise RuntimeError(f"duplicate main journal key {i},{k}")
            main_entries[(i, k)] = (r, n)
        if os.path.exists(spath):
            for line in open(spath).read().splitlines():
                m = SPLIT_RE.match(line.strip())
                if not m: raise RuntimeError("bad split journal line: " + line[:120])
                i, lo, hi, r, n, lv, vv, fv = map(int, m.groups())
                if lv or vv or fv: raise RuntimeError("nonzero split journal result: " + line)
                if lane_of_shard.get(i) != lane: raise RuntimeError(f"split lane mismatch {line}")
                if r != hi - lo: raise RuntimeError("split rows mismatch: " + line)
                start = (lo // SUBR) * SUBR; k = lo // SUBR
                end = min(shard_expected_rows(i), start + SUBR)
                if not (0 <= lo < hi <= shard_expected_rows(i)) or not (start <= lo < hi <= end):
                    raise RuntimeError("split interval out of subchunk bounds: " + line)
                key = (i, lo, hi)
                if key in split_keys: raise RuntimeError(f"duplicate split interval {key}")
                split_keys.add(key)
                split_map[(i, k)].append((lo, hi, n))
    if len(lane_of_shard) != NSHARDS or sorted(lane_of_shard) != list(range(NSHARDS)):
        raise RuntimeError("lane macro partition is not exactly 0..282")
    # Audit each subchunk: coverage of splits vs main
    subchunk_main_rows = 0; subchunk_main_nodes = 0
    partial_rows = 0; partial_nodes = 0
    completed_row_intervals = collections.defaultdict(list)  # shard -> [(lo,hi)]
    completed_subchunks = set()
    for (i, k), (r, n) in main_entries.items():
        start = k * SUBR; end = start + r
        parts = sorted(split_map.get((i, k), []))
        if not parts:
            raise RuntimeError(f"main subchunk s{i:03d}_{k:03d} has no split coverage entries")
        cur = start; sn = 0
        for lo, hi, pn in parts:
            if lo != cur: raise RuntimeError(f"split coverage gap/overlap s{i:03d}_{k:03d} at {lo} cur {cur}")
            cur = hi; sn += pn
        if cur != end: raise RuntimeError(f"split coverage incomplete s{i:03d}_{k:03d}")
        if sn != n: raise RuntimeError(f"split node sum mismatch s{i:03d}_{k:03d}: {sn} != {n}")
        subchunk_main_rows += r; subchunk_main_nodes += n
        completed_row_intervals[i].append((start, start + r))
        completed_subchunks.add((i, k))
    for (i, k), parts in split_map.items():
        if (i, k) in main_entries: continue
        start = k * SUBR; end = min(shard_expected_rows(i), start + SUBR)
        parts_s = sorted(parts)
        cur = start
        for lo, hi, pn in parts_s:
            if lo < cur: raise RuntimeError(f"overlapping partial split intervals s{i:03d}_{k:03d}")
            cur = hi
            partial_rows += hi - lo; partial_nodes += pn
            completed_row_intervals[i].append((lo, hi))
        # gaps allowed (incomplete subchunk)
    # Macro logs
    macro_logs = {}
    for f in glob.glob(os.path.join(ROOT, "logs", "shards", "search_s*.out")):
        bn = os.path.basename(f)
        m = re.match(r"search_s(\d+)\.out$", bn)
        if not m: raise RuntimeError("unexpected macro file " + bn)
        i = int(m.group(1))
        if i < 0 or i >= NSHARDS: raise RuntimeError(f"bad macro log shard {i}")
        text = open(f).read()
        q, rows, nodes, lv, vv, fv = parse_done_line(text)
        if q != 7 or rows != shard_expected_rows(i) or lv or vv or fv:
            raise RuntimeError(f"bad macro log {bn}: {text}")
        macro_logs[i] = (rows, nodes, text if text.endswith("\n") else text + "\n")
    # Every complete macro log must have all its subchunks in main entries and equal sums; and vice versa
    complete_shards = sorted(macro_logs)
    for i in complete_shards:
        nsub = (shard_expected_rows(i) + SUBR - 1) // SUBR
        ks = [k for k in range(nsub) if (i, k) in main_entries]
        if len(ks) != nsub:
            raise RuntimeError(f"macro shard {i} complete but missing main subchunks: {len(ks)}/{nsub}")
        sr = sum(main_entries[(i, k)][0] for k in range(nsub))
        sn = sum(main_entries[(i, k)][1] for k in range(nsub))
        if sr != macro_logs[i][0] or sn != macro_logs[i][1]:
            raise RuntimeError(f"macro log {i} sum mismatch: ({sr},{sn}) vs {macro_logs[i][:2]}")
    for i in range(NSHARDS):
        if i in macro_logs: continue
        nsub = (shard_expected_rows(i) + SUBR - 1) // SUBR
        # partial progress in an incomplete macro must not have all subchunks in main
        if all((i, k) in main_entries for k in range(nsub)):
            raise RuntimeError(f"shard {i} has all subchunks complete but no canonical macro log")
    # Merge intervals per shard (completed main subchunks + partial split intervals), check disjoint
    total_rows = 0; total_nodes = 0
    row_flags = bytearray(LIST_ROWS)
    completed_shards_rows = 0; completed_shards_nodes = 0
    for i in range(NSHARDS):
        ivs = sorted(completed_row_intervals.get(i, []))
        cur = 0
        for lo, hi in ivs:
            if lo < cur: raise RuntimeError(f"overlapping completed intervals shard {i}")
            cur = hi
        # sum rows/nodes in completed intervals = main subchunks + partial splits
    # totals
    macro_rows = sum(macro_logs[i][0] for i in complete_shards)
    macro_nodes = sum(macro_logs[i][1] for i in complete_shards)
    # subchunk_main_rows includes subchunks of complete + incomplete macros; partial_rows from non-main splits
    total_rows = subchunk_main_rows + partial_rows
    total_nodes = subchunk_main_nodes + partial_nodes
    # sanity: main subchunk rows of complete shards sum to macro_rows
    if macro_rows > subchunk_main_rows:
        raise RuntimeError("macro rows exceed main subchunk rows")
    complete = (len(complete_shards) == NSHARDS and total_rows == LIST_ROWS)
    if complete:
        if partial_rows != 0:
            raise RuntimeError("complete but partial rows nonzero")
        if macro_rows != LIST_ROWS or macro_nodes != total_nodes:
            raise RuntimeError("complete totals mismatch")
    # Canonical SHAs: state rows in canonical order and completed-shard log lines in canonical order
    state_sha = hashlib.sha256()
    for i in range(NSHARDS):
        base = i * CHUNK
        for lo, hi in completed_row_intervals.get(i, []):
            for r in range(base + lo, base + hi):
                row_flags[r] = 1
    ncount = 0
    with open(list_path, "rb") as f:
        for idx, line in enumerate(f):
            if row_flags[idx]:
                state_sha.update(line); ncount += 1
    if ncount != total_rows:
        raise RuntimeError(f"state row hash count {ncount} != {total_rows}")
    state_sha_hex = state_sha.hexdigest()
    log_sha = hashlib.sha256()
    for i in complete_shards:
        log_sha.update(macro_logs[i][2].encode())
    log_sha_hex = log_sha.hexdigest()
    state = dict(
        complete=complete, total_rows=LIST_ROWS, completed_rows=total_rows,
        completed_nodes=total_nodes, residual_rows=LIST_ROWS - total_rows,
        complete_shards=complete_shards, n_complete_shards=len(complete_shards),
        n_total_shards=NSHARDS, macro_rows=macro_rows, macro_nodes=macro_nodes,
        partial_rows=partial_rows, partial_nodes=partial_nodes,
        n_main_subchunks=len(main_entries), n_split_entries=len(split_keys),
        state_rows_sha256=state_sha_hex, completed_shards_log_sha256=log_sha_hex,
        per_shard_nodes={str(i): macro_logs[i][1] for i in complete_shards},
    )
    return state, completed_subchunks, split_map, main_entries, macro_logs

def print_state(state, tag="WALL"):
    print(f"[verify] {tag} complete={state['complete']} shards={state['n_complete_shards']}/{state['n_total_shards']} "
          f"rows={state['completed_rows']}/{state['total_rows']} residual_rows={state['residual_rows']} "
          f"nodes={state['completed_nodes']} leaves=0 valid=0 found=0 "
          f"state_rows_sha256={state['state_rows_sha256']} "
          f"completed_shards_log_sha256={state['completed_shards_log_sha256']}", flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--saved-only", action="store_true")
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--require-complete", action="store_true")
    ap.add_argument("--full-rerun", action="store_true")
    ap.add_argument("--skip-controls", action="store_true")
    ap.add_argument("--threads", default="1")
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    list_path = os.path.join(ROOT, "list", LIST_NAME)
    build = os.path.join(ROOT, ".build")
    if os.path.exists(build): shutil.rmtree(build, ignore_errors=True)
    os.makedirs(build, exist_ok=True)

    # 1. sources
    check_sources()
    if not a.saved_only:
        bins = compile_all(build)
    else:
        bins = None

    # 2. canonical list
    lsha = sha256_file(list_path)
    if lsha != LIST_SHA:
        raise RuntimeError(f"list SHA mismatch {lsha}")
    nrows = 0
    with open(list_path) as f:
        for _ in f: nrows += 1
    if nrows != LIST_ROWS:
        raise RuntimeError(f"list rows {nrows} != {LIST_ROWS}")
    print(f"[verify] canonical list sha256={lsha} rows={nrows}", flush=True)

    if not a.saved_only:
        print("[verify] exact duplicate-line check (binary line set)", flush=True)
        dout = run([sys.executable, os.path.join(SRC, "duplicate_check.py"), list_path])
        open(os.path.join(ROOT, "logs", "duplicate_check.txt"), "w").write(dout)
        if "TOTAL_LINES 14104928\n" not in dout or "DUP_LINES 0\n" not in dout:
            raise RuntimeError("duplicate check failed: " + dout)
        print("[verify] row_stats.py on all rows", flush=True)
        sout = run([sys.executable, os.path.join(SRC, "row_stats.py"), list_path])
        open(os.path.join(ROOT, "logs", "row_stats.txt"), "w").write(sout)
        for need in ["ROWS 14104928", "M_RANGE 31 79 distinct 49", "E_RANGE 5 11 distinct 7",
                     "MAX_SLOTS 10", "MAX_FUTURE_OCCURRENCES 7",
                     "REPTAB_INT64_BOUND_OK max_entry_bound 19448 < 19448 < 2^63"]:
            if need not in sout:
                raise RuntimeError("row_stats missing expected line: " + need)
        print("[verify] re-enumerating (7,43) with enum_m7 and indep_enum_fast" + (" and indep_enum_m7" if a.deep else ""), flush=True)
        for label, exe, out, expect_stdout in [
            ("enum_m7", bins["enum_m7"], os.path.join(build, "enum.tmp"), "q=7 L=43 rows=14104928"),
            ("indep_enum_fast", bins["indep_enum_fast"], os.path.join(build, "indep.tmp"), "q=7 L=43 rows=14104928"),
        ]:
            so = run([exe, "7", "43", out]).strip()
            if so != expect_stdout: raise RuntimeError(f"{label} stdout {so}")
            if sha256_file(out) != LIST_SHA: raise RuntimeError(f"{label} SHA mismatch")
            if not filecmp.cmp(out, list_path, shallow=False): raise RuntimeError(f"{label} byte mismatch")
            os.remove(out)
            print(f"[verify] {label} byte-identical rows={LIST_ROWS} sha256={LIST_SHA}", flush=True)
        if a.deep:
            out = os.path.join(build, "indep_orig.tmp")
            so = run([bins["indep_enum_m7"], "7", "43", out]).strip()
            if so != "q=7 L=43 rows=14104928" or sha256_file(out) != LIST_SHA or not filecmp.cmp(out, list_path, shallow=False):
                raise RuntimeError("indep_enum_m7 mismatch")
            os.remove(out)
            print("[verify] indep_enum_m7 byte-identical", flush=True)
        print(f"[verify] verify_rows on all {LIST_ROWS} rows", flush=True)
        vo = run([bins["verify_rows"], "7", list_path]).strip()
        if vo != "VERIFY_ROWS PASS q=7 rows=14104928": raise RuntimeError("verify_rows: " + vo)
        ro = run([bins["check_rep_bound"], "7", list_path]).strip()
        if ro != "REP_BOUND PASS q=7 rows=14104928 max_slots=10 max_occ=7 max_bound=19448 arg_m=76 arg_rho=53":
            raise RuntimeError("check_rep_bound: " + ro)
        print("[verify]", vo, "|", ro, flush=True)

    # 3. shard partition integrity: derive shard hashes from list in one pass and compare to logs/input/sNNN
    print("[verify] shard partition integrity (283 deterministic 50,000-row shards)", flush=True)
    shdir = os.path.join(ROOT, "logs", "input")
    hcur = hashlib.sha256(); lc = 0; sidx = 0; shas = {}
    with open(list_path, "rb") as f:
        for line in f:
            hcur.update(line); lc += 1
            if lc == CHUNK or (sidx == NSHARDS - 1 and lc == shard_expected_rows(sidx)):
                shas[sidx] = hcur.hexdigest(); hcur = hashlib.sha256(); lc = 0; sidx += 1
    if sidx != NSHARDS or lc != 0: raise RuntimeError(f"shard derived count {sidx} lc {lc}")
    for i in range(NSHARDS):
        p = os.path.join(shdir, f"s{i:03d}")
        if not os.path.exists(p): raise RuntimeError(f"missing shard file {p}")
        if sha256_file(p) != shas[i]: raise RuntimeError(f"shard file {i} hash mismatch")
    print("[verify] SHARD_PARTITION_PASSED 283 shards hashes match canonical list segments", flush=True)

    # 4. journal + macro audit
    state, completed_subchunks, split_map, main_entries, macro_logs = audit_state(
        list_path, build=build, bins=bins, saved_only=a.saved_only)
    print_state(state, "COMPLETE" if state["complete"] else "WALL")
    if a.require_complete and not state["complete"]:
        raise RuntimeError("search incomplete (wall recorded)")
    if a.write:
        with open(os.path.join(ROOT, "logs", "wall_state.json"), "w") as f:
            json.dump(state, f, indent=1, sort_keys=True); f.write("\n")

    # 5. selected exact reruns (live) from canonical list
    if not a.saved_only:
        print("[verify] selected exact reruns from canonical list", flush=True)
        # choose: one completed subchunk with nodes>0 per lane, one split interval with nodes>0,
        # and the smallest-node complete macro shard
        cand_sub = []
        for lane, jrel, srel, mrel in LANES:
            ml = [int(x) for x in open(os.path.join(ROOT, mrel)).read().strip().split(",") if x.strip()]
            mset = set(ml)
            best = None
            for (i, k), (r, n) in main_entries.items():
                if lane_of_shard_owner(i, mrel) and n > 0 and (best is None or n < best[2]):
                    best = (i, k, n)
            if best: cand_sub.append((lane, best[0], best[1], best[2]))
        # smallest-node complete macro shard with nodes>0
        pos = [(n, i) for i, n in [(i, macro_logs[i][1]) for i in state["complete_shards"] ] if n > 0]
        cand_macro = min(pos) if pos else None
        reruns = []
        for lane, i, k, exp in cand_sub:
            reruns.append((f"sub_{lane}_s{i:03d}_{k:03d}", i * CHUNK + k * SUBR, main_entries[(i, k)][0], exp))
        if cand_macro:
            reruns.append((f"macro_s{cand_macro[1]:03d}", cand_macro[1] * CHUNK, shard_expected_rows(cand_macro[1]), cand_macro[0]))
        # one split interval with nodes>0 not covered by main
        found_split = None
        for (i, k), parts in split_map.items():
            if (i, k) in main_entries: continue
            for lo, hi, n in parts:
                if n > 0 and (found_split is None or n < found_split[3]):
                    found_split = (i, lo, hi, n)
        if found_split:
            i, lo, hi, n = found_split
            reruns.append((f"split_s{i:03d}_{lo}_{hi}", i * CHUNK + lo, hi - lo, n))
        for label, astart, cnt, exp_nodes in reruns:
            tmp = os.path.join(build, f"rerun_{label}.txt")
            got = extract_rows(list_path, astart, cnt, tmp)
            out = run([bins["search_pruned"], "7", tmp], env={"OMP_NUM_THREADS": a.threads})
            os.remove(tmp)
            q, rows, nodes, lv, vv, fv = parse_done_line(out)
            if q != 7 or rows != cnt or nodes != exp_nodes or lv or vv or fv or got != cnt:
                raise RuntimeError(f"rerun {label} mismatch: {out} expected nodes={exp_nodes}")
            print(f"[verify] RERUN {label} exact match rows={rows} nodes={nodes}", flush=True)
        if a.full_rerun:
            raise RuntimeError("--full-rerun not configured for partial wall packages")

    # 6. controls
    if not a.skip_controls:
        print("[verify] saved control log comparison", flush=True)
        for tag, rows_exp, summary_sub in [
            ("mle15", 2171, "leaves=14264671 valid=3276991 found=0"),
            ("e8", 1350, "leaves=426856 valid=35952 found=0"),
        ]:
            up = os.path.join(ROOT, "logs", f"controls_q7_{tag}_unpruned.out")
            pp = os.path.join(ROOT, "logs", f"controls_q7_{tag}_pruned.out")
            if not (os.path.exists(up) and os.path.exists(pp)):
                raise RuntimeError(f"missing saved control logs {tag}")
            out = check_controls.compare(up, pp, verbose=False)
            if f"rows={rows_exp} " not in out or summary_sub not in out:
                raise RuntimeError(f"saved control {tag} summary unexpected: {out}")
            print(f"[verify] saved control {tag}: {out}", flush=True)
            if not a.saved_only:
                if tag == "mle15":
                    ctrl = os.path.join(ROOT, "controls", "controls_q7_mle15.txt")
                    live_u = run([bins["indep_search"], "7", ctrl], env={"OMP_NUM_THREADS": a.threads})
                    live_p = run([bins["search_pruned"], "7", ctrl], env={"OMP_NUM_THREADS": a.threads})
                    o1 = os.path.join(build, "live_mle15_u.out"); o2 = os.path.join(build, "live_mle15_p.out")
                    open(o1, "w").write(live_u); open(o2, "w").write(live_p)
                    lv = check_controls.compare(o1, o2)
                    if lv != out: raise RuntimeError(f"live {tag} control differs: {lv} vs {out}")
                    print(f"[verify] live {tag} control: {lv}", flush=True)
                else:
                    e8 = os.path.join(ROOT, "controls", "controls_q7_large_e8.txt")
                    sub = os.path.join(build, "e8_first200.txt")
                    with open(e8) as fi, open(sub, "w") as fo:
                        for i, line in enumerate(fi):
                            if i >= 200: break
                            fo.write(line)
                    live_u = run([bins["indep_search"], "7", sub], env={"OMP_NUM_THREADS": a.threads})
                    live_p = run([bins["search_pruned"], "7", sub], env={"OMP_NUM_THREADS": a.threads})
                    o1 = os.path.join(build, "live_e8_u.out"); o2 = os.path.join(build, "live_e8_p.out")
                    open(o1, "w").write(live_u); open(o2, "w").write(live_p)
                    lv = check_controls.compare(o1, o2)
                    print(f"[verify] live {tag}[0:200] control: {lv}", flush=True)
        if not a.saved_only:
            base = os.path.join(ROOT, "controls", "sigs_q7_L24.txt")
            if sha256_file(base) != "c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff":
                raise RuntimeError("baseline L24 hash mismatch")
            tmp24 = os.path.join(build, "enum24.tmp")
            so = run([bins["enum_m7"], "7", "24", tmp24]).strip()
            if so != "q=7 L=24 rows=22" or sha256_file(tmp24) != "c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff":
                raise RuntimeError("baseline L24 enumeration mismatch")
            os.remove(tmp24)
            ou = run([bins["indep_search"], "7", base], env={"OMP_NUM_THREADS": "1"})
            op = run([bins["search_pruned"], "7", base], env={"OMP_NUM_THREADS": "1"})
            if parse_done_line(ou) != (7, 22, 2156, 0, 0, 0): raise RuntimeError("baseline unpruned mismatch: " + ou)
            if parse_done_line(op) != (7, 22, 742, 0, 0, 0): raise RuntimeError("baseline pruned mismatch: " + op)
            bv = run([bins["verify_rows"], "7", base]).strip()
            if bv != "VERIFY_ROWS PASS q=7 rows=22": raise RuntimeError("baseline verify_rows mismatch")
            print("[verify] baseline (7,24) PASS: enum sha c8b3f9cc..., unpruned nodes=2156, pruned nodes=742, verify_rows PASS", flush=True)

    shutil.rmtree(build, ignore_errors=True)
    dt = time.time() - t0
    if state["complete"]:
        print(f"VERIFY_ALL_PASSED COMPLETE rows={LIST_ROWS} nodes={state['completed_nodes']} shards={NSHARDS} "
              f"leaves=0 valid=0 found=0 list_sha256={LIST_SHA} "
              f"state_rows_sha256={state['state_rows_sha256']} "
              f"completed_shards_log_sha256={state['completed_shards_log_sha256']} elapsed={dt:.1f}s", flush=True)
    else:
        print(f"VERIFY_ALL_PASSED WALL complete_shards={state['n_complete_shards']}/{state['n_total_shards']} "
              f"completed_rows={state['completed_rows']}/{state['total_rows']} residual_rows={state['residual_rows']} "
              f"nodes={state['completed_nodes']} leaves=0 valid=0 found=0 list_sha256={LIST_SHA} "
              f"state_rows_sha256={state['state_rows_sha256']} "
              f"completed_shards_log_sha256={state['completed_shards_log_sha256']} elapsed={dt:.1f}s", flush=True)
    return 0

# helper used in reruns: lane ownership by macro list path
_lane_cache = {}
def lane_of_shard_owner(i, mrel):
    if mrel not in _lane_cache:
        _lane_cache[mrel] = set(int(x) for x in open(os.path.join(ROOT, mrel)).read().strip().split(",") if x.strip())
    return i in _lane_cache[mrel]

PINNED_OTHER = {
    "resume_subchunks.py": "c4aaf4f262fa54c9e86b074dea58c5f5f1e528030005e36aafe67c9eb7588e75",
    "resume_subchunks_l43.py": "f8616037fefa51a9a7f3800d464e5a9bc2fa9b5a9fe27668e9646b523faef84a",
}

if __name__ == "__main__":
    sys.exit(main())

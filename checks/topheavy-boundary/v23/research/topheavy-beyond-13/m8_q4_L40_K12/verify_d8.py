#!/usr/bin/env python3
"""Clean exact verifier for the top-heavy cell (q,|L|)=(4,40).

Membership: .ultramath/smy29yzus/m8 (D8 audit package).
Self-contained with respect to saved artifacts copied in this directory:
  data/       exact lists and exact Fraction certificates (small files)
  results/    saved shard logs (83 of 84 shards) and control logs
  build/      binaries compiled from src/*.cpp with exact integer arithmetic
  search_residual/  optional extension: per-row logs for residual rows 0..39

Every assertion uses exact Python int / fractions.Fraction arithmetic or
SHA-256.  No floating point is used in any check or certificate.

Default mode verifies the *saved* partial wall (83 shards, rows 40..3342) and
all reduction stages.  If every residual row 0..39 has an exact zero-leaf
log in search_residual/rows/, the verifier additionally verifies the complete
84-shard search and prints D8_Q4_L40_EXCLUDED (otherwise it prints
D8_Q4_L40_PARTIAL_WALL_ONLY and never claims an exclusion).
"""
import argparse, gzip, hashlib, json, os, re, shutil, subprocess, sys, time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')
RES = os.path.join(HERE, 'results')
SRC = os.path.join(HERE, 'src')
BUILD = os.path.join(HERE, 'build')
WORK = os.path.join(HERE, 'work_verify')
sys.path.insert(0, SRC)
import verify_farkas_ref as vfr
import verify_sharp_ref as vsr

# ---------------- pinned exact constants (audited 2026-12-25) ----------------
FULL_ROWS = 13221060
FULL_SHA = 'af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2'
GZIP_SHA = '2b01b57424317a6444c79536a5a8518e96e23b08806e3506ad4c9abc69c21bf2'
FULL_BYTES = 566978481
KEYS = 99576
LP_CERTS = 98651
SURV_KEYS = 925
LP_SURV_ROWS = 14132
LP_SURV_SHA = '78983d7365386c26cb94ee894cf8ee92edd2a42441b68f6c32195dde2606ff29'
LP_SURV_KEYS = 925
SHARP_CERTS = 6066
SHARP_FEAS = 8066
SHARP_FEAS_SHA = 'afe4634d75294554c92349970c67dcb4c1d8d277a64cb7b9a39b8dbf08c45143'
SHARP_KEYS = 14132
WIDTH_CERTS = 4723
WIDTH_FEAS = 3343
WIDTH_FEAS_SHA = 'db08f59d061acdc242390f70e2aa5ccd40e53ebc2d571ab58a20c6e2fc9685bb'
WIDTH_KEYS = 8066
WIDTH_PQ = [0]
WIDTH_W_RANGE = [-35, -1]
LP_CERT_SHA = 'fa147ca818e74ffd7396e26b3065f018e5f76e1f5ec7d25a2e5eab26574e3f1c'
SHARP_CERT_SHA = '8c6c4b1555e90d133ee4979de2ff60ce5c4d472c052b54509298a857d4ae702d'
WIDTH_CERT_SHA = '85364a6a5fe153a1f05cc04575066390b3322f781d9943e91b5393d0ef349101'
SURVKEYS_SHA = '7e1c0f65de892344e574f8ace668de29fd83ad6645983d94ab74833ab75ef4be'
WIDTH_FAIL_SHA = 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
CONTROLS_SHA = '56127f40a7cbfe196e36add6266f2d65b550d03f95b3f7faeb77899f95c8c6f0'
RANDOM_CONTROLS_SHA = 'bcc9db31087ec9cf191fe98c654f19ac93c5d5c7182f3fcd3b76114c493b2889'
REP_CHECKED = 36495
REP_MAX = 315
REP_CAP = 4 * 10**18
CONTROLS_ROWS = 6948
CONTROLS_VALID = 69649
CONTROLS_M0 = (1665616, 737921, 69649, 0)
CONTROLS_M1 = (1443341, 435707, 69649, 0)
RANDOM_ROWS = 500
RANDOM_VALID = 7981
RANDOM_M0 = (6258344, 132028, 7981, 0)
RANDOM_M1 = (6209839, 40638, 7981, 0)
SEARCH_ROWS = 3343
SHARD_SIZE = 40
TOTAL_SHARDS = 84
SAVED_SHARDS = 83
SAVED_ROWS = 3303
SAVED_NODES = 15383778308
SAVED_PARTIAL_SHA = '95e9ee10ee10455a7242f3509298ff9de0703108a35edbddc8b30f0eb5ed0435'
SAVED_COMPLETED_RANGE = (40, 3343)
RESIDUAL_ROWS = 40
SHARD_MANIFEST_SHA = None  # filled below after manifest generation if present

def fail(msg):
    print('FAIL:', msg, flush=True)
    raise SystemExit(1)

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()

def parse_ints(ln):
    return tuple(int(x) for x in ln.split())

def q4_key(v):
    a = tuple(v[1:4]); ps = tuple(v[4:6]); aq = v[9]
    return (a, (a[0] + 1,) + ps, aq)

def q4_full_key(v):
    a = tuple(v[1:4]); p = (a[0] + 1, v[4], v[5])
    return (a, p, v[9], v[11], v[13])

def validate_q4_row(v, need_W_neg=False):
    if len(v) != 16: fail(f'row length {len(v)}')
    L0, a1, a2, a3, p2, p3, n, D, delta, aq, pq, m, e, rho, z1, z2 = v
    if z1 != 0 or z2 != 0: fail('row trailing fields not zero')
    p = [0, a1 + 1, p2, p3]
    if n != sum(p[1:]): fail('n != sum p')
    H = 1 + a1 + a2 + a3
    if D != H - n: fail('D != H-n')
    if delta != 2 * a1 + a2: fail('delta identity')
    if m != H + aq + pq: fail('m identity')
    if e != n + pq: fail('e identity')
    if L0 != 4 + 3 * a1 + 2 * a2 + a3: fail('L identity')
    if not (0 <= rho <= m - 2): fail('rho range')
    if a1 > m - 1 - rho: fail('alpha1 > m-1-rho')
    c = 4 * m - rho
    W0 = n * L0 - 4 * (m - pq) + rho
    W = e * L0 - c
    if W != W0 + pq * (L0 - 4): fail('W identity')
    if need_W_neg and not (W < 0): fail(f'W not negative: {W}')
    return dict(L=L0, n=n, e=e, m=m, rho=rho, aq=aq, pq=pq, W0=W0, W=W)

# ---------------- 1. full enumeration + key set ----------------
def step_full_list(deep_python=False):
    print('=== 1. full 13,221,060-row list, SHA-256, key scan ===', flush=True)
    gz = os.path.join(DATA, 'q4_L40_sigs.txt.gz')
    if sha256_file(gz) != GZIP_SHA: fail('gzip sha256 mismatch')
    h = hashlib.sha256(); nb = 0
    with gzip.open(gz, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b); nb += len(b)
    if h.hexdigest() != FULL_SHA: fail(f'decompressed sha {h.hexdigest()}')
    if nb != FULL_BYTES: fail(f'decompressed bytes {nb}')
    print(f'FULL_GZIP_SHA={GZIP_SHA} FULL_SHA={FULL_SHA} bytes={nb}', flush=True)
    # exact Python scan: row count, identities, distinct key set, lp-survivor filter
    all_keys = set(); nrows = 0
    surv_keys = set()
    for ln in open(os.path.join(DATA, 'q4_L40_survkeys.jsonl')):
        if not ln.strip(): continue
        rec = json.loads(ln)
        if rec.get('fail'): fail('survkey marked fail')
        k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
        if k in surv_keys: fail('duplicate survkey')
        surv_keys.add(k)
    if len(surv_keys) != SURV_KEYS: fail(f'surv keys {len(surv_keys)}')
    if sha256_file(os.path.join(DATA, 'q4_L40_survkeys.jsonl')) != SURVKEYS_SHA:
        fail('survkeys sha')
    lp_tmp = os.path.join(WORK, 'lp_surv_recomputed.txt')
    os.makedirs(WORK, exist_ok=True)
    out = open(lp_tmp, 'w')
    with gzip.open(gz, 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            v = parse_ints(ln)
            nrows += 1
            validate_q4_row(v)
            k = q4_key(v)
            all_keys.add(k)
            if k in surv_keys:
                out.write(ln)
    out.close()
    if nrows != FULL_ROWS: fail(f'rows {nrows}')
    if len(all_keys) != KEYS: fail(f'distinct keys {len(all_keys)}')
    if surv_keys - all_keys: fail('survkey not in full list keys')
    saved_lp = os.path.join(DATA, 'q4_L40_lp_surv.txt')
    if sha256_file(lp_tmp) != LP_SURV_SHA: fail('recomputed lp_surv sha')
    if subprocess.run(['cmp', '-s', lp_tmp, saved_lp]).returncode != 0:
        fail('recomputed lp_surv differs from saved')
    print(f'FULL_ROWS={nrows} DISTINCT_KEYS={len(all_keys)} LP_SURV_FILTER_BYTE_IDENTICAL=1', flush=True)
    return all_keys, surv_keys

# ---------------- 2. exact Fraction certificate chain ----------------
def load_rows_file(path, expected_count, validate=True, need_W_neg=False):
    rows = []
    for ln in open(path):
        if not ln.strip(): continue
        v = parse_ints(ln)
        if validate: validate_q4_row(v, need_W_neg=need_W_neg)
        rows.append(v)
    if len(rows) != expected_count: fail(f'{path} rows {len(rows)} != {expected_count}')
    if len(set(rows)) != len(rows): fail(f'{path} duplicate rows')
    return rows

def step_reduction(all_keys, surv_keys, workers=2):
    print('=== 2. LP / sharpened-window / width exact Fraction chain ===', flush=True)
    # -- LP certificates (exact Fraction) --
    lp_cert_keys = set(); recs = []
    with gzip.open(os.path.join(DATA, 'q4_L40_farkas.jsonl.gz'), 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln)
            if rec.get('q') != 4: fail('LP cert q')
            if len(rec['alpha']) != 3 or len(rec['p']) != 3: fail('LP cert shape')
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
            if k in lp_cert_keys: fail('duplicate LP cert key')
            if k not in all_keys: fail('LP cert key not in full list')
            lp_cert_keys.add(k)
            recs.append(rec)
    if len(recs) != LP_CERTS: fail(f'LP cert count {len(recs)}')
    if sha256_file(os.path.join(DATA, 'q4_L40_farkas.jsonl.gz')) != LP_CERT_SHA: fail('LP cert sha')
    bad = 0
    for rec in recs:
        ok, info = vfr.verify_cert(rec)
        if not ok: fail(f'LP cert bad {rec["alpha"]} {rec["p"]} {rec["aq"]}: {info}')
    if lp_cert_keys & surv_keys: fail('LP cert / survivor overlap')
    if lp_cert_keys | surv_keys != all_keys: fail('LP partition not exhaustive')
    print(f'LP_CERTS={len(recs)} exact_Fraction_bad=0 SURV_KEYS={len(surv_keys)} partition_exhaustive=1', flush=True)
    # -- LP-survivor rows --
    lp_rows = load_rows_file(os.path.join(DATA, 'q4_L40_lp_surv.txt'), LP_SURV_ROWS)
    if sha256_file(os.path.join(DATA, 'q4_L40_lp_surv.txt')) != LP_SURV_SHA: fail('lp_surv sha')
    if {q4_key(v) for v in lp_rows} != surv_keys: fail('lp_surv keys != survkeys')
    lp_full_keys = {q4_full_key(v) for v in lp_rows}
    if len(lp_full_keys) != LP_SURV_ROWS: fail('lp_surv full-key collision')
    lp_set = set(lp_rows)
    # -- sharpened-window certificates --
    sharp_cert_keys = set(); nsharp = 0
    with gzip.open(os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz'), 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln); nsharp += 1
            if rec.get('q') != 4 or rec.get('L') != 40: fail('sharp cert q/L')
            if len(rec['alpha']) != 3 or len(rec['p']) != 3: fail('sharp cert shape')
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
            if k in sharp_cert_keys: fail('duplicate sharp cert')
            if k not in lp_full_keys: fail('sharp cert not in lp_surv')
            ok, info = vsr.verify_cert(rec, lp_full_keys)
            if not ok: fail(f'sharp cert bad {k}: {info}')
            sharp_cert_keys.add(k)
    if nsharp != SHARP_CERTS or len(sharp_cert_keys) != SHARP_CERTS: fail('sharp cert count')
    if sha256_file(os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz')) != SHARP_CERT_SHA: fail('sharp cert sha')
    sharp_rows = load_rows_file(os.path.join(DATA, 'q4_L40_sharp_feasible.txt'), SHARP_FEAS)
    if sha256_file(os.path.join(DATA, 'q4_L40_sharp_feasible.txt')) != SHARP_FEAS_SHA: fail('sharp feas sha')
    for v in sharp_rows:
        if v not in lp_set: fail('sharp feasible row not in lp_surv')
    sharp_feas_keys = {q4_full_key(v) for v in sharp_rows}
    if len(sharp_feas_keys) != SHARP_FEAS: fail('sharp feas key collision')
    if sharp_cert_keys & sharp_feas_keys: fail('sharp overlap')
    if sharp_cert_keys | sharp_feas_keys != lp_full_keys: fail('sharp partition not exhaustive')
    print(f'SHARP_CERTS={nsharp} exact_Fraction_bad=0 SHARP_FEAS={len(sharp_rows)} partition_exhaustive=1', flush=True)
    # -- width certificates --
    width_cert_keys = set(); nwidth = 0
    with gzip.open(os.path.join(DATA, 'q4_L40_width_farkas.jsonl.gz'), 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln); nwidth += 1
            if rec.get('q') != 4 or rec.get('L') != 40: fail('width cert q/L')
            if len(rec['alpha']) != 3 or len(rec['p']) != 3: fail('width cert shape')
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
            if k in width_cert_keys: fail('duplicate width cert')
            if k not in sharp_feas_keys: fail('width cert not in sharp_feas')
            ok, info = vsr.verify_cert(rec, sharp_feas_keys)
            if not ok: fail(f'width cert bad {k}: {info}')
            width_cert_keys.add(k)
    if nwidth != WIDTH_CERTS: fail('width cert count')
    if sha256_file(os.path.join(DATA, 'q4_L40_width_farkas.jsonl.gz')) != WIDTH_CERT_SHA: fail('width cert sha')
    sharp_set = set(sharp_rows)
    width_rows = load_rows_file(os.path.join(DATA, 'q4_L40_width_feasible.txt'), WIDTH_FEAS, need_W_neg=True)
    if sha256_file(os.path.join(DATA, 'q4_L40_width_feasible.txt')) != WIDTH_FEAS_SHA: fail('width feas sha')
    stats = []
    for v in width_rows:
        if v not in sharp_set: fail('width feasible row not in sharp_feas')
        stats.append(validate_q4_row(v, need_W_neg=True))
    width_feas_keys = {q4_full_key(v) for v in width_rows}
    if len(width_feas_keys) != WIDTH_FEAS: fail('width feas key collision')
    if width_cert_keys & width_feas_keys: fail('width overlap')
    if width_cert_keys | width_feas_keys != sharp_feas_keys: fail('width partition not exhaustive')
    pq_vals = sorted({x['pq'] for x in stats})
    w_lo = min(x['W'] for x in stats); w_hi = max(x['W'] for x in stats)
    if pq_vals != WIDTH_PQ: fail(f'width pq {pq_vals}')
    if [w_lo, w_hi] != WIDTH_W_RANGE: fail(f'width W range {[w_lo, w_hi]}')
    wf = os.path.join(DATA, 'q4_L40_width_fail.txt')
    if os.path.getsize(wf) != 0 or sha256_file(wf) != WIDTH_FAIL_SHA: fail('width_fail not empty')
    print(f'WIDTH_CERTS={nwidth} exact_Fraction_bad=0 WIDTH_FEAS={len(width_rows)} '
          f'partition_exhaustive=1 pq={pq_vals} W_range=[{w_lo},{w_hi}]', flush=True)
    return width_rows

# ---------------- 3. repTab bound ----------------
def step_rep_bound():
    print('=== 3. repTab saturation bound (exact Python ints) ===', flush=True)
    p = subprocess.run([sys.executable, os.path.join(SRC, 'check_rep_bound.py'),
                        os.path.join(DATA, 'q4_L40_width_feasible.txt')],
                       capture_output=True, text=True)
    if p.returncode != 0: fail('rep bound failed: ' + p.stdout[-300:] + p.stderr[-300:])
    m = re.search(r'REP_BOUND checked=(\d+) rows=(\d+) max_entry=(\d+) cap=(\d+)', p.stdout)
    if not m: fail('rep bound output')
    ch, rows, mx, cap = map(int, m.groups())
    if (ch, rows, mx, cap) != (REP_CHECKED, WIDTH_FEAS, REP_MAX, REP_CAP): fail('rep bound mismatch')
    if 'REP_BOUND_OK' not in p.stdout: fail('rep bound not ok')
    print(f'REP_BOUND checked={ch} rows={rows} max_entry={mx} cap={cap} ok=1', flush=True)

# ---------------- 4. search wall / state ----------------
def parse_search_log_simple(path):
    rows = {}; done = None
    with open(path) as f:
        for ln in f:
            ln = ln.rstrip('\n')
            if not ln: continue
            if ln.startswith('ROW '):
                t = ln.split()
                if len(t) != 6: fail(f'bad ROW line in {path}')
                i = int(t[1])
                kv = {}
                for x in t[2:]:
                    k, v = x.split('='); kv[k] = int(v)
                if set(kv) != {'nodes', 'leaves', 'valid', 'found'}: fail('ROW fields')
                if i in rows: fail(f'duplicate ROW {i} in {path}')
                rows[i] = kv
            elif ln.startswith('DONE '):
                if done is not None: fail(f'duplicate DONE in {path}')
                t = ln.split(); done = {}
                for x in t[1:]:
                    k, v = x.split('='); done[k] = int(v)
            else:
                fail(f'bad search log line in {path}: {ln[:60]}')
    if done is None: fail(f'missing DONE in {path}')
    return rows, done

def parse_shard_log(path, start, end):
    rows, done = parse_search_log_simple(path)
    if sorted(rows) != list(range(start, end)): fail(f'shard rows {path}')
    if done.get('start') != start or done.get('end') != end or done.get('rows') != end - start:
        fail(f'shard DONE range {path}')
    if done.get('q') != 4 or done.get('mode') != 1: fail(f'shard DONE q/mode {path}')
    if done.get('leaves') != 0 or done.get('valid') != 0 or done.get('found') != 0:
        fail(f'nonzero shard totals {path}')
    for k in ('nodes', 'leaves', 'valid', 'found'):
        if sum(v[k] for v in rows.values()) != done[k]: fail(f'shard DONE {k} mismatch {path}')
    for i, v in rows.items():
        if v['nodes'] < 0 or v['leaves'] != 0 or v['valid'] != 0 or v['found'] != 0:
            fail(f'nonzero row leaf/valid/found {path} row {i}')
    return rows, done

def step_search(saved_only_state=True):
    print('=== 4. exact level-freezing search wall / completion state ===', flush=True)
    sd = os.path.join(RES, 'search_shards')
    specs = {}
    for si in range(TOTAL_SHARDS):
        st = si * SHARD_SIZE; en = min(SEARCH_ROWS, st + SHARD_SIZE)
        specs[si] = (st, en)
    global_rows = {}
    present = {}
    for fn in sorted(os.listdir(sd)):
        m = re.match(r'^shard_(\d+)_(\d+)_(\d+)\.log$', fn)
        if not m: fail(f'unexpected file in search_shards: {fn}')
        if fn == 'shard_00_0_40.log':
            # shard 00 is the stitched residual shard, checked at the complete-state step
            continue
        si, st, en = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if si not in specs or specs[si] != (st, en): fail(f'noncanonical shard name {fn}')
        rows, done = parse_shard_log(os.path.join(sd, fn), st, en)
        if si in present: fail('duplicate shard index')
        for i, v in rows.items():
            if i in global_rows: fail('overlapping shard row coverage')
            global_rows[i] = v
        present[si] = (st, en, done['nodes'], sha256_file(os.path.join(sd, fn)))
    saved_global = set(global_rows)
    if saved_global != set(range(*SAVED_COMPLETED_RANGE)):
        fail(f'saved shard row coverage {min(saved_global)}..{max(saved_global)} n={len(saved_global)}')
    if len(present) != SAVED_SHARDS: fail(f'saved shards {len(present)}')
    saved_nodes = sum(done_nodes for (_, _, done_nodes, _) in present.values())
    if saved_nodes != SAVED_NODES: fail(f'saved nodes {saved_nodes}')
    h = hashlib.sha256()
    for i in sorted(saved_global):
        v = global_rows[i]
        h.update(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n'.encode())
    if h.hexdigest() != SAVED_PARTIAL_SHA: fail(f'saved partial sha {h.hexdigest()}')
    # verify per-shard manifest
    man_path = os.path.join(RES, 'search_shards_manifest.json')
    if os.path.exists(man_path):
        man = json.load(open(man_path))
        if len(man) != SAVED_SHARDS: fail('shard manifest count')
        for fn, hh in man.items():
            if sha256_file(os.path.join(sd, fn)) != hh: fail(f'shard manifest mismatch {fn}')
        print(f'SHARD_MANIFEST_OK files={len(man)} sha256={sha256_file(man_path)}', flush=True)
    print(f'SAVED_PARTIAL_WALL completed_rows={len(saved_global)}/{SEARCH_ROWS} '
          f'completed_shards={len(present)}/{TOTAL_SHARDS} nodes={saved_nodes} '
          f'leaves=0 valid=0 found=0 canonical_partial_sha256={SAVED_PARTIAL_SHA} '
          f'residual_rows={SEARCH_ROWS - len(saved_global)}', flush=True)
    # extension rows from search_residual/rows/
    ext = {}
    rd = os.path.join(HERE, 'search_residual', 'rows')
    if os.path.isdir(rd):
        for fn in sorted(os.listdir(rd)):
            m = re.match(r'^row_(\d+)\.log$', fn)
            if not m: continue
            i = int(m.group(1))
            if i not in range(0, 40): fail(f'unexpected extension row {i}')
            rows, done = parse_search_log_simple(os.path.join(rd, fn))
            if sorted(rows) != [i]: fail(f'row log indices {fn}')
            if done.get('q') != 4 or done.get('mode') != 1 or done.get('rows') != 1 \
               or done.get('start') != i or done.get('end') != i + 1:
                fail(f'row log DONE {fn}')
            if done.get('leaves') != 0 or done.get('valid') != 0 or done.get('found') != 0:
                fail(f'nonzero row totals {fn}')
            if i in global_rows: fail(f'extension duplicates saved row {i}')
            v = rows[i]
            if done['nodes'] != v['nodes']: fail(f'row log node sum {fn}')
            if v['leaves'] != 0 or v['valid'] != 0 or v['found'] != 0: fail(f'nonzero row leaf {fn}')
            ext[i] = v
    all_rows = dict(global_rows); all_rows.update(ext)
    all_nodes = sum(v['nodes'] for v in all_rows.values())
    missing = sorted(set(range(SEARCH_ROWS)) - set(all_rows))
    h2 = hashlib.sha256()
    for i in sorted(all_rows):
        v = all_rows[i]
        h2.update(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n'.encode())
    psha2 = h2.hexdigest()
    print(f'CURRENT_STATE completed_rows={len(all_rows)}/{SEARCH_ROWS} '
          f'completed_shards={len(present) + (1 if not missing else 0)}/{TOTAL_SHARDS} '
          f'nodes={all_nodes} leaves=0 valid=0 found=0 '
          f'partial_row_sha256={psha2} residual_rows={len(missing)} '
          f'residual_min={missing[0] if missing else None} residual_max={missing[-1] if missing else None}', flush=True)
    if len(ext) > 0 and len(ext) < 40:
        print(f'EXTENSION_SAVED rows={len(ext)}/40 nodes={sum(v["nodes"] for v in ext.values())} '
              f'rows={sorted(ext)}', flush=True)
    if missing:
        print('STATUS: D8_Q4_L40_PARTIAL_WALL_ONLY (NOT an exclusion; residual rows remain)', flush=True)
        return dict(completed_rows=len(all_rows), nodes=all_nodes, residual=len(missing),
                    partial_sha=psha2, complete=False)
    # complete: verify stitched shard 00 if present and build canonical log
    all_nodes = sum(v['nodes'] for v in all_rows.values())
    canon = []
    for i in range(SEARCH_ROWS):
        v = all_rows[i]
        canon.append(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n')
    canon.append(f'DONE q=4 mode=1 rows={SEARCH_ROWS} nodes={all_nodes} leaves=0 valid=0 found=0\n')
    canon_bytes = ''.join(canon).encode()
    csha = sha256_bytes(canon_bytes)
    s00 = os.path.join(sd, 'shard_00_0_40.log')
    if os.path.exists(s00):
        rows0, done0 = parse_shard_log(s00, 0, 40)
        for i in range(0, 40):
            if rows0[i] != all_rows[i]: fail('stitched shard 00 row counts differ')
        if done0['nodes'] != sum(all_rows[i]['nodes'] for i in range(0, 40)):
            fail('stitched shard 00 nodes')
    else:
        fail('missing stitched shard_00_0_40.log')
    print(f'SEARCH_COMPLETE rows={SEARCH_ROWS} shards={TOTAL_SHARDS} nodes={all_nodes} '
          f'leaves=0 valid=0 found=0 canonical_search_sha256={csha}', flush=True)
    print(f'STATUS: D8_Q4_L40_EXCLUDED canonical_complete_sha256={csha}', flush=True)
    return dict(completed_rows=SEARCH_ROWS, nodes=all_nodes, residual=0, complete=True,
                canonical_sha=csha)

# ---------------- 5. positive controls ----------------
def step_controls(rerun=False):
    print('=== 5. positive controls (pruned vs unpruned) ===', flush=True)
    if sha256_file(os.path.join(DATA, 'q4_controls_exhaustive_m5_m10.txt')) != CONTROLS_SHA:
        fail('controls input sha')
    if sha256_file(os.path.join(DATA, 'q4_controls_random_m11_40.txt')) != RANDOM_CONTROLS_SHA:
        fail('random controls input sha')
    for name, nrows, exp0, exp1, expvalid in (
            ('controls', CONTROLS_ROWS, CONTROLS_M0, CONTROLS_M1, CONTROLS_VALID),
            ('controls_random', RANDOM_ROWS, RANDOM_M0, RANDOM_M1, RANDOM_VALID)):
        p0 = os.path.join(RES, name + '_mode0.log')
        p1 = os.path.join(RES, name + '_mode1.log')
        r0, d0 = parse_search_log_simple(p0)
        r1, d1 = parse_search_log_simple(p1)
        if len(r0) != nrows or len(r1) != nrows: fail(f'{name} row count')
        if sorted(r0) != list(range(nrows)) or sorted(r1) != list(range(nrows)): fail(f'{name} indices')
        eq = 0; pos = 0
        for i in range(nrows):
            if r0[i]['valid'] != r1[i]['valid'] or r0[i]['found'] != r1[i]['found']:
                fail(f'{name} pruned/unpruned mismatch row {i}')
            eq += 1
            if r1[i]['valid'] > 0: pos += 1
            if r1[i]['found'] != 0 or r0[i]['found'] != 0: fail(f'{name} found nonzero')
        if pos != nrows: fail(f'{name} not all rows valid-positive ({pos}/{nrows})')
        for mode, d, exp in ((0, d0, exp0), (1, d1, exp1)):
            got = (d.get('nodes'), d.get('leaves'), d.get('valid'), d.get('found'))
            if got != exp: fail(f'{name} mode{mode} totals {got} != {exp}')
        if d0.get('q') != 4 or d0.get('mode') != 0 or d1.get('q') != 4 or d1.get('mode') != 1:
            fail(f'{name} DONE header')
        if d1['valid'] != expvalid: fail(f'{name} valid {d1["valid"]}')
        if rerun:
            inp = os.path.join(DATA, 'q4_controls_exhaustive_m5_m10.txt' if name == 'controls'
                               else 'q4_controls_random_m11_40.txt')
            for mode, path in ((0, p0), (1, p1)):
                p = subprocess.run([os.path.join(BUILD, 'search_q4'), '4', str(mode), '0', str(nrows), inp],
                                   capture_output=True, text=True)
                if p.returncode != 0: fail(f'{name} rerun mode {mode} failed')
                if p.stdout != open(path).read(): fail(f'{name} rerun mode {mode} not byte-identical')
        print(f'{name.upper()} rows={nrows} row_equal=1 all_valid_positive=1 '
              f'mode0={tuple(d0[k] for k in ("nodes","leaves","valid","found"))} '
              f'mode1={tuple(d1[k] for k in ("nodes","leaves","valid","found"))} '
              f'rerun_byte_identical={1 if rerun else 0}', flush=True)

def step_regen_inputs():
    print('=== 6. regenerate control inputs (byte-identical) ===', flush=True)
    os.makedirs(WORK, exist_ok=True)
    c = os.path.join(WORK, 'controls_regen.txt')
    p = subprocess.run([sys.executable, os.path.join(SRC, 'gen_q4_controls.py'), c, '10'],
                       capture_output=True, text=True)
    if p.returncode != 0: fail('regen controls failed')
    if sha256_file(c) != CONTROLS_SHA: fail('regen controls sha mismatch')
    r = os.path.join(WORK, 'random_controls_regen.txt')
    p = subprocess.run([sys.executable, os.path.join(SRC, 'gen_q4_random_controls.py'), r],
                       capture_output=True, text=True)
    if p.returncode != 0: fail('regen random controls failed')
    if sha256_file(r) != RANDOM_CONTROLS_SHA: fail('regen random controls sha mismatch')
    shutil.rmtree(WORK, ignore_errors=True)
    print(f'CONTROLS_REGEN_BYTE_IDENTICAL=1 controls_sha={CONTROLS_SHA} random_sha={RANDOM_CONTROLS_SHA}', flush=True)

def step_rerun_enum():
    print('=== 7. re-run fast canonical enumerator and compare ===', flush=True)
    os.makedirs(WORK, exist_ok=True)
    out = os.path.join(WORK, 'canon_L40.txt')
    p = subprocess.run([os.path.join(BUILD, 'enum_signatures_fast'), '4', '40', out],
                       capture_output=True, text=True)
    if p.returncode != 0: fail('enum rerun failed: ' + p.stderr[-300:])
    h = sha256_file(out)
    if h != FULL_SHA: fail(f'enum rerun sha {h}')
    n = 0; h2 = hashlib.sha256()
    with gzip.open(os.path.join(DATA, 'q4_L40_sigs.txt.gz'), 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h2.update(b)
    if h2.hexdigest() != FULL_SHA: fail('saved decompressed sha')
    print(f'ENUM_RERUN rows={FULL_ROWS} sha256={h} byte_identical_to_saved=1', flush=True)
    os.remove(out)
    shutil.rmtree(WORK, ignore_errors=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rerun-controls', action='store_true')
    ap.add_argument('--rerun-enum', action='store_true')
    ap.add_argument('--regen-inputs', action='store_true')
    ap.add_argument('--skip-slow', action='store_true', help='skip Python full-row scan and Fraction certs (quick pins)')
    args = ap.parse_args()
    t0 = time.time()
    if args.skip_slow:
        print('=== quick pins only ===')
        for f, exp in [('q4_L40_farkas.jsonl.gz', LP_CERT_SHA),
                       ('q4_L40_sharp_farkas.jsonl.gz', SHARP_CERT_SHA),
                       ('q4_L40_width_farkas.jsonl.gz', WIDTH_CERT_SHA),
                       ('q4_L40_lp_surv.txt', LP_SURV_SHA),
                       ('q4_L40_sharp_feasible.txt', SHARP_FEAS_SHA),
                       ('q4_L40_width_feasible.txt', WIDTH_FEAS_SHA),
                       ('q4_L40_survkeys.jsonl', SURVKEYS_SHA),
                       ('q4_L40_width_fail.txt', WIDTH_FAIL_SHA),
                       ('q4_controls_exhaustive_m5_m10.txt', CONTROLS_SHA),
                       ('q4_controls_random_m11_40.txt', RANDOM_CONTROLS_SHA)]:
            got = sha256_file(os.path.join(DATA, f))
            if got != exp: fail(f'{f} sha {got}')
            print(f'SHA_OK {f} {got}')
        if sha256_file(os.path.join(DATA, 'q4_L40_sigs.txt.gz')) != GZIP_SHA: fail('gzip sha')
        print(f'SHA_OK q4_L40_sigs.txt.gz {GZIP_SHA}')
    else:
        all_keys, surv_keys = step_full_list()
        step_reduction(all_keys, surv_keys)
        step_rep_bound()
    if args.regen_inputs:
        step_regen_inputs()
    if args.rerun_enum:
        step_rerun_enum()
    step_controls(args.rerun_controls)
    state = step_search()
    print(f'D8_VERIFY_TIME={time.time()-t0:.1f}s', flush=True)
    if state.get('complete'):
        print(f'D8_Q4_L40_VERIFY_PASSED COMPLETE_EXCLUSION canonical_sha256={state["canonical_sha"]}', flush=True)
    else:
        print(f'D8_Q4_L40_PARTIAL_WALL_VERIFIED residual_rows={state["residual"]} '
              f'completed_rows={state["completed_rows"]} nodes={state["nodes"]}', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())

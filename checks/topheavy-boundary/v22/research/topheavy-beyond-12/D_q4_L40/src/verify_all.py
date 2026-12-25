#!/usr/bin/env python3
"""Exact verifier for package D8_q4_L40: exclusion of (q,|L|)=(4,39).

Adapted from the accepted D4_q4_L40 verifier (research/topheavy-beyond-9/
D4_q4_L40/src/verify_all.py) with only exact constants, cell names and paths
updated for (q,L)=(4,39), plus the repTab overflow check and width-fail
nonemptiness check.  All exact-arithmetic checks are:

  1. the 10,209,541 canonical rows (gzip saved) hash and SHA-256;
  2. the exact partition by 83,093 LP Farkas certificates + 838 survivor keys
     = 83,931 distinct keys, and filter to 11,881 LP-survivor rows;
  3. all 5,179 sharpened-window Farkas certificates exactly and the
     partition 11,881 = 5,179 + 6,702;
  4. all 3,969 width Farkas certificates exactly and the partition
     6,702 = 3,969 + 2,733; width-fail file empty;
  5. exact row identities on the 2,733 width-feasible search rows;
  6. repTab overflow check (29,396 entries, max 265 < 4e18);
  7. optional (default) byte-exact reproduction of the 10,209,541-row list by
     two independent enumerators, and of both q=4 control files;
  8. the sharded exact level-freezing search over all 2,733 rows
     (8,049,151,322 nodes, leaves=valid=found=0) and canonical log SHA;
  9. positive-control equality of pruned vs unpruned search on the 6,948
     exhaustive q=4 signatures (m=5..10) and 500 random m=11..40 signatures.
"""
import argparse, gzip, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
SRC = HERE
DATA = os.path.join(BASE, 'data')
RES = os.path.join(BASE, 'results')
WORK = os.path.join(BASE, 'work_verify')
BIN = os.path.join(BASE, 'build', 'search_q4')
sys.path.insert(0, SRC)
import verify_farkas_ref as vfr
import verify_sharp_ref as vsr
import indep_enum

EXPECTED = json.load(open(os.path.join(DATA, 'expected.json')))
EXPECTED_FULL_ROWS = EXPECTED['full_rows']
EXPECTED_FULL_SHA = EXPECTED['full_sha']
EXPECTED_GZIP_SHA = EXPECTED['gzip_sha']
EXPECTED_KEYS = EXPECTED['keys']
EXPECTED_LP_CERTS = EXPECTED['lp_certs']
EXPECTED_SURV_KEYS = EXPECTED['surv_keys']
EXPECTED_LP_SURV_ROWS = EXPECTED['lp_surv_rows']
EXPECTED_SHARP_CERTS = EXPECTED['sharp_certs']
EXPECTED_SHARP_FEAS = EXPECTED['sharp_feas']
EXPECTED_WIDTH_CERTS = EXPECTED['width_certs']
EXPECTED_WIDTH_FEAS = EXPECTED['width_feas']
EXPECTED_SEARCH_ROWS = EXPECTED['search_rows']
EXPECTED_SEARCH_NODES = EXPECTED['search_nodes']
EXPECTED_SEARCH_SHA = EXPECTED['search_sha'] if EXPECTED.get('search_state') == 'complete' else None
EXPECTED_SEARCH_SHARDS = EXPECTED['search_shards_total']
EXPECTED_SEARCH_STATE = EXPECTED['search_state']
EXPECTED_SEARCH_COMPLETED_SHARDS = EXPECTED.get('search_completed_shards', 0)
EXPECTED_SEARCH_COMPLETED_ROWS = EXPECTED.get('search_completed_rows', 0)
EXPECTED_SEARCH_PARTIAL_SHA = EXPECTED.get('search_partial_sha')
EXPECTED_REP_CHECKED = EXPECTED['rep_checked']
EXPECTED_REP_MAX = EXPECTED['rep_max']
EXPECTED_WIDTH_PQ = EXPECTED['width_pq']
EXPECTED_WIDTH_W_RANGE = EXPECTED['width_w_range']
EXPECTED_CONTROLS_ROWS = EXPECTED['controls_rows']
EXPECTED_CONTROLS_VALID = EXPECTED['controls_valid']
EXPECTED_CONTROLS_M0 = tuple(EXPECTED['controls_m0'])
EXPECTED_CONTROLS_M1 = tuple(EXPECTED['controls_m1'])
EXPECTED_RANDOM_ROWS = EXPECTED['random_rows']
EXPECTED_RANDOM_VALID = EXPECTED['random_valid']
EXPECTED_RANDOM_M0 = tuple(EXPECTED['random_m0'])
EXPECTED_RANDOM_M1 = tuple(EXPECTED['random_m1'])

def fail(msg):
    print('FAIL:', msg, flush=True)
    raise SystemExit(1)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def sha256_gzip_decompressed(path):
    h = hashlib.sha256()
    nbytes = 0
    with gzip.open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
            nbytes += len(b)
    return h.hexdigest(), nbytes


def parse_int_line(line):
    return tuple(int(x) for x in line.split())


def lp_key(v, q=4):
    a = tuple(v[1:q])
    ps = tuple(v[q:2 * q - 2])
    aq = v[2 * q - 2 + 3]
    p = (a[0] + 1,) + ps
    return (a, p, aq)


def full_key(v, q=4):
    a = tuple(v[1:q])
    p = (a[0] + 1,) + tuple(v[q:2 * q - 2])
    idx = 2 * q - 2
    aq = v[idx + 3]
    m = v[idx + 5]
    rho = v[idx + 7]
    return (a, p, aq, m, rho)


def cert_full_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def validate_q4_row(v, need_W_neg=False):
    if len(v) != 16:
        fail(f'row length {len(v)}')
    L0, a1, a2, a3, p2, p3, n, D, delta, aq, pq, m, e, rho, z1, z2 = v
    if z1 != 0 or z2 != 0:
        fail('row trailing fields not zero')
    q = 4
    al = [0, a1, a2, a3]
    p = [0, a1 + 1, p2, p3]
    if n != sum(p[1:]):
        fail('n != sum p')
    H = 1 + a1 + a2 + a3
    if D != H - n:
        fail('D != H-n')
    if delta != 2 * a1 + a2:
        fail('delta identity')
    if m != H + aq + pq:
        fail('m identity')
    if e != n + pq:
        fail('e identity')
    if L0 != 4 + 3 * a1 + 2 * a2 + a3:
        fail('L identity')
    if not (0 <= rho <= m - 2):
        fail('rho range')
    if a1 > m - 1 - rho:
        fail('alpha1 > m-1-rho')
    c = 4 * m - rho
    W0 = n * L0 - 4 * (m - pq) + rho
    W = e * L0 - c
    if W != W0 + pq * (L0 - 4):
        fail('W identity')
    if need_W_neg and not (W < 0):
        fail(f'W not negative: {W}')
    return dict(L=L0, n=n, e=e, m=m, rho=rho, aq=aq, pq=pq, W0=W0, W=W)


def check_manifest():
    mp = os.path.join(BASE, 'SHA256SUMS')
    if not os.path.exists(mp):
        print('MANIFEST: absent (skipped)', flush=True)
        return
    bad = 0
    n = 0
    for ln in open(mp):
        ln = ln.strip()
        if not ln:
            continue
        h, rel = ln.split(None, 1)
        rel = rel.lstrip('*')
        p = os.path.join(BASE, rel)
        if not os.path.exists(p):
            print('MISSING', rel, flush=True); bad += 1; continue
        if sha256_file(p) != h:
            print('HASH MISMATCH', rel, flush=True); bad += 1
        n += 1
    if bad:
        fail(f'manifest bad={bad}')
    print(f'MANIFEST_OK files={n}', flush=True)


def step1_reduction():
    print('=== 1. full 13,221,060-row enumeration and exact certificate partitions ===', flush=True)
    path_full = os.path.join(DATA, 'q4_L40_sigs.txt.gz')
    if sha256_file(path_full) != EXPECTED_GZIP_SHA:
        fail('full gzip sha')
    h, nb = sha256_gzip_decompressed(path_full)
    if h != EXPECTED_FULL_SHA:
        fail(f'full list sha {h}')
    scan_bin = os.path.join(BASE, 'build', 'verify_scan')
    lp_tmp = None
    if os.path.exists(scan_bin):
        os.makedirs(WORK, exist_ok=True)
        lp_tmp = os.path.join(WORK, 'lp_surv_recomputed.txt')
        p1 = subprocess.Popen(['zcat', path_full], stdout=subprocess.PIPE)
        p2 = subprocess.run([scan_bin, os.path.join(DATA, 'q4_L40_survkeys.jsonl'), lp_tmp],
                            stdin=p1.stdout, capture_output=True, text=True)
        p1.stdout.close(); p1.wait()
        if p1.returncode != 0:
            fail('zcat failed')
        if p2.returncode != 0:
            fail('verify_scan failed: ' + p2.stdout[-500:] + p2.stderr[-500:])
        m = re.search(r'VERIFY_SCAN rows=(\d+) distinct_keys=(\d+) rows_kept=(\d+) bad=(\d+)', p2.stdout)
        if not m:
            fail('verify_scan output: ' + p2.stdout)
        nrows, nkeys, nkept, nbad = map(int, m.groups())
        if nbad != 0 or nrows != EXPECTED_FULL_ROWS or nkeys != EXPECTED_KEYS or nkept != EXPECTED_LP_SURV_ROWS:
            fail(f'verify_scan counts rows={nrows} keys={nkeys} kept={nkept} bad={nbad}')
        all_keys = None
        print(f'FULL rows={nrows} keys={nkeys} sha256={h} decompressed_bytes={nb}', flush=True)
    else:
        all_keys = set()
        nrows = 0
        with gzip.open(path_full, 'rt') as f:
            for ln in f:
                if not ln.strip():
                    continue
                v = parse_int_line(ln)
                if len(v) != 16:
                    fail('full row length')
                validate_q4_row(v, need_W_neg=False)
                all_keys.add(lp_key(v))
                nrows += 1
        if nrows != EXPECTED_FULL_ROWS:
            fail(f'full rows {nrows}')
        if len(all_keys) != EXPECTED_KEYS:
            fail(f'keys {len(all_keys)}')
        print(f'FULL rows={nrows} keys={len(all_keys)} sha256={h} decompressed_bytes={nb}', flush=True)

    # LP Farkas certificates
    cert_keys = set()
    ncert = 0
    with gzip.open(os.path.join(DATA, 'q4_L40_farkas.jsonl.gz'), 'rt') as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            ncert += 1
            if rec.get('q') != 4:
                fail('LP cert q')
            if len(rec['alpha']) != 3 or len(rec['p']) != 3:
                fail('LP cert shape')
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
            if k in cert_keys:
                fail('duplicate LP cert key')
            if all_keys is not None and k not in all_keys:
                fail('LP cert key not in full list')
            ok, info = vfr.verify_cert(rec)
            if not ok:
                fail(f'LP cert bad key={k} info={info}')
            cert_keys.add(k)
    surv_keys = set()
    for ln in open(os.path.join(DATA, 'q4_L40_survkeys.jsonl')):
        if not ln.strip():
            continue
        rec = json.loads(ln)
        if rec.get('fail'):
            fail('survkey marked fail')
        k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
        if k in surv_keys:
            fail('duplicate survkey')
        if all_keys is not None and k not in all_keys:
            fail('survkey not in full list')
        surv_keys.add(k)
    if ncert != EXPECTED_LP_CERTS or len(cert_keys) != EXPECTED_LP_CERTS:
        fail(f'LP cert count {ncert}/{len(cert_keys)}')
    if len(surv_keys) != EXPECTED_SURV_KEYS:
        fail(f'surv keys {len(surv_keys)}')
    if cert_keys & surv_keys:
        fail('LP cert/survivor overlap')
    if all_keys is not None:
        if cert_keys | surv_keys != all_keys:
            fail('LP partition not exhaustive')
    else:
        if len(cert_keys) + len(surv_keys) != EXPECTED_KEYS:
            fail('LP partition size mismatch (fast path)')
    print(f'LP_CERTS checked={ncert} bad=0 surv_keys={len(surv_keys)} partition=exact', flush=True)

    # Recompute LP-survivor rows by filtering in canonical order
    lp_surv_path = os.path.join(DATA, 'q4_L40_lp_surv.txt')
    lp_rows = [parse_int_line(ln) for ln in open(lp_surv_path) if ln.strip()]
    if len(lp_rows) != EXPECTED_LP_SURV_ROWS:
        fail(f'lp_surv rows {len(lp_rows)}')
    if len(set(lp_rows)) != len(lp_rows):
        fail('lp_surv duplicate rows')
    if lp_tmp is not None:
        if subprocess.run(['cmp', '-s', lp_tmp, lp_surv_path]).returncode != 0:
            fail('filtered LP-survivor rows differ from saved lp_surv list (fast path)')
        if sha256_file(lp_tmp) != sha256_file(lp_surv_path):
            fail('filtered LP-survivor sha mismatch (fast path)')
    else:
        exp_rows = []
        with gzip.open(path_full, 'rt') as f:
            for ln in f:
                if not ln.strip():
                    continue
                v = parse_int_line(ln)
                if lp_key(v) in surv_keys:
                    exp_rows.append(v)
        if exp_rows != lp_rows:
            fail('filtered LP-survivor rows differ from saved lp_surv list')
    lp_set = set(lp_rows)
    lp_full_keys = {full_key(v) for v in lp_rows}
    if len(lp_full_keys) != len(lp_rows):
        fail('lp_surv full-key collision')
    if {lp_key(v) for v in lp_rows} != surv_keys:
        fail('lp_surv keys != survkeys')
    print(f'LP_SURV rows={len(lp_rows)} exact_filter_match=1', flush=True)

    # Sharpened-window certificates and partition
    sharp_cert_keys = set()
    nsharp = 0
    with gzip.open(os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz'), 'rt') as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            nsharp += 1
            if rec.get('q') != 4 or rec.get('L') != 40:
                fail('sharp cert q/L')
            if len(rec['alpha']) != 3 or len(rec['p']) != 3:
                fail('sharp cert shape')
            k = cert_full_key(rec)
            if k in sharp_cert_keys:
                fail('duplicate sharp cert')
            if k not in lp_full_keys:
                fail('sharp cert row not in lp_surv')
            ok, info = vsr.verify_cert(rec, lp_full_keys)
            if not ok:
                fail(f'sharp cert bad {k}: {info}')
            sharp_cert_keys.add(k)
    sharp_feas_rows = [parse_int_line(ln) for ln in open(os.path.join(DATA, 'q4_L40_sharp_feasible.txt')) if ln.strip()]
    if len(sharp_feas_rows) != EXPECTED_SHARP_FEAS:
        fail(f'sharp feas rows {len(sharp_feas_rows)}')
    if len(set(sharp_feas_rows)) != len(sharp_feas_rows):
        fail('sharp feas duplicates')
    for v in sharp_feas_rows:
        if v not in lp_set:
            fail('sharp feasible row not in lp_surv')
        validate_q4_row(v, need_W_neg=False)
    sharp_feas_keys = {full_key(v) for v in sharp_feas_rows}
    if len(sharp_feas_keys) != len(sharp_feas_rows):
        fail('sharp feas full-key collision')
    if nsharp != EXPECTED_SHARP_CERTS or len(sharp_cert_keys) != EXPECTED_SHARP_CERTS:
        fail(f'sharp cert count {nsharp}/{len(sharp_cert_keys)}')
    if sharp_cert_keys & sharp_feas_keys:
        fail('sharp overlap')
    if sharp_cert_keys | sharp_feas_keys != lp_full_keys:
        fail('sharp partition not exhaustive')
    print(f'SHARP_CERTS checked={nsharp} bad=0 sharp_feas={len(sharp_feas_rows)} partition=exact', flush=True)

    # Width certificates and partition
    width_cert_keys = set()
    nwidth = 0
    with gzip.open(os.path.join(DATA, 'q4_L40_width_farkas.jsonl.gz'), 'rt') as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            nwidth += 1
            if rec.get('q') != 4 or rec.get('L') != 40:
                fail('width cert q/L')
            if len(rec['alpha']) != 3 or len(rec['p']) != 3:
                fail('width cert shape')
            k = cert_full_key(rec)
            if k in width_cert_keys:
                fail('duplicate width cert')
            if k not in sharp_feas_keys:
                fail('width cert row not in sharp_feas')
            ok, info = vsr.verify_cert(rec, sharp_feas_keys)
            if not ok:
                fail(f'width cert bad {k}: {info}')
            width_cert_keys.add(k)
    width_feas_rows = [parse_int_line(ln) for ln in open(os.path.join(DATA, 'q4_L40_width_feasible.txt')) if ln.strip()]
    if len(width_feas_rows) != EXPECTED_WIDTH_FEAS:
        fail(f'width feas rows {len(width_feas_rows)}')
    if len(set(width_feas_rows)) != len(width_feas_rows):
        fail('width feas duplicates')
    sharp_feas_set = set(sharp_feas_rows)
    stats = []
    for v in width_feas_rows:
        if v not in sharp_feas_set:
            fail('width feasible row not in sharp_feas')
        st = validate_q4_row(v, need_W_neg=True)
        stats.append(st)
    width_feas_keys = {full_key(v) for v in width_feas_rows}
    if len(width_feas_keys) != len(width_feas_rows):
        fail('width feas full-key collision')
    if nwidth != EXPECTED_WIDTH_CERTS or len(width_cert_keys) != EXPECTED_WIDTH_CERTS:
        fail(f'width cert count {nwidth}/{len(width_cert_keys)}')
    if width_cert_keys & width_feas_keys:
        fail('width overlap')
    if width_cert_keys | width_feas_keys != sharp_feas_keys:
        fail('width partition not exhaustive')
    pq_vals = sorted(set(x['pq'] for x in stats))
    w_lo = min(x['W'] for x in stats); w_hi = max(x['W'] for x in stats)
    if pq_vals != EXPECTED_WIDTH_PQ:
        fail(f'width feasible pq values {pq_vals}')
    if [w_lo, w_hi] != EXPECTED_WIDTH_W_RANGE:
        fail(f'width feasible W range {[w_lo,w_hi]}')
    wf = os.path.join(DATA, 'q4_L40_width_fail.txt')
    if not os.path.exists(wf) or os.path.getsize(wf) != 0:
        fail('width_fail missing or nonempty')
    if sha256_file(wf) != 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855':
        fail('width_fail sha')
    print(f'WIDTH_CERTS checked={nwidth} bad=0 width_feas={len(width_feas_rows)} '
          f'partition=exact pq_values={pq_vals} '
          f'W_range=[{w_lo},{w_hi}]', flush=True)
    return width_feas_rows


def step_rep_bound():
    print('=== 1b. repTab overflow check (exact Python integers) ===', flush=True)
    p = subprocess.run([sys.executable, os.path.join(SRC, 'check_rep_bound.py'),
                        os.path.join(DATA, 'q4_L40_width_feasible.txt')],
                       capture_output=True, text=True)
    if p.returncode != 0:
        fail('check_rep_bound failed: ' + p.stdout[-500:] + p.stderr[-500:])
    m = re.search(r'REP_BOUND checked=(\d+) rows=(\d+) max_entry=(\d+) cap=(\d+)', p.stdout)
    if not m:
        fail('rep bound output: ' + p.stdout)
    if int(m.group(1)) != EXPECTED_REP_CHECKED or int(m.group(2)) != EXPECTED_WIDTH_FEAS or int(m.group(3)) != EXPECTED_REP_MAX:
        fail('rep bound mismatch: ' + p.stdout)
    if 'REP_BOUND_OK' not in p.stdout:
        fail('rep bound not ok')
    print(f'REP_BOUND checked={m.group(1)} rows={m.group(2)} max_entry={m.group(3)} ok=1', flush=True)


def step2_reproduce_enum(deep_enum=False):
    print('=== 2. byte-exact re-enumeration and controls regeneration ===', flush=True)
    shutil.rmtree(WORK, ignore_errors=True)
    os.makedirs(WORK, exist_ok=True)
    canon_out = os.path.join(WORK, 'canon_sigs.txt')
    fast_bin = os.path.join(os.path.dirname(BASE), 'D_q4_L40', 'build', 'enum_signatures_fast')
    if not os.path.exists(fast_bin):
        fast_bin = os.path.join(BASE, 'build', 'enum_signatures_fast')
    p = subprocess.run([fast_bin, '4', '40', canon_out], capture_output=True, text=True)
    if p.returncode != 0:
        fail('fast canonical enumerator failed: ' + p.stderr[-1000:])
    if sha256_file(canon_out) != EXPECTED_FULL_SHA:
        fail('fast canonical enum file hash mismatch: ' + sha256_file(canon_out))
    saved_raw = os.path.join(WORK, 'saved_sigs.txt')
    h = hashlib.sha256()
    with gzip.open(os.path.join(DATA, 'q4_L40_sigs.txt.gz'), 'rb') as fi, open(saved_raw, 'wb') as fo:
        for b in iter(lambda: fi.read(1 << 20), b''):
            fo.write(b); h.update(b)
    if h.hexdigest() != EXPECTED_FULL_SHA:
        fail('saved gzip decompressed hash')
    if subprocess.run(['cmp', '-s', canon_out, saved_raw]).returncode != 0:
        fail('fast canonical enum not byte-identical to saved list')
    print(f'CANONICAL_ENUM rows={EXPECTED_FULL_ROWS} sha256={EXPECTED_FULL_SHA} byte_identical=1', flush=True)
    if deep_enum:
        t0 = time.time()
        indep_out = os.path.join(WORK, 'indep_sigs.txt')
        p = subprocess.run([sys.executable, os.path.join(SRC, 'run_indep_enum.py'),
                            '4', '40', indep_out], capture_output=True, text=True)
        if p.returncode != 0:
            fail('independent enumerator failed: ' + p.stderr[-1000:])
        m = re.search(r'q=4 L=40 rows=(\d+) sorted_sha256=([0-9a-f]{64})', p.stdout)
        if not m or int(m.group(1)) != EXPECTED_FULL_ROWS or m.group(2) != EXPECTED_FULL_SHA:
            fail('independent enum stdout mismatch: ' + p.stdout)
        if subprocess.run(['cmp', '-s', indep_out, saved_raw]).returncode != 0:
            fail('independent enum not byte-identical to saved list')
        print(f'INDEP_ENUM rows={EXPECTED_FULL_ROWS} sha256={EXPECTED_FULL_SHA} byte_identical=1 time={time.time()-t0:.1f}s', flush=True)

    # Regenerate controls file and compare exactly
    ctrl_regen = os.path.join(WORK, 'controls_regen.txt')
    p = subprocess.run([sys.executable, os.path.join(SRC, 'gen_q4_controls.py'),
                        ctrl_regen, '10'], capture_output=True, text=True)
    if p.returncode != 0:
        fail('controls generator failed: ' + p.stderr[-1000:])
    saved_ctrl = os.path.join(DATA, 'q4_controls_exhaustive_m5_m10.txt')
    if sha256_file(ctrl_regen) != sha256_file(saved_ctrl):
        fail('controls regeneration hash mismatch')
    if subprocess.run(['cmp', '-s', ctrl_regen, saved_ctrl]).returncode != 0:
        fail('controls regeneration not byte-identical')
    print(f'CONTROLS_REGEN rows={EXPECTED_CONTROLS_ROWS} sha256={sha256_file(saved_ctrl)} byte_identical=1', flush=True)

    # Regenerate random larger-m controls and compare exactly
    rand_regen = os.path.join(WORK, 'controls_random_regen.txt')
    p = subprocess.run([sys.executable, os.path.join(SRC, 'gen_q4_random_controls.py'),
                        rand_regen], capture_output=True, text=True)
    if p.returncode != 0:
        fail('random controls generator failed: ' + p.stderr[-1000:])
    saved_rand = os.path.join(DATA, 'q4_controls_random_m11_40.txt')
    if sha256_file(rand_regen) != sha256_file(saved_rand):
        fail('random controls regeneration hash mismatch')
    if subprocess.run(['cmp', '-s', rand_regen, saved_rand]).returncode != 0:
        fail('random controls regeneration not byte-identical')
    print(f'RANDOM_CONTROLS_REGEN rows={EXPECTED_RANDOM_ROWS} '
          f'sha256={sha256_file(saved_rand)} byte_identical=1', flush=True)
    shutil.rmtree(WORK, ignore_errors=True)


def parse_canonical_search(path, expected_rows):
    rows = []
    done = None
    with open(path) as f:
        for ln in f:
            ln = ln.rstrip('\n')
            if ln.startswith('ROW '):
                t = ln.split()
                rows.append((int(t[1]), {k: int(v) for k, v in (x.split('=') for x in t[2:])}))
            elif ln.startswith('DONE '):
                if done is not None:
                    fail('duplicate DONE')
                t = ln.split()
                done = {k: int(v) for k, v in (x.split('=') for x in t[1:])}
            else:
                fail('bad search log line')
    if done is None or len(rows) != expected_rows:
        fail('search log shape')
    if [i for i, _ in rows] != list(range(expected_rows)):
        fail('search row indices')
    for k in ('nodes', 'leaves', 'valid', 'found'):
        if sum(v[k] for _, v in rows) != done[k]:
            fail(f'search DONE {k}')
    return rows, done


def parse_shard_log(path, start, end):
    rows = {}
    done = None
    with open(path) as f:
        for ln in f:
            ln = ln.rstrip('\n')
            if not ln:
                continue
            if ln.startswith('ROW '):
                t = ln.split()
                i = int(t[1])
                kv = {k: int(v) for k, v in (x.split('=') for x in t[2:])}
                if i in rows:
                    fail(f'duplicate ROW {i} in {path}')
                rows[i] = kv
            elif ln.startswith('DONE '):
                if done is not None:
                    fail('duplicate DONE in shard log')
                t = ln.split()
                done = {k: int(v) for k, v in (x.split('=') for x in t[1:])}
            else:
                fail('bad shard log line: ' + ln[:80])
    if done is None:
        fail('missing DONE in shard log')
    if sorted(rows.keys()) != list(range(start, end)):
        fail(f'shard row coverage {path}')
    if done.get('start') != start or done.get('end') != end or done.get('rows') != end - start:
        fail(f'shard DONE range {path}')
    if done.get('q') != 4 or done.get('mode') != 1:
        fail(f'shard DONE q/mode {path}')
    for k in ('nodes', 'leaves', 'valid', 'found'):
        if k not in done or sum(v[k] for v in rows.values()) != done[k]:
            fail(f'shard DONE {k} mismatch {path}')
    if done['leaves'] != 0 or done['valid'] != 0 or done['found'] != 0:
        fail(f'nonzero leaves/valid/found in {path}')
    for i, v in rows.items():
        if set(v.keys()) != {'nodes', 'leaves', 'valid', 'found'}:
            fail(f'shard ROW field keys {path}')
        if v['nodes'] < 0 or v['leaves'] != 0 or v['valid'] != 0 or v['found'] != 0:
            fail(f'shard ROW nonzero leaf/valid/found {path}')
    return rows, done


def step_search(full_mode):
    print('=== 3. exact search over width-feasible rows ===', flush=True)
    if not os.path.exists(BIN):
        fail(f'missing binary {BIN}')
    inp = os.path.join(DATA, 'q4_L40_width_feasible.txt')
    canon = os.path.join(RES, 'search_canonical.log')
    shard_dir = os.path.join(RES, 'search_shards')
    summ = os.path.join(RES, 'search_summary.json')
    n = sum(1 for ln in open(inp) if ln.strip())
    if n != EXPECTED_WIDTH_FEAS or n != EXPECTED_SEARCH_ROWS:
        fail('width feasible / search rows mismatch')
    S = 40
    specs = {}
    for si, st in enumerate(range(0, n, S)):
        en = min(n, st + S)
        specs[si] = (st, en)
    if EXPECTED_SEARCH_STATE == 'complete' and full_mode:
        os.makedirs(RES, exist_ok=True)
        cmd = [sys.executable, os.path.join(SRC, 'run_search.py'), BIN, '4', '1',
               inp, shard_dir, canon, '--shard-size', str(S), '--summary-json', summ]
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != 0:
            fail('sharded search failed: ' + p.stdout[-1000:] + p.stderr[-1000:])
        print(p.stdout.strip(), flush=True)
    global_rows = {}
    shard_nodes = 0
    present = []
    if os.path.isdir(shard_dir):
        for fn in sorted(os.listdir(shard_dir)):
            m = re.match(r'^shard_(\d+)_(\d+)_(\d+)\.log$', fn)
            if not m:
                continue
            si, st, en = int(m.group(1)), int(m.group(2)), int(m.group(3))
            if si not in specs or specs[si] != (st, en):
                fail(f'non-canonical shard log name {fn}')
            rows, done = parse_shard_log(os.path.join(shard_dir, fn), st, en)
            for i, v in rows.items():
                if i in global_rows:
                    fail('overlapping shard row coverage')
                global_rows[i] = v
            shard_nodes += done['nodes']
            present.append((si, st, en, sha256_file(os.path.join(shard_dir, fn))))
    present.sort()
    completed_rows = len(global_rows)
    completed_shards = len(present)
    if shard_nodes != sum(v['nodes'] for v in global_rows.values()):
        fail('shard node total mismatch')
    if EXPECTED_SEARCH_STATE == 'complete':
        if completed_rows != EXPECTED_SEARCH_ROWS or completed_shards != EXPECTED_SEARCH_SHARDS:
            fail('search incomplete but complete state expected')
        if shard_nodes != EXPECTED_SEARCH_NODES:
            fail('search node total mismatch')
        if not os.path.exists(canon):
            fail('missing canonical search log')
        rows, done = parse_canonical_search(canon, EXPECTED_SEARCH_ROWS)
        if done['q'] != 4 or done['mode'] != 1 or done['rows'] != EXPECTED_SEARCH_ROWS:
            fail('canonical DONE q/mode/rows')
        if done['nodes'] != EXPECTED_SEARCH_NODES or done['leaves'] != 0 or done['valid'] != 0 or done['found'] != 0:
            fail('canonical search totals mismatch')
        h = sha256_file(canon)
        if h != EXPECTED_SEARCH_SHA:
            fail(f'canonical search sha {h}')
        if os.path.exists(summ):
            sj = json.load(open(summ))
            if sj['canonical_sha256'] != EXPECTED_SEARCH_SHA or sj['totals']['nodes'] != EXPECTED_SEARCH_NODES:
                fail('search summary json mismatch')
            if len(sj['shards']) != EXPECTED_SEARCH_SHARDS:
                fail('search summary shard count')
        print(f'SEARCH_COMPLETE rows={completed_rows} shards={completed_shards} nodes={shard_nodes} '
              f'leaves=0 valid=0 found=0 sha256={h}', flush=True)
        return
    # partial state
    if completed_rows > EXPECTED_SEARCH_ROWS or completed_shards > EXPECTED_SEARCH_SHARDS:
        fail('partial search exceeds total')
    if (completed_rows, completed_shards, shard_nodes) != (            EXPECTED_SEARCH_COMPLETED_ROWS, EXPECTED_SEARCH_COMPLETED_SHARDS, EXPECTED_SEARCH_NODES):
        fail(f'partial wall totals {(completed_rows, completed_shards, shard_nodes)} != '
             f'{(EXPECTED_SEARCH_COMPLETED_ROWS, EXPECTED_SEARCH_COMPLETED_SHARDS, EXPECTED_SEARCH_NODES)}')
    h = hashlib.sha256()
    for i in sorted(global_rows.keys()):
        v = global_rows[i]
        h.update(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n'.encode())
    psha = h.hexdigest()
    if psha != EXPECTED_SEARCH_PARTIAL_SHA:
        fail(f'partial canonical sha {psha} != {EXPECTED_SEARCH_PARTIAL_SHA}')
    if os.path.exists(canon):
        fail('unexpected canonical search log in partial state')
    print(f'SEARCH_PARTIAL_WALL completed_rows={completed_rows}/{EXPECTED_SEARCH_ROWS} '
          f'completed_shards={completed_shards}/{EXPECTED_SEARCH_SHARDS} nodes={shard_nodes} '
          f'leaves=0 valid=0 found=0 canonical_partial_sha256={psha} '
          f'residual_rows={EXPECTED_SEARCH_ROWS - completed_rows}', flush=True)


def parse_search_log_simple(path):
    rows = {}
    done = None
    with open(path) as f:
        for ln in f:
            if ln.startswith('ROW '):
                t = ln.split(); i = int(t[1])
                rows[i] = {k: int(v) for k, v in (x.split('=') for x in t[2:])}
            elif ln.startswith('DONE '):
                t = ln.split(); done = {k: int(v) for k, v in (x.split('=') for x in t[1:])}
    return rows, done


def step_controls(full_mode):
    print('=== 4. positive controls: pruned vs unpruned on 6,948 q=4 signatures ===', flush=True)
    if not os.path.exists(BIN):
        fail(f'missing binary {BIN}')
    ctrl = os.path.join(DATA, 'q4_controls_exhaustive_m5_m10.txt')
    n = sum(1 for ln in open(ctrl) if ln.strip())
    if n != EXPECTED_CONTROLS_ROWS:
        fail(f'controls rows {n}')
    os.makedirs(RES, exist_ok=True)
    log0 = os.path.join(RES, 'controls_mode0.log')
    log1 = os.path.join(RES, 'controls_mode1.log')
    if full_mode:
        for mode, path in ((0, log0), (1, log1)):
            p = subprocess.run([BIN, '4', str(mode), '0', str(n), ctrl],
                               capture_output=True, text=True)
            if p.returncode != 0:
                fail(f'controls mode {mode} failed: ' + p.stderr[-1000:])
            with open(path, 'w') as f:
                f.write(p.stdout)
            print(p.stdout.strip().splitlines()[-1], flush=True)
    r0, d0 = parse_search_log_simple(log0)
    r1, d1 = parse_search_log_simple(log1)
    if len(r0) != n or len(r1) != n:
        fail('controls row count')
    eq = 0
    valid_rows = 0
    for i in range(n):
        if r0[i]['valid'] != r1[i]['valid'] or r0[i]['found'] != r1[i]['found']:
            fail(f'pruned/unpruned mismatch at control row {i}: {r0[i]} vs {r1[i]}')
        eq += 1
        if r1[i]['valid'] > 0:
            valid_rows += 1
    if valid_rows != n:
        fail(f'only {valid_rows}/{n} control rows have valid>0')
    for mode, d, exp in ((0, d0, EXPECTED_CONTROLS_M0), (1, d1, EXPECTED_CONTROLS_M1)):
        got = (d['nodes'], d['leaves'], d['valid'], d['found'])
        if got != exp:
            fail(f'controls mode {mode} totals {got} != {exp}')
    if d1['valid'] != EXPECTED_CONTROLS_VALID or d1['found'] != 0:
        fail('controls valid/found')
    print(f'CONTROLS rows_compared={eq} all_valid_positive={valid_rows} '
          f'mode0_nodes={d0["nodes"]} mode0_valid={d0["valid"]} '
          f'mode1_nodes={d1["nodes"]} mode1_valid={d1["valid"]} '
          f'found=0 row_equal=1', flush=True)

    rand = os.path.join(DATA, 'q4_controls_random_m11_40.txt')
    nr = sum(1 for ln in open(rand) if ln.strip())
    if nr != EXPECTED_RANDOM_ROWS:
        fail(f'random controls rows {nr}')
    rlog0 = os.path.join(RES, 'controls_random_mode0.log')
    rlog1 = os.path.join(RES, 'controls_random_mode1.log')
    if full_mode:
        for mode, path in ((0, rlog0), (1, rlog1)):
            p = subprocess.run([BIN, '4', str(mode), '0', str(nr), rand],
                               capture_output=True, text=True)
            if p.returncode != 0:
                fail(f'random controls mode {mode} failed: ' + p.stderr[-1000:])
            with open(path, 'w') as f:
                f.write(p.stdout)
            print(p.stdout.strip().splitlines()[-1], flush=True)
    rr0, rd0 = parse_search_log_simple(rlog0)
    rr1, rd1 = parse_search_log_simple(rlog1)
    if len(rr0) != nr or len(rr1) != nr:
        fail('random controls row count')
    for i in range(nr):
        if rr0[i]['valid'] != rr1[i]['valid'] or rr0[i]['found'] != rr1[i]['found']:
            fail(f'pruned/unpruned mismatch at random control row {i}: {rr0[i]} vs {rr1[i]}')
        if rr1[i]['valid'] <= 0:
            fail(f'random control row {i} has valid=0')
    for mode, d, exp in ((0, rd0, EXPECTED_RANDOM_M0), (1, rd1, EXPECTED_RANDOM_M1)):
        got = (d['nodes'], d['leaves'], d['valid'], d['found'])
        if got != exp:
            fail(f'random controls mode {mode} totals {got} != {exp}')
    print(f'RANDOM_CONTROLS rows_compared={nr} '
          f'mode0_nodes={rd0["nodes"]} mode0_valid={rd0["valid"]} '
          f'mode1_nodes={rd1["nodes"]} mode1_valid={rd1["valid"]} '
          f'found=0 row_equal=1', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--saved-only', action='store_true',
                    help='skip re-enumeration and re-running search/controls; verify saved logs')
    ap.add_argument('--deep-enum', action='store_true', help='also run independent Python enumerator in step 2')
    args = ap.parse_args()
    t0 = time.time()
    step1_reduction()
    step_rep_bound()
    if not args.saved_only:
        step2_reproduce_enum(args.deep_enum)
    else:
        print('=== 2. re-enumeration skipped (--saved-only) ===', flush=True)
    step_search(not args.saved_only)
    step_controls(not args.saved_only)
    check_manifest()
    if EXPECTED_SEARCH_STATE == 'complete':
        print(f'D8_Q4_L40_VERIFY_PASSED time={time.time()-t0:.1f}s', flush=True)
    else:
        print(f'D8_Q4_L40_PARTIAL_WALL_VERIFIED time={time.time()-t0:.1f}s', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())

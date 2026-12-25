#!/usr/bin/env python3
"""Independent exact audit of the (q=6, |L|=42) exclusion chain in
.ultramath/smy1s4cae/m7 (read-only).  Exact Python ints, sets, bytes and
SHA-256 only; no floating point.

Checks:
  * m7 SHA256SUMS manifest, and the key report-pinned SHA-256 values;
  * full 20,073,441-row list count/SHA/distinct-key count;
  * exact coarse LP key partition (cert + survivor keys = full keys);
  * exact row-level order-preserving full-line filters:
      lp survivor rows -> sharp feasible rows -> width feasible rows;
  * exact key partitions at sharp and width stages;
  * all sharp chunks (15) and width chunks (13): input slices, logs/DONE,
    per-chunk partitions, and exact concatenation/union back to global files;
  * search part slices, part logs, exact merged search log and canonical
    ROW projection, total nodes/leaves/valid/found, distinct dedupe keys.

Usage: python3 scripts/audit_indep.py
"""
import gzip, hashlib, json, os, re, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(MY, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smy1s4cae', 'm7')
CELL = os.path.join(M7, 'cells', 'q6_L42')

# Pins from m7 REPORT.md / accepted D6-D2 pins (independently fixed constants)
PIN = {
 'sigs_q6_L42.txt': '63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031',
 'farkas_q6_L42.jsonl.gz': '252a6a4e423ff0c37c3667319d13ab4f50137eff909e5ea21b442a6d9b9e10a1',
 'survkeys_q6_L42.jsonl': '7c577d7aa9d4c20c94ae269259051b71ab688f565269c376ff999866d65b13d6',
 'sigs_q6_L42_lp_surv.txt': '07919513f300bd7efe693816f94012e7bced048a18f92067cb7abfd204b8b61c',
 'sharp_farkas_q6_L42.jsonl.gz': '4b5a8f8dd75226ad24c253ffe9757ba25d8b3064758f20994ebe9c7c64e9e6f3',
 'sharp_feasible_q6_L42.txt': '388d0db6819797185f36a7bb817214e335d327d62dec2449798830a0f90ef3f1',
 'width_farkas_q6_L42.jsonl.gz': '79241699299b5172a63bcf64ec49241a355899f44fe13c45959e94749149aae3',
 'width_feasible_q6_L42.txt': 'eeff2d9e75d42ee6962fbc19b2c6f7bde4b5ffae0b4cc8ad055e9c7f2b3c7774',
 'width_lp_summary.json': '77cb28121e368be571afbd541e2c19d0aa40e1152600082288b99e03a2b4a932',
 'search_v7_all.out': '9a3f34daf0975d3a70f2cd4250e22084caece956cc5ea42a306af9bfff85c109',
 'search_v7_canonical.txt': '26274477a0c21541c677c8c4c322f0eb536d851ab3a685fada17d690abf2569c',
 'search_parts/part1.txt': 'b2901dbc04e5f01c003364680fc2c2740a53fa4483f46a3fcc05bc61e134ba43',
 'search_parts/part2.txt': '833dfcfaf058eff7747e996e454a0291d42b61aac470ab019a9325578fd02862',
 'search_parts/part2a.txt': 'be4233c42cde1b4b78b6ec492171a283a74fee61d04a3b3913c7945f10cbfe44',
 'search_parts/part2b.txt': 'b9455c5e943813b18f94a82b8731f41c3c99d42132961dc42d5b81fcc7234443',
}
LOG_PIN = {
 'search_part1.out': '93d2d7139a0868d79c8c3c8218a1f5597afea6ebe57cf43e9d1c5b85db8303b9',
 'search_part2a.out': '056911a5c5275bbf5954a49c74cff2733b300391218c632f513ce9afee2286ee',
 'search_part2b.out': '1dd6edfa61cd5e2d73c419999154b1c1539f90e03cfd65ed1f5a7c81e97dc48f',
}
EXP_FULL_ROWS = 20073441
EXP_FULL_KEYS = 339768
EXP_LP_CERTS = 329917
EXP_SURV_KEYS = 9851
EXP_LP_ROWS = 178846
EXP_SHARP_CERTS = 75117
EXP_SHARP_FEAS = 103729
EXP_WIDTH_CERTS = 15065
EXP_WIDTH_FEAS = 88664
EXP_NODES = 926330914
SHARP_CHUNKS = [(0,2022,9978),(1,4682,7318),(2,4583,7417),(3,4010,7990),
                (4,6861,5139),(5,6987,5013),(6,8290,3710),(7,8411,3589),
                (8,9653,2347),(9,5851,6149),(10,7835,4165),(11,6716,5284),
                (12,8906,3094),(13,9694,2306),(14,9228,1618)]
WIDTH_CHUNKS = [(5696,2304),(6006,1994),(6472,1528),(7168,832),(6386,1614),
                (6909,1091),(6780,1220),(7285,715),(7222,778),(7708,292),
                (7657,343),(7158,842),(6217,1512)]

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()

def line_keys(line):
    parts = line.split()
    assert len(parts) == 20, len(parts)
    a = (int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5]))
    p = (a[0] + 1, int(parts[6]), int(parts[7]), int(parts[8]), int(parts[9]))
    aq = int(parts[13])
    lk = (a, p, aq)
    rk = (a, p, aq, int(parts[15]), int(parts[17]))
    return lk, rk

def cert_lp_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])

def cert_row_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])

def filter_lines(lines, keep_keyfn, keyfn):
    return [ln for ln in lines if keyfn(ln) in keep_keyfn]

def rk_of_line(line):
    return line_keys(line)[1]

def lk_of_line(line):
    return line_keys(line)[0]

checks = []
def ok(msg):
    checks.append(msg)
    print('AUDIT', msg, flush=True)

def main():
    t0 = time.time()
    # 0. manifest
    man = os.path.join(M7, 'SHA256SUMS')
    nman = 0
    with open(man) as f:
        for ln in f:
            ln = ln.rstrip('\n')
            if not ln: continue
            exp, rel = ln.split('  ', 1)
            got = sha256_file(os.path.join(M7, rel))
            assert got == exp, (rel, got, exp)
            nman += 1
    assert nman == 251, nman
    ok(f'm7 SHA256SUMS manifest all {nman} files OK')
    for rel, exp in PIN.items():
        got = sha256_file(os.path.join(CELL, rel))
        assert got == exp, (rel, got, exp)
    for rel, exp in LOG_PIN.items():
        got = sha256_file(os.path.join(M7, 'logs', rel))
        assert got == exp, (rel, got, exp)
    ok('report-pinned cell and log SHA-256 constants all match')

    # 1. full rows, distinct keys
    full_path = os.path.join(CELL, 'sigs_q6_L42.txt')
    assert sha256_file(full_path) == PIN['sigs_q6_L42.txt']
    full_keys = set()
    nfull = 0
    with open(full_path) as f:
        for ln in f:
            if not ln.strip(): continue
            lk, _ = line_keys(ln)
            full_keys.add(lk)
            nfull += 1
    assert nfull == EXP_FULL_ROWS, nfull
    assert len(full_keys) == EXP_FULL_KEYS, len(full_keys)
    ok(f'full rows={nfull} distinct_coarse_keys={len(full_keys)} sha256={PIN["sigs_q6_L42.txt"]}')

    # 2. LP certificates
    cert_path = os.path.join(CELL, 'farkas_q6_L42.jsonl.gz')
    assert sha256_file(cert_path) == PIN['farkas_q6_L42.jsonl.gz']
    lp_cert_keys = set(); ncert = 0
    with gzip.open(cert_path, 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln)
            lp_cert_keys.add(cert_lp_key(rec)); ncert += 1
    assert ncert == EXP_LP_CERTS == len(lp_cert_keys), (ncert, len(lp_cert_keys))
    assert lp_cert_keys <= full_keys
    # 3. survivor keys
    surv_path = os.path.join(CELL, 'survkeys_q6_L42.jsonl')
    assert sha256_file(surv_path) == PIN['survkeys_q6_L42.jsonl']
    surv_keys = set(); nsurv = 0
    with open(surv_path) as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln)
            assert not rec.get('fail')
            surv_keys.add(cert_lp_key(rec)); nsurv += 1
    assert nsurv == EXP_SURV_KEYS == len(surv_keys), (nsurv, len(surv_keys))
    assert surv_keys.isdisjoint(lp_cert_keys)
    assert (surv_keys | lp_cert_keys) == full_keys
    ok(f'LP key partition certs={ncert} surv={nsurv} union={len(full_keys)}')
    del lp_cert_keys

    # 4. LP survivor rows = exact order-preserving full-line filter
    lp_path = os.path.join(CELL, 'sigs_q6_L42_lp_surv.txt')
    assert sha256_file(lp_path) == PIN['sigs_q6_L42_lp_surv.txt']
    with open(lp_path) as f:
        lp_lines = [ln for ln in f if ln.strip()]
    assert len(lp_lines) == EXP_LP_ROWS, len(lp_lines)
    lp_rks = [rk_of_line(ln) for ln in lp_lines]
    assert len(set(lp_rks)) == EXP_LP_ROWS
    filt = []
    with open(full_path) as f:
        for ln in f:
            if not ln.strip(): continue
            lk, _ = line_keys(ln)
            if lk in surv_keys:
                filt.append(ln)
    assert filt == lp_lines, (len(filt), len(lp_lines))
    lp_rk_set = set(lp_rks)
    ok(f'LP survivor rows={len(lp_lines)} exact full-line filter, sha256={PIN["sigs_q6_L42_lp_surv.txt"]}')
    del filt, surv_keys

    # 5. sharp stage
    sharp_cert_path = os.path.join(CELL, 'sharp_farkas_q6_L42.jsonl.gz')
    assert sha256_file(sharp_cert_path) == PIN['sharp_farkas_q6_L42.jsonl.gz']
    sharp_cert_keys = set(); nsc = 0
    with gzip.open(sharp_cert_path, 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln)
            sharp_cert_keys.add(cert_row_key(rec)); nsc += 1
    assert nsc == EXP_SHARP_CERTS == len(sharp_cert_keys), (nsc, len(sharp_cert_keys))
    sharp_feas_path = os.path.join(CELL, 'sharp_feasible_q6_L42.txt')
    assert sha256_file(sharp_feas_path) == PIN['sharp_feasible_q6_L42.txt']
    with open(sharp_feas_path) as f:
        sharp_lines = [ln for ln in f if ln.strip()]
    assert len(sharp_lines) == EXP_SHARP_FEAS, len(sharp_lines)
    sharp_rks = set(rk_of_line(ln) for ln in sharp_lines)
    assert len(sharp_rks) == EXP_SHARP_FEAS
    assert sharp_cert_keys.isdisjoint(sharp_rks)
    assert (sharp_cert_keys | sharp_rks) == lp_rk_set
    filt = [ln for ln in lp_lines if rk_of_line(ln) not in sharp_cert_keys]
    assert filt == sharp_lines
    ok(f'sharp partition certs={nsc} feas={len(sharp_lines)} exact full-line filter, sha256={PIN["sharp_feasible_q6_L42.txt"]}')
    del filt, lp_lines, lp_rk_set

    # 6. width stage
    width_cert_path = os.path.join(CELL, 'width_farkas_q6_L42.jsonl.gz')
    assert sha256_file(width_cert_path) == PIN['width_farkas_q6_L42.jsonl.gz']
    width_cert_keys = set(); nwc = 0
    with gzip.open(width_cert_path, 'rt') as f:
        for ln in f:
            if not ln.strip(): continue
            rec = json.loads(ln)
            width_cert_keys.add(cert_row_key(rec)); nwc += 1
    assert nwc == EXP_WIDTH_CERTS == len(width_cert_keys), (nwc, len(width_cert_keys))
    width_feas_path = os.path.join(CELL, 'width_feasible_q6_L42.txt')
    assert sha256_file(width_feas_path) == PIN['width_feasible_q6_L42.txt']
    with open(width_feas_path) as f:
        width_lines = [ln for ln in f if ln.strip()]
    assert len(width_lines) == EXP_WIDTH_FEAS, len(width_lines)
    width_rks = set(rk_of_line(ln) for ln in width_lines)
    assert len(width_rks) == EXP_WIDTH_FEAS
    assert width_cert_keys.isdisjoint(width_rks)
    assert (width_cert_keys | width_rks) == sharp_rks
    filt = [ln for ln in sharp_lines if rk_of_line(ln) not in width_cert_keys]
    assert filt == width_lines
    wf = os.path.join(CELL, 'width_fail_q6_L42.txt')
    assert os.path.getsize(wf) == 0
    assert sha256_file(wf) == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
    summ = json.load(open(os.path.join(CELL, 'width_lp_summary.json')))
    assert summ == {'q6_L42': {'rows': 103729, 'feasible': 88664, 'certified': 15065, 'failed': 0}}
    ok(f'width partition certs={nwc} feas={len(width_lines)} exact full-line filter, sha256={PIN["width_feasible_q6_L42.txt"]}')
    del filt, sharp_lines, sharp_rks

    # 7. sharp chunks (15 contiguous chunks of 12000 / last 10846)
    sdir = os.path.join(CELL, 'sharp_chunks')
    with open(os.path.join(sdir, 'chunks_manifest.txt')) as f:
        mlines = [ln.strip() for ln in f if ln.strip()]
    assert mlines[0] == 'q=6 L=42 source_rows=178846 chunk_rows=12000 nchunks=15', mlines[0]
    assert len(mlines) == 16, len(mlines)
    with open(lp_path) as f:
        lp_lines = [ln for ln in f if ln.strip()]
    merged_feas = []
    merged_cert_keys = set()
    merged_cert_bytes = b''
    for c, mn in enumerate(mlines[1:]):
        _, exp_feas, exp_cert = SHARP_CHUNKS[c]
        lo = 12000 * c
        hi = min(EXP_LP_ROWS, 12000 * (c + 1))
        assert mn.startswith(f'chunk {c:02d} lo={lo} hi={hi} rows={hi-lo} sha256='), mn
        in_sha = mn.split('sha256=')[1]
        chunk_input = lp_lines[lo:hi]
        assert len(chunk_input) == hi - lo
        assert sha256_bytes(''.join(chunk_input).encode()) == in_sha
        d = os.path.join(sdir, f'chunk_{c:02d}.txt')
        got = open(d).read().splitlines(True)
        assert got == chunk_input
        assert os.path.exists(os.path.join(sdir, f'chunk_{c:02d}.done'))
        # per-chunk log
        logtxt = open(os.path.join(sdir, f'chunk_{c:02d}.log')).read().strip().splitlines()
        mdone = re.match(r'^DONE q=6 rows=(\d+) feasible=(\d+) certified=(\d+) failed=0 time=([0-9.]+)s$', logtxt[-1])
        assert mdone, (c, logtxt[-1])
        assert (int(mdone.group(1)), int(mdone.group(2)), int(mdone.group(3))) == (hi-lo, exp_feas, exp_cert)
        # chunk feasible & cert partition
        clines = open(os.path.join(sdir, f'chunk_{c:02d}_sharp_feasible.txt')).read().splitlines(True)
        assert len(clines) == exp_feas
        assert all(l.strip() for l in clines)
        ckeys = set()
        nc = 0
        cb = gzip.open(os.path.join(sdir, f'chunk_{c:02d}_sharp_farkas.jsonl.gz'), 'rb').read()
        merged_cert_bytes += cb
        for ln in cb.decode().splitlines():
            if not ln.strip(): continue
            rec = json.loads(ln)
            ckeys.add(cert_row_key(rec)); nc += 1
        assert nc == exp_cert == len(ckeys)
        in_keys = set(rk_of_line(ln) for ln in chunk_input)
        feas_keys = set(rk_of_line(ln) for ln in clines)
        assert feas_keys.isdisjoint(ckeys)
        assert (feas_keys | ckeys) == in_keys
        assert [ln for ln in chunk_input if rk_of_line(ln) not in ckeys] == clines
        merged_feas.extend(clines)
        merged_cert_keys |= ckeys
    # compare global sharp feasible bytes
    global_sharp_bytes = open(sharp_feas_path, 'rb').read()
    assert ''.join(merged_feas).encode() == global_sharp_bytes
    with gzip.open(sharp_cert_path, 'rt') as f:
        glob_sharp_keys = set(cert_row_key(json.loads(ln)) for ln in f if ln.strip())
    assert merged_cert_keys == glob_sharp_keys
    assert len(merged_cert_keys) == EXP_SHARP_CERTS
    assert merged_cert_bytes == gzip.open(sharp_cert_path, 'rb').read()
    ok(f'sharp chunks=15 exact slices/partitions/concatenation, feasible={EXP_SHARP_FEAS} certs={EXP_SHARP_CERTS}')
    del merged_feas, merged_cert_keys, glob_sharp_keys, lp_lines

    # 8. width chunks (13 contiguous chunks of 8000 / last 7729)
    wdir = os.path.join(CELL, 'width_chunks')
    manifest = json.load(open(os.path.join(wdir, 'chunks_manifest.json')))
    assert manifest['source_rows'] == EXP_SHARP_FEAS and manifest['chunk_rows'] == 8000
    with open(width_feas_path) as f:
        width_lines = [ln for ln in f if ln.strip()]
    with open(sharp_feas_path) as f:
        sharp_lines = [ln for ln in f if ln.strip()]
    merged_feas = []
    merged_cert_keys = set()
    merged_cert_bytes = b''
    for c, mc in enumerate(manifest['chunks']):
        exp_feas, exp_cert = WIDTH_CHUNKS[c]
        assert mc['chunk'] == c
        lo = 8000 * c; hi = min(EXP_SHARP_FEAS, 8000 * (c + 1))
        assert mc['lo'] == lo and mc['hi'] == hi and mc['rows'] == hi - lo
        chunk_input = sharp_lines[lo:hi]
        assert len(chunk_input) == hi - lo
        assert sha256_bytes(''.join(chunk_input).encode()) == mc['input_sha256']
        d = os.path.join(wdir, f'chunk_{c:02d}')
        got = open(os.path.join(d, 'sharp_feasible_q6_L42.txt')).read().splitlines(True)
        assert got == chunk_input
        assert os.path.exists(os.path.join(d, f'chunk_{c:02d}.done'))
        s = json.load(open(os.path.join(d, 'width_lp_summary.json')))['q6_L42']
        assert s == {'rows': hi-lo, 'feasible': exp_feas, 'certified': exp_cert, 'failed': 0}, (c, s)
        assert os.path.getsize(os.path.join(d, 'width_fail_q6_L42.txt')) == 0
        clines = open(os.path.join(d, 'width_feasible_q6_L42.txt')).read().splitlines(True)
        assert len(clines) == exp_feas
        ckeys = set(); nc = 0
        cb = gzip.open(os.path.join(d, 'width_farkas_q6_L42.jsonl.gz'), 'rb').read()
        merged_cert_bytes += cb
        for ln in cb.decode().splitlines():
            if not ln.strip(): continue
            rec = json.loads(ln)
            ckeys.add(cert_row_key(rec)); nc += 1
        assert nc == exp_cert == len(ckeys)
        in_keys = set(rk_of_line(ln) for ln in chunk_input)
        feas_keys = set(rk_of_line(ln) for ln in clines)
        assert feas_keys.isdisjoint(ckeys)
        assert (feas_keys | ckeys) == in_keys
        assert [ln for ln in chunk_input if rk_of_line(ln) not in ckeys] == clines
        merged_feas.extend(clines)
        merged_cert_keys |= ckeys
    assert ''.join(merged_feas).encode() == open(width_feas_path, 'rb').read()
    with gzip.open(width_cert_path, 'rt') as f:
        glob_width_keys = set(cert_row_key(json.loads(ln)) for ln in f if ln.strip())
    assert merged_cert_keys == glob_width_keys
    assert len(merged_cert_keys) == EXP_WIDTH_CERTS
    assert merged_cert_bytes == gzip.open(width_cert_path, 'rb').read()
    ok(f'width chunks=13 exact slices/partitions/concatenation, feasible={EXP_WIDTH_FEAS} certs={EXP_WIDTH_CERTS}')
    del merged_feas, merged_cert_keys, glob_width_keys, sharp_lines

    # 9. search parts and logs
    for rel, exp in PIN.items():
        if rel.startswith('search_parts/'):
            assert sha256_file(os.path.join(CELL, rel)) == exp
    for rel, exp in LOG_PIN.items():
        assert sha256_file(os.path.join(M7, 'logs', rel)) == exp
    part_specs = [
        ('search_parts/part1.txt', 0, 44332, 'search_part1.out'),
        ('search_parts/part2.txt', 44332, 44332, None),
        ('search_parts/part2a.txt', 44332, 22166, 'search_part2a.out'),
        ('search_parts/part2b.txt', 66498, 22166, 'search_part2b.out'),
    ]
    for rel, lo, cnt, _ in part_specs:
        got = open(os.path.join(CELL, rel)).read().splitlines(True)
        exp = width_lines[lo:lo+cnt]
        assert got == exp, (rel, len(got))
    # distinct dedupe keys used by search_v7.cpp
    dkeys = set()
    for ln in width_lines:
        t = tuple(map(int, ln.split()))
        key = (t[15], t[17]) + tuple(t[1:6]) + tuple(t[6:10]) + (t[13], t[14])
        dkeys.add(key)
    assert len(dkeys) == EXP_WIDTH_FEAS
    ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    all_rows = []  # (gidx,nodes,tstr)
    total_nodes = 0
    for rel, lo, cnt, lname in [('search_parts/part1.txt',0,44332,'search_part1.out'),
                                 ('search_parts/part2a.txt',44332,22166,'search_part2a.out'),
                                 ('search_parts/part2b.txt',66498,22166,'search_part2b.out')]:
        lp = os.path.join(M7, 'logs', lname)
        rows = []; done = None
        for line in open(lp):
            s = line.strip()
            if not s: continue
            m = ROW_RE.match(s)
            if m:
                idx = int(m.group(1)); nn = int(m.group(2)); ll = int(m.group(3)); vv = int(m.group(4)); ff = int(m.group(5))
                assert idx == len(rows), (lname, idx, len(rows))
                assert ll == vv == ff == 0
                rows.append((nn, m.group(6)))
                continue
            m = DONE_RE.match(s)
            if m:
                done = (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6)))
        assert done is not None, lname
        assert done == (6, cnt, sum(r[0] for r in rows), 0, 0, 0), (lname, done)
        assert len(rows) == cnt, (lname, len(rows))
        for i, (nn, tstr) in enumerate(rows):
            all_rows.append((lo + i, nn, tstr))
        total_nodes += done[2]
    assert len(all_rows) == EXP_WIDTH_FEAS
    assert [r[0] for r in all_rows] == list(range(EXP_WIDTH_FEAS))
    assert total_nodes == EXP_NODES
    canon_bytes = ''.join(f'{g} {nn} 0 0 0\n' for g, nn, t in all_rows).encode()
    assert sha256_bytes(canon_bytes) == PIN['search_v7_canonical.txt']
    assert open(os.path.join(CELL, 'search_v7_canonical.txt'), 'rb').read() == canon_bytes
    merged_lines = [f'ROW {g} nodes={nn} leaves=0 valid=0 found=0 t={t}\n' for g, nn, t in all_rows]
    saved = open(os.path.join(CELL, 'search_v7_all.out')).read().splitlines(True)
    assert len(saved) == EXP_WIDTH_FEAS + 1
    assert saved[:-1] == merged_lines
    md = DONE_RE.match(saved[-1].strip())
    assert md and (int(md.group(1)), int(md.group(2)), int(md.group(3)), int(md.group(4)), int(md.group(5)), int(md.group(6))) == (6, EXP_WIDTH_FEAS, EXP_NODES, 0, 0, 0)
    assert sha256_file(os.path.join(CELL, 'search_v7_all.out')) == PIN['search_v7_all.out']
    ok(f'search rows={EXP_WIDTH_FEAS} nodes={EXP_NODES} leaves=valid=found=0 canonical_sha256={PIN["search_v7_canonical.txt"]}')
    ok(f'AUDIT_INDEP_PASSED time={time.time()-t0:.1f}s')
    return 0

if __name__ == '__main__':
    sys.exit(main())

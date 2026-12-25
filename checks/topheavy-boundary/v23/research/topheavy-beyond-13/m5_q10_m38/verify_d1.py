#!/usr/bin/env python3
"""Exact re-runnable verifier for D1: direct Kunz cell (q,m)=(10,38).

Audits the saved package .ultramath/smy1s4cae/m10/D1_q10_m38 (read-only) and
the extension logs in this directory (ext_logs/).  All assertions use Python
integers, exact SHA-256, and exact C++ integer row checks; no floating point
occurs in any certificate or assertion (the textual 'time=...s' field of a
search log is matched syntactically by regex and never converted or used).

Stages (all enabled by default, selectable with --skip-* / --fast):
  1. provenance: SHA-256 of audited tools vs accepted D9 toolchain;
  2. row metadata: meta file, SHA256SUMS manifest, and (deep) a fresh SHA-256
     rehash of all 390 shards reproducing bytes=12024625470, rows=194586675,
     concatenated SHA 7fe73ed5...;
  3. independent row checker check_rows.cpp over all 390 shards (exact
     (N1)-(N5), pq interval, W/W(T), depth bounds) plus negative controls;
  4. enumeration cross-checks (--slices / --all): gen_rows_fast count plus
     byte-identical slices at canonical shard boundaries and a gen_rows_stream
     prefix byte comparison;
  5. positive controls: saved and freshly rerun mode0/mode1/noblev outputs on
     3,490 m<=6 and 100 q=7..10 genuine semigroups, plus a live 2,000-row
     actual (10,38) prefix differential;
  6. exact search wall: every present DONE log (saved package + ext_logs) is
     parsed exactly, zeros asserted, contiguous prefix aggregated, historical
     190-shard pins and saved status.txt reproduced, canonical log SHA and log
     manifest SHA computed, residual counts stated.  A partial wall is never
     an exclusion claim.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PKG = REPO / '.ultramath/smy1s4cae/m10/D1_q10_m38'
D9 = REPO / 'research/topheavy-beyond-9/D9'
SH = PKG / 'work/m38/shards_rows_q10_m38'
LOGS = PKG / 'work/m38/logs_rows_q10_m38'
MDIR = PKG / 'work/m38'
BIN = PKG / 'bin'
SRC = PKG / 'src'
EXT = HERE / 'ext_logs'
SCRATCH = HERE / 'scratch'
CHECKER_SRC = HERE / 'check_rows.cpp'
CHECKER = HERE / 'check_rows'

Q = 10
M = 38
MINL = 30
NSH = 390
CHUNK = 500000
ROWS = 194586675
BYTES = 12024625470
LAST = 86675

META_SHA = '850e2a364e9838fbee7ddda7864e4db9746d2e37366d8dc9bdf5df7b2913f238'
ROW_SHA = '7fe73ed5df4d1dcbbe59ef9bd0cea48bd3f23883f4e5e72cd1ddf745b8c07e0a'
SHARD_MANIFEST_SHA = '2527a612a55ede7d15aa870b4638fa72fdde3c98268ba632a17f4a423e9ad3ee'
VERIFY_ALL_LOG_SHA = '87047c8431ede1853bf7332c9950f93eaca315578a7a1c6b76daad4556f37d9c'
VERIFY_ALL_STDERR_SHA = '453a9fda2ef29823428d4755d52b3f729825b66b69289248c8f9c4ad40515712'
COMPUTE_MANIFEST_OUT_SHA = '2337ae34626be3e6c31494dc152735ccd5923f1c44f53c4887dddb88ccc61606'
SAVED_STATUS_SHA = '18793cb42c7976108c6466eed0c968c628c22ca91a924bb7df555771107e2e36'
SAVED_STATUS_MANIFEST_SHA = 'ea041b33cc6879d8537cbb618570aa7af2125807bef58b80e9e1ca891628c8ec'
HIST190_CANON_SHA = 'f7f983a1eed68d649798a9dd40541575b3f13157c119a4a2444990102617abb8'
HIST190_MANIFEST_SHA = '82a5eb771b638918a702bd2b1f82dc989d0be747ca9614826bce12ee4e774fe9'
HIST190_ROWS = 95000000
HIST190_NODES = 8771643250
SAVED223_ROWS = 111500000
SAVED223_NODES = 11448121728
SAVED223_CANON_SHA = 'd8e344130555a495369a73c6e4d323f2fa44fdb87e9e81da2670b5b9a0e347ba'

ACC_SRC = {
 'gen_rows.cpp': '8fda92d61cf9738e4650836f102f69d32a41e051df7760202fa465b33d1d8378',
 'gen_rows_stream.cpp': 'bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a',
 'fast_search.cpp': '3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a',
 'fast_search_noblev.cpp': '773a0506c02f6633e5a10d29e2faff2aa6ba6b8796d6e0044570f49976129143',
 'verify_rows.cpp': '28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b',
 'compare_multiset.cpp': '1356e5f8af4904431c1718ef4dfaba151d5bb2c2f7e2abed6c09b57ea38dacb4',
 'gen_positive2.py': '399b5d8873b66adb0f0f4b9932baa55ee50e57ab6c7e6139252cd33da874dbec',
 'gen_positive_highq.py': '601f405f003cefde9adab33d41f5b8c89d0ecc6b2a19419a3865210aee843eaf',
 'compare_pos.py': '14c00f2054909f3eb42a87547210c7916272a8133d879c3366b6929379577f44',
}
ACC_BIN = {
 'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
 'fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
 'verify_rows': 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc',
 'gen_rows': '64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba',
 'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
 'compare_multiset': '97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc',
}
PACKAGE_SRC = {
 'gen_rows_fast.cpp': 'ab9c4ff1488b69b1c5cf1fc91dda0735ceaaeabc72aac3b8375faeeeeeb87760',
}
PACKAGE_BIN = {
 'gen_rows_fast': 'dcc7bb599bd40b8aec07f4515518398d6865e620ac83ed0a8c6fc46768665a31',
}
CTRL_EXPECT = {
 'positive2': {2: 57, 3: 202, 4: 488, 5: 977, 6: 1766},
 'positive_highq': {7: 25, 8: 25, 9: 25, 10: 25},
}
CTRL_TOTAL_VALID = {2: 89, 3: 410, 4: 1502, 5: 3715, 6: 8534, 7: 58, 8: 83, 9: 82, 10: 61}
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=[0-9.]+s$')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')
SLICE_PLAN = [(0, 0, CHUNK), (100, 100 * CHUNK, CHUNK),
              (250, 250 * CHUNK, CHUNK), (389, 389 * CHUNK, LAST)]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def die(msg):
    print(f'VERIFY_D1_FAIL: {msg}', flush=True)
    raise SystemExit(1)


def expected_rows(i):
    return LAST if i == NSH - 1 else CHUNK


def load_meta():
    meta_path = MDIR / 'rows_q10_m38.meta.txt'
    mh = sha256_file(meta_path)
    if mh != META_SHA:
        die(f'meta SHA {mh} != {META_SHA}')
    lines = meta_path.read_text().splitlines()
    if len(lines) != 7 + NSH:
        die(f'meta line count {len(lines)}')
    if lines[0] != 'q=10 m=38 minL=30':
        die('meta header line 0')
    if lines[1] != f'rows={ROWS}' or lines[2] != f'bytes={BYTES}':
        die('meta rows/bytes header')
    if lines[3] != f'sha256={ROW_SHA}' or lines[4] != f'shards={NSH}':
        die('meta sha/shards header')
    if lines[5] != f'chunk={CHUNK}' or lines[6] != f'last_shard_rows={LAST}':
        die('meta chunk/last header')
    recs = []
    for i in range(NSH):
        parts = lines[7 + i].split()
        if len(parts) != 4:
            die(f'meta record {i} fields')
        name, sz, nl, hx = parts
        if name != f's_{i:04d}.txt':
            die(f'meta name {name}')
        recs.append((name, int(sz), int(nl), hx))
    if sum(r[1] for r in recs) != BYTES or sum(r[2] for r in recs) != ROWS:
        die('meta record sums')
    for i, r in enumerate(recs):
        if r[2] != expected_rows(i):
            die(f'meta rows shard {i}: {r[2]}')
    return recs, mh


def load_shard_manifest(recs):
    man_path = SH / 'SHA256SUMS'
    mh = sha256_file(man_path)
    if mh != SHARD_MANIFEST_SHA:
        die(f'SHA256SUMS SHA {mh} != {SHARD_MANIFEST_SHA}')
    lines = man_path.read_text().splitlines()
    if len(lines) != NSH:
        die(f'manifest entries {len(lines)}')
    for i, line in enumerate(lines):
        parts = line.split()
        if len(parts) != 2 or parts[1] != f's_{i:04d}.txt' or parts[0] != recs[i][3]:
            die(f'manifest entry {i} mismatch')
    return mh


def deep_rehash(recs):
    """Rehash every shard in one streaming pass, recomputing sizes/lines/hashes."""
    gh = hashlib.sha256()
    total_bytes = total_lines = 0
    bad = 0
    for i in range(NSH):
        p = SH / f's_{i:04d}.txt'
        if not p.exists():
            die(f'missing shard {p}')
        h = hashlib.sha256()
        sz = nl = 0
        with open(p, 'rb') as f:
            while True:
                b = f.read(1 << 20)
                if not b:
                    break
                h.update(b)
                gh.update(b)
                sz += len(b)
                nl += b.count(b'\n')
        name, esz, enl, eh = recs[i]
        if sz != esz or nl != enl or h.hexdigest() != eh:
            bad += 1
            print(f'DEEP_MISMATCH shard={i} size={sz}/{esz} lines={nl}/{enl} sha={h.hexdigest()}/{eh}', flush=True)
        total_bytes += sz
        total_lines += nl
        if i % 50 == 0 or i == NSH - 1:
            print(f'DEEP shard={i} rows_cum={total_lines} bytes_cum={total_bytes}', flush=True)
    if bad:
        die(f'deep rehash mismatches={bad}')
    if total_bytes != BYTES or total_lines != ROWS:
        die(f'deep totals bytes={total_bytes} lines={total_lines}')
    g = gh.hexdigest()
    if g != ROW_SHA:
        die(f'deep concatenated SHA {g} != {ROW_SHA}')
    print(f'DEEP_HASH_PASS bytes={total_bytes} rows={total_lines} concat_sha={g}', flush=True)
    return {'bytes': total_bytes, 'rows': total_lines, 'concat_sha': g}


def ensure_checker():
    if not CHECKER.exists() or not CHECKER_SRC.exists():
        if not CHECKER_SRC.exists():
            die('missing check_rows.cpp')
    if (not CHECKER.exists()) or CHECKER_SRC.stat().st_mtime > CHECKER.stat().st_mtime:
        rc = subprocess.call(['g++', '-O2', '-std=c++17', str(CHECKER_SRC), '-o', str(CHECKER)])
        if rc != 0:
            die('compile check_rows.cpp failed')
    if not os.access(CHECKER, os.X_OK):
        die('check_rows not executable')


def run_checker_file(path):
    cp = subprocess.run([str(CHECKER), str(Q), str(path)], capture_output=True, text=True)
    return cp.returncode, cp.stdout.strip(), cp.stderr.strip()


def check_all_rows():
    ensure_checker()
    files = [str(SH / f's_{i:04d}.txt') for i in range(NSH)]
    cp = subprocess.run([str(CHECKER), str(Q)] + files, capture_output=True, text=True)
    if cp.returncode != 0:
        print(cp.stdout[:2000], flush=True)
        print(cp.stderr[:2000], flush=True)
        die(f'check_rows batch rc={cp.returncode}')
    lines = cp.stdout.splitlines()
    if len(lines) != NSH + 1:
        die(f'check_rows batch output lines {len(lines)}')
    for i in range(NSH):
        exp = f'CHECK_ROWS PASS q=10 rows={expected_rows(i)} path={files[i]}'
        if lines[i] != exp:
            die(f'check_rows batch line {i}: {lines[i]!r}')
    if lines[-1] != f'CHECK_ROWS_BATCH_PASS q=10 files={NSH} rows={ROWS}':
        die(f'check_rows batch summary: {lines[-1]!r}')
    print(f'ROWS_CHECK_ALL_PASS shards={NSH} rows={ROWS}', flush=True)
    return ROWS


def negative_controls():
    ensure_checker()
    lines = (SH / 's_0000.txt').read_text().splitlines()[:3]
    if len(lines) != 3:
        die('negative control source')
    toks0 = list(map(int, lines[0].split()))
    if len(toks0) != 28:
        die('negative control token count')
    mutants = {}
    def add(name, mut):
        row = list(toks0)
        mut(row)
        if row == toks0:
            die(f'negative control {name} unchanged')
        mutants[name] = ' '.join(map(str, row)) + '\n'
    add('field_count', lambda r: r.pop())
    add('trailing_nonzero', lambda r: r.__setitem__(27, 1))
    add('L_identity', lambda r: r.__setitem__(0, r[0] + 1))
    add('n_identity', lambda r: r.__setitem__(18, r[18] + 1))
    add('D_identity', lambda r: r.__setitem__(19, r[19] + 1))
    add('delta_identity', lambda r: r.__setitem__(20, r[20] + 1))
    add('m_identity', lambda r: r.__setitem__(23, r[23] + 1))
    add('e_identity', lambda r: r.__setitem__(24, r[24] + 1))
    SCRATCH.mkdir(parents=True, exist_ok=True)
    valid = SCRATCH / 'neg_valid_row.txt'
    valid.write_text(lines[0] + '\n')
    rc, out, _ = run_checker_file(valid)
    if rc != 0 or out != 'CHECK_ROWS PASS q=10 rows=1':
        die('negative control valid row failed')
    rc2 = subprocess.run([str(BIN / 'verify_rows'), str(Q), str(valid)], capture_output=True, text=True)
    if rc2.returncode != 0 or rc2.stdout.strip() != 'VERIFY_ROWS PASS q=10 rows=1':
        die('saved verify_rows valid row failed')
    for name, text in sorted(mutants.items()):
        p = SCRATCH / f'neg_{name}.txt'
        p.write_text(text)
        rc, out, _ = run_checker_file(p)
        if rc == 0 or not out.startswith('FAIL'):
            die(f'check_rows accepted negative control {name}: {out}')
        rc2 = subprocess.run([str(BIN / 'verify_rows'), str(Q), str(p)], capture_output=True, text=True)
        if rc2.returncode == 0 or not rc2.stdout.startswith('FAIL'):
            die(f'saved verify_rows accepted negative control {name}: {rc2.stdout}')
    print(f'NEGATIVE_CONTROLS_PASS mutants={len(mutants)} rejected_by_both_checkers', flush=True)
    return len(mutants)


def check_saved_verify_log():
    log = PKG / 'logs/verify_rows_all390.log'
    if sha256_file(log) != VERIFY_ALL_LOG_SHA:
        die('verify_rows_all390.log SHA')
    lines = log.read_text().splitlines()
    if len(lines) != 391:
        die(f'verify_rows log line count {len(lines)}')
    for i in range(NSH):
        exp = f'VERIFY_ROWS PASS q=10 rows={expected_rows(i)}'
        if lines[i] != exp:
            die(f'verify_rows log line {i}: {lines[i]!r}')
    if lines[-1] != f'VERIFY_ROWS_ALL_PASS q=10 shards={NSH} rows={ROWS}':
        die('verify_rows summary line')
    err = PKG / 'logs/verify_rows_all390.stderr'
    if sha256_file(err) != VERIFY_ALL_STDERR_SHA:
        die('verify_rows log stderr SHA')
    done = PKG / 'logs/verify_rows_all390.done'
    if done.read_text() != 'VRFINISHED\n':
        die('verify_rows done marker')
    # live sample with the saved accepted verifier
    cp = subprocess.run([str(BIN / 'verify_rows'), str(Q), str(SH / 's_0000.txt')],
                        capture_output=True, text=True)
    if cp.returncode != 0 or cp.stdout.strip() != 'VERIFY_ROWS PASS q=10 rows=500000':
        die(f'live saved verify_rows sample: {cp.stdout!r}')
    print('SAVED_VERIFY_ROWS_LOG_PASS shards=390 rows=194586675', flush=True)


def provenance():
    for fname, hx in ACC_SRC.items():
        if sha256_file(SRC / fname) != hx:
            die(f'source {fname} SHA mismatch')
        if (D9 / 'src' / fname).exists() and sha256_file(D9 / 'src' / fname) != hx:
            die(f'source {fname} != accepted D9')
    for fname, hx in ACC_BIN.items():
        if sha256_file(BIN / fname) != hx:
            die(f'bin {fname} SHA mismatch')
        if (D9 / 'bin' / fname).exists() and sha256_file(D9 / 'bin' / fname) != hx:
            die(f'bin {fname} != accepted D9')
    for fname, hx in PACKAGE_SRC.items():
        if sha256_file(SRC / fname) != hx:
            die(f'package source {fname} SHA mismatch')
    for fname, hx in PACKAGE_BIN.items():
        if sha256_file(BIN / fname) != hx:
            die(f'package bin {fname} SHA mismatch')
    print(f'PROVENANCE_PASS accepted_files={len(ACC_SRC)+len(ACC_BIN)} package_new={len(PACKAGE_SRC)+len(PACKAGE_BIN)}', flush=True)


def parse_search_out(path):
    rows = {}
    done = None
    for raw in path.read_text().splitlines():
        if raw.startswith('ROW '):
            m = ROW_RE.match(raw)
            if not m:
                die(f'{path}: bad ROW {raw!r}')
            idx = int(m.group(1))
            if idx in rows:
                die(f'{path}: duplicate ROW {idx}')
            vals = tuple(map(int, m.groups()[1:]))
            rows[idx] = vals
        elif raw.startswith('DONE '):
            if done is not None:
                die(f'{path}: multiple DONE')
            m = DONE_RE.match(raw)
            if not m:
                die(f'{path}: bad DONE {raw!r}')
            q, nrows, nodes, leaves, valid, found = map(int, m.groups())
            done = {'q': q, 'rows': nrows, 'nodes': nodes, 'leaves': leaves,
                    'valid': valid, 'found': found}
        elif raw.strip() == '':
            continue
        else:
            die(f'{path}: unexpected line {raw!r}')
    if done is None:
        die(f'{path}: no DONE')
    return rows, done


def compare_ctrl_pair(path_a, path_b, label):
    ra, da = parse_search_out(path_a)
    rb, db = parse_search_out(path_b)
    if da != db:
        die(f'{label}: DONE mismatch {da} vs {db}')
    for key in ('q', 'rows', 'valid', 'found'):
        if da[key] != db[key]:
            die(f'{label}: DONE {key} mismatch')
    # per-row valid/found must agree for every ROW line; absent ROW means 0 valid/found
    keys = set(ra) | set(rb)
    for k in keys:
        va = ra.get(k, (None, None, None, None, 0, 0))[4:]
        vb = rb.get(k, (None, None, None, None, 0, 0))[4:]
        if va != vb:
            die(f'{label}: ROW {k} valid/found mismatch {va} vs {vb}')
    return da


def controls(do_fresh=True):
    summary = {}
    # saved outputs: validate structure, counts, realization, cross-mode agreement
    for group, qmap in CTRL_EXPECT.items():
        gdir = PKG / 'work' / group
        for q, nrows in sorted(qmap.items()):
            rows_path = gdir / f'rows_q{q}.txt'
            if len(rows_path.read_text().splitlines()) != nrows:
                die(f'{group} q={q}: saved rows count')
            modes = {}
            for mode, fname in [('mode0', f'out_q{q}_mode0.txt'),
                                ('mode1', f'out_q{q}_mode1.txt'),
                                ('noblev', f'out_q{q}_noblev.txt')]:
                p = gdir / fname
                rdict, done = parse_search_out(p)
                if done['q'] != q or done['rows'] != nrows:
                    die(f'{group} q={q} {mode}: q/rows mismatch {done}')
                if done['found'] != 0:
                    die(f'{group} q={q} {mode}: found!=0')
                if len(rdict) != nrows:
                    die(f'{group} q={q} {mode}: ROW count {len(rdict)} != {nrows}')
                for idx in range(nrows):
                    if idx not in rdict:
                        die(f'{group} q={q} {mode}: missing ROW {idx}')
                    m_, rho_, nodes_, leaves_, valid_, found_ = rdict[idx]
                    if valid_ < 1 or found_ != 0:
                        die(f'{group} q={q} {mode}: ROW {idx} not realized')
                modes[mode] = (rdict, done)
            # per-row valid/found equal across modes; totals equal
            for idx in range(nrows):
                vf = {modes[m][0][idx][4:] for m in modes}
                if len(vf) != 1:
                    die(f'{group} q={q}: row {idx} modes disagree {vf}')
            for key in ('rows', 'leaves', 'valid', 'found'):
                vals = {modes[m][1][key] for m in modes}
                if len(vals) != 1:
                    die(f'{group} q={q}: DONE {key} disagree {vals}')
            if modes['mode1'][1]['valid'] != CTRL_TOTAL_VALID[q]:
                die(f'{group} q={q}: expected valid {CTRL_TOTAL_VALID[q]} got {modes["mode1"][1]["valid"]}')
            # Audit observation: saved 'noblev' files are field-identical to saved
            # mode1 files (they were evidently produced with Blev pruning still
            # active).  Recorded, not used by the main search.
            if modes['noblev'][0] != modes['mode1'][0] or modes['noblev'][1] != modes['mode1'][1]:
                die(f'{group} q={q}: saved noblev not field-identical to mode1 (audit assumption)')
            summary[f'{group}_q{q}'] = modes['mode1'][1]
    total_rows = sum(v['rows'] for k, v in summary.items() if k.startswith('positive2')) + \
                 sum(v['rows'] for k, v in summary.items() if k.startswith('positive_highq'))
    total_valid = sum(v['valid'] for v in summary.values())
    if total_rows != 3590 or total_valid != 14534:
        die(f'control totals rows={total_rows} valid={total_valid}')
    print(f'CONTROLS_SAVED_PASS rows={total_rows} valid={total_valid} found=0 mode0=mode1=noblev', flush=True)

    fresh_info = {}
    if do_fresh:
        SCRATCH.mkdir(parents=True, exist_ok=True)
        # regenerate positive2 rows deterministically
        p2dir = SCRATCH / 'gen_positive2'
        if p2dir.exists():
            shutil.rmtree(p2dir)
        cp = subprocess.run([sys.executable, str(SRC / 'gen_positive2.py'), str(p2dir), '6', '6'],
                            capture_output=True, text=True)
        if cp.returncode != 0:
            die(f'gen_positive2.py failed: {cp.stderr}')
        for q in sorted(CTRL_EXPECT['positive2']):
            a = (p2dir / f'rows_q{q}.txt').read_bytes()
            b = (PKG / 'work/positive2' / f'rows_q{q}.txt').read_bytes()
            if a != b:
                die(f'fresh positive2 rows_q{q} differ from saved')
        # regenerate high-q rows deterministically (script writes work/positive_highq in cwd)
        cwd = SCRATCH / 'positive_highq_cwd'
        if cwd.exists():
            shutil.rmtree(cwd)
        cwd.mkdir(parents=True)
        cp = subprocess.run([sys.executable, str(SRC / 'gen_positive_highq.py')],
                            cwd=str(cwd), capture_output=True, text=True)
        if cp.returncode != 0:
            die(f'gen_positive_highq.py failed: {cp.stderr}')
        for q in sorted(CTRL_EXPECT['positive_highq']):
            a = (cwd / 'work/positive_highq' / f'rows_q{q}.txt').read_bytes()
            b = (PKG / 'work/positive_highq' / f'rows_q{q}.txt').read_bytes()
            if a != b:
                die(f'fresh positive_highq rows_q{q} differ from saved')

        # fresh fast_search runs on the freshly regenerated rows, all three modes
        env = dict(os.environ); env['OMP_NUM_THREADS'] = '1'
        fresh_summary = {}
        for group, qmap, base_dir in [
            ('positive2', CTRL_EXPECT['positive2'], p2dir),
            ('positive_highq', CTRL_EXPECT['positive_highq'], cwd / 'work/positive_highq')]:
            for q, nrows in sorted(qmap.items()):
                rows_file = base_dir / f'rows_q{q}.txt'
                fresh_mode_rows = {}
                for mode, binary, arg in [('mode0', BIN / 'fast_search', '0'),
                                          ('mode1', BIN / 'fast_search', '1'),
                                          ('noblev', BIN / 'fast_search_noblev', '2')]:
                    cp = subprocess.run([str(binary), str(q), str(rows_file), arg],
                                        capture_output=True, text=True, env=env)
                    if cp.returncode != 0:
                        die(f'fresh {group} q={q} {mode} rc={cp.returncode}: {cp.stderr}')
                    outdir = SCRATCH / 'fresh_ctrl_out'
                    outdir.mkdir(parents=True, exist_ok=True)
                    outf = outdir / f'{group}_q{q}_{mode}.txt'
                    outf.write_text(cp.stdout)
                    rd, dd = parse_search_out(outf)
                    ordered = {k: rd[k] for k in sorted(rd)}
                    fresh_mode_rows[mode] = (ordered, dd)
                    if mode in ('mode0', 'mode1'):
                        saved_rd, saved_dd = parse_search_out(PKG / 'work' / group / f'out_q{q}_{mode}.txt')
                        if dd != saved_dd or ordered != {k: saved_rd[k] for k in sorted(saved_rd)}:
                            die(f'fresh {group} q={q} {mode} differs from saved output')
                    else:
                        # Actual Blev-disabled run (mode 2).  Leaves/nodes may differ
                        # from the saved (mode1-equivalent) noblev files, but every
                        # row must be realized with identical valid/found to mode1.
                        if dd['q'] != q or dd['rows'] != nrows or dd['found'] != 0:
                            die(f'fresh {group} q={q} actual noblev DONE mismatch {dd}')
                        if dd['valid'] != fresh_mode_rows['mode1'][1]['valid']:
                            die(f'fresh {group} q={q} actual noblev valid mismatch')
                        for idx in range(nrows):
                            if idx not in rd:
                                die(f'fresh {group} q={q} actual noblev missing ROW {idx}')
                            if rd[idx][4:] != fresh_mode_rows['mode1'][0][idx][4:]:
                                die(f'fresh {group} q={q} actual noblev ROW {idx} valid/found mismatch')
                    fresh_summary[f'{group}_q{q}_{mode}'] = {
                        'nodes': dd['nodes'], 'leaves': dd['leaves'],
                        'valid': dd['valid'], 'found': dd['found']}
        fresh_info = fresh_summary
        print('CONTROLS_FRESH_PASS regenerated=3590 rows; mode0/mode1 fresh runs match saved all int fields; actual noblev(mode2) Blev-disabled runs realize all rows with valid/found equal to mode1, found=0', flush=True)

    # live actual-cell prefix differential: first 2,000 rows of s_0000
    prefix_file = SCRATCH / 'prefix2000_q10_m38.txt'
    with open(SH / 's_0000.txt', 'rb') as f:
        data = f.read()
    lines = data.split(b'\n')
    prefix_file.write_bytes(b'\n'.join(lines[:2000]) + b'\n')
    env = dict(os.environ); env['OMP_NUM_THREADS'] = '1'
    live = {}
    for mode, binary, arg in [('mode0', BIN / 'fast_search', '0'),
                              ('mode1', BIN / 'fast_search', '1'),
                              ('noblev', BIN / 'fast_search_noblev', '2')]:
        cp = subprocess.run([str(binary), str(Q), str(prefix_file), arg],
                            capture_output=True, text=True, env=env)
        if cp.returncode != 0:
            die(f'live prefix {mode} rc={cp.returncode}')
        outf = SCRATCH / f'prefix2000_{mode}.out'
        outf.write_text(cp.stdout)
        rd, dd = parse_search_out(outf)
        if dd['rows'] != 2000 or dd['leaves'] != 0 or dd['valid'] != 0 or dd['found'] != 0:
            die(f'live prefix {mode} nonzero: {dd}')
        live[mode] = dd
    if len({(d['leaves'], d['valid'], d['found']) for d in live.values()}) != 1:
        die('live prefix modes disagree on zeros')
    print(f'LIVE_PREFIX2000_PASS mode0_nodes={live["mode0"]["nodes"]} mode1_nodes={live["mode1"]["nodes"]} noblev_nodes={live["noblev"]["nodes"]} leaves=valid=found=0', flush=True)
    return {'saved_totals': {'rows': total_rows, 'valid': total_valid, 'found': 0},
            'fresh_runs': fresh_info, 'live_prefix2000': live}


def enumeration_slices():
    # exact count
    cp = subprocess.run([str(BIN / 'gen_rows_fast'), str(Q), str(M), str(MINL), 'count'],
                        capture_output=True, text=True)
    if cp.returncode != 0:
        die(f'gen_rows_fast count rc={cp.returncode}')
    exp_count = f'q=10 m=38 minL=30 rows={ROWS}'
    if cp.stdout.strip() != exp_count:
        die(f'gen_rows_fast count output {cp.stdout!r}')
    print(f'ENUM_COUNT_PASS {exp_count}', flush=True)

    # accepted gen_rows_stream prefix byte identity (first 500,000 rows)
    sh0 = SH / 's_0000.txt'
    sz0 = sh0.stat().st_size
    tmp_stream = SCRATCH / 'stream_prefix_500k.txt'
    SCRATCH.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    with open(tmp_stream, 'wb') as out:
        p1 = subprocess.Popen([str(BIN / 'gen_rows_stream'), str(Q), str(M), str(MINL), '/dev/stdout'],
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env)
        got = 0
        while got < sz0:
            b = p1.stdout.read(min(1 << 20, sz0 - got))
            if not b:
                break
            out.write(b)
            got += len(b)
        try:
            p1.kill()
        except Exception:
            pass
        p1.wait()
    if tmp_stream.read_bytes() != sh0.read_bytes():
        die('gen_rows_stream first 500k bytes != s_0000.txt')
    print(f'ENUM_STREAM_PREFIX_PASS bytes={sz0} sha={sha256_file(tmp_stream)}', flush=True)

    # canonical slices from gen_rows_fast compared byte-identically to saved shards
    slice_info = {}
    for idx, start, count in SLICE_PLAN:
        tmp = SCRATCH / f'slice_s_{idx:04d}.txt'
        cp = subprocess.run([str(BIN / 'gen_rows_fast'), str(Q), str(M), str(MINL),
                             'slice', str(start), str(count), str(tmp)],
                            capture_output=True, text=True)
        if cp.returncode != 0:
            die(f'gen_rows_fast slice {idx} rc={cp.returncode}')
        ref = SH / f's_{idx:04d}.txt'
        if tmp.read_bytes() != ref.read_bytes():
            die(f'gen_rows_fast slice shard {idx} not byte-identical')
        hx = sha256_file(tmp)
        slice_info[str(idx)] = {'start': start, 'count': count, 'sha256': hx}
        print(f'ENUM_SLICE_PASS shard={idx:04d} start={start} count={count} sha={hx}', flush=True)
        tmp.unlink()
    return {'count': ROWS, 'stream_prefix_500k_sha': sha256_file(tmp_stream),
            'slices': slice_info}


def parse_pkg_status_and_prior_logs():
    """Aggregate logs from saved package only; verify status.txt and SHA256SUMS_logs."""
    present = {}
    for p in sorted(LOGS.glob('s_*.out')):
        m = re.match(r'^s_(\d{4})\.out$', p.name)
        if not m:
            die(f'bad log name {p.name}')
        present[int(m.group(1))] = p
    if len(present) != len(list(LOGS.glob('s_*.out'))):
        die('duplicate log index')
    K = 0
    while K in present:
        K += 1
    extra = sorted(i for i in present if i >= K)
    # validate all present logs including nonprefix extras
    parsed = {}
    for i, p in present.items():
        raw = p.read_bytes()
        if not raw.endswith(b'\n'):
            die(f'log {p.name} no trailing newline')
        txt = raw.decode('ascii')
        if txt.count('\n') != 1:
            die(f'log {p.name} not one line')
        m = DONE_RE.match(txt[:-1])
        if not m:
            die(f'log {p.name} bad DONE')
        q, nrows, nodes, leaves, valid, found = map(int, m.groups())
        if q != Q or nrows != expected_rows(i) or leaves or valid or found or nodes < 0:
            die(f'log {p.name} content mismatch q={q} rows={nrows} zeros={leaves},{valid},{found}')
        parsed[i] = {'raw': raw, 'rows': nrows, 'nodes': nodes}
    # aggregate prefix K
    canon = hashlib.sha256()
    man = []
    rows = nodes = 0
    for i in range(K):
        d = parsed[i]
        canon.update(d['raw'])
        man.append(f'{sha256_bytes(d["raw"])}  s_{i:04d}.out\n'.encode())
        rows += d['rows']; nodes += d['nodes']
    canon_sha = canon.hexdigest()
    man_bytes = b''.join(man)
    man_sha = sha256_bytes(man_bytes)
    # historical 190 pins
    if K >= 190:
        c2 = hashlib.sha256(); m2 = b''; r2 = n2 = 0
        for i in range(190):
            d = parsed[i]
            c2.update(d['raw']); m2 += f'{sha256_bytes(d["raw"])}  s_{i:04d}.out\n'.encode()
            r2 += d['rows']; n2 += d['nodes']
        if (r2, n2, c2.hexdigest(), sha256_bytes(m2)) != \
           (HIST190_ROWS, HIST190_NODES, HIST190_CANON_SHA, HIST190_MANIFEST_SHA):
            die('historical 190-shard pins do not reproduce')
    else:
        die('saved package has fewer than 190 logs')
    # saved status.txt exact
    status_path = MDIR / 'status.txt'
    if sha256_file(status_path) != SAVED_STATUS_SHA:
        print(f'WARN status.txt SHA changed: {sha256_file(status_path)}', flush=True)
    expected_status = (f'shards_done={K}\nshards_total={NSH}\nrows={rows}\nnodes={nodes}\n'
                       f'leaves=0\nvalid=0\nfound=0\ncanonical_log_sha={canon_sha}\n'
                       f'log_manifest_sha={man_sha}\nresidual_shards={NSH-K}\n'
                       f'residual_rows={ROWS-rows}\nextra_nonprefix_logs={len(extra)}\n')
    if status_path.read_text() != expected_status:
        die('status.txt does not match recomputed saved-package prefix state')
    if sha256_file(status_path) != SAVED_STATUS_SHA:
        die('status.txt SHA differs from pinned saved status')
    # SHA256SUMS_logs must equal manifest of prefix K
    sums_path = LOGS / 'SHA256SUMS_logs'
    if sums_path.read_bytes() != man_bytes:
        die('SHA256SUMS_logs does not equal recomputed prefix manifest')
    if man_sha != SAVED_STATUS_MANIFEST_SHA:
        die('saved status manifest SHA differs from pin')
    if K != 223 or rows != SAVED223_ROWS or nodes != SAVED223_NODES or canon_sha != SAVED223_CANON_SHA:
        die(f'saved package prefix state changed: K={K} rows={rows} nodes={nodes} canon={canon_sha}')
    saved = {'shards_done': K, 'shards_total': NSH, 'rows': rows, 'nodes': nodes,
             'leaves': 0, 'valid': 0, 'found': 0, 'canonical_log_sha': canon_sha,
             'log_manifest_sha': man_sha, 'residual_shards': NSH - K,
             'residual_rows': ROWS - rows, 'extra_nonprefix_logs': len(extra)}
    print(f'SAVED_WALL_PASS prefix={K}/{NSH} rows={rows} nodes={nodes} canon={canon_sha} manifest={man_sha} residual_rows={ROWS-rows}', flush=True)
    return saved, parsed


def aggregate_combined(prior_parsed):
    """Merge saved logs with ext_logs/, validate, aggregate contiguous prefix and completed set."""
    all_present = dict(prior_parsed)
    if EXT.exists():
        for p in sorted(EXT.glob('s_*.out')):
            m = re.match(r'^s_(\d{4})\.out$', p.name)
            if not m:
                die(f'bad ext log name {p.name}')
            i = int(m.group(1))
            if i >= NSH:
                die(f'ext log index out of range {i}')
            if i in all_present:
                die(f'duplicate ext log index {i}')
            raw = p.read_bytes()
            if not raw.endswith(b'\n'):
                die(f'ext log {p.name} no newline')
            txt = raw.decode('ascii')
            if txt.count('\n') != 1:
                die(f'ext log {p.name} not one line')
            m2 = DONE_RE.match(txt[:-1])
            if not m2:
                die(f'ext log {p.name} bad DONE')
            q, nrows, nodes, leaves, valid, found = map(int, m2.groups())
            if q != Q or nrows != expected_rows(i) or leaves or valid or found or nodes < 0:
                die(f'ext log {p.name} content mismatch')
            all_present[i] = {'raw': raw, 'rows': nrows, 'nodes': nodes}
    K = 0
    while K in all_present:
        K += 1
    extra = sorted(i for i in all_present if i >= K)
    def agg(indices):
        canon = hashlib.sha256(); man = []; rows = nodes = 0
        for i in indices:
            d = all_present[i]
            canon.update(d['raw'])
            man.append(f'{sha256_bytes(d["raw"])}  s_{i:04d}.out\n'.encode())
            rows += d['rows']; nodes += d['nodes']
        mb = b''.join(man)
        return {'count': len(indices), 'rows': rows, 'nodes': nodes,
                'canonical_log_sha': canon.hexdigest(), 'log_manifest_sha': sha256_bytes(mb)}
    pref = agg(list(range(K)))
    comp = agg(sorted(all_present))
    res = {
        'present_count': len(all_present),
        'contiguous_prefix_shards': K,
        'contiguous_prefix': pref,
        'completed_set': comp,
        'extra_nonprefix_indices': extra,
        'residual_shards_after_prefix': NSH - K,
        'residual_rows_after_prefix': ROWS - pref['rows'],
        'residual_indices_after_prefix': [i for i in range(NSH) if i not in all_present],
        'complete_all_390': (K == NSH),
        'leaves': 0, 'valid': 0, 'found': 0,
        'exclusion_claimed': bool(K == NSH),
    }
    mode = 'COMPLETE' if K == NSH else 'PARTIAL'
    print(f'COMBINED_WALL_{mode} prefix={K}/{NSH} prefix_rows={pref["rows"]} prefix_nodes={pref["nodes"]} '
          f'canon={pref["canonical_log_sha"]} manifest={pref["log_manifest_sha"]} '
          f'completed_shards={comp["count"]} completed_rows={comp["rows"]} completed_nodes={comp["nodes"]} '
          f'extras={len(extra)} residual_shards={NSH-K} residual_rows={ROWS-pref["rows"]}', flush=True)
    if K < NSH:
        print('NOT_AN_EXCLUSION: partial exact wall only (search incomplete)', flush=True)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fast', action='store_true', help='skip deep rehash/row checker/controls rerun/slices')
    ap.add_argument('--wall-only', action='store_true', help='only search wall aggregation')
    ap.add_argument('--skip-deep', action='store_true')
    ap.add_argument('--skip-rows', action='store_true')
    ap.add_argument('--skip-controls', action='store_true')
    ap.add_argument('--slices', action='store_true', help='run slow re-enumeration count/stream/slices')
    ap.add_argument('--all', action='store_true', help='run every stage including slices')
    ap.add_argument('--write-cert', action='store_true')
    ap.add_argument('--cert-path', default=str(HERE / 'certificate.json'))
    args = ap.parse_args()

    cert = {'cell': {'q': Q, 'm': M, 'minL': MINL},
            'arithmetic': 'exact Python int / SHA-256 and C++ long long / __int128 only'}
    if args.wall_only:
        saved, prior_parsed = parse_pkg_status_and_prior_logs()
        wall = aggregate_combined(prior_parsed)
        cert['saved_wall'] = saved
        cert['combined_wall'] = wall
        if args.write_cert:
            Path(args.cert_path).write_text(json.dumps(cert, indent=2, sort_keys=True) + '\n')
        print('VERIFY_D1_WALL_PASS' if wall['complete_all_390'] else 'VERIFY_D1_WALL_PARTIAL')
        return

    provenance()
    recs, meta_sha = load_meta()
    man_sha = load_shard_manifest(recs)
    cert['row_list'] = {'meta_sha256': meta_sha, 'shards_manifest_sha256': man_sha,
                        'rows': ROWS, 'bytes': BYTES, 'concat_sha256': ROW_SHA,
                        'shards': NSH, 'chunk': CHUNK, 'last_shard_rows': LAST}
    do_deep = not (args.fast or args.skip_deep)
    do_rows = not (args.fast or args.skip_rows)
    do_ctrl = not (args.fast or args.skip_controls)
    do_slices = args.slices or args.all
    if do_deep:
        deep = deep_rehash(recs)
        cert['row_list']['deep_rehash'] = deep
    else:
        print('SKIP deep rehash', flush=True)
    if do_rows:
        checked = check_all_rows()
        neg = negative_controls()
        check_saved_verify_log()
        cert['row_list']['independent_check'] = {'rows_checked': checked, 'negative_controls': neg,
                                                 'saved_verify_rows_log_sha256': VERIFY_ALL_LOG_SHA,
                                                 'result': 'PASS'}
    else:
        print('SKIP independent row check', flush=True)
    if do_ctrl:
        cert['controls'] = controls(do_fresh=True)
    else:
        print('SKIP controls', flush=True)
    if do_slices:
        cert['enumeration'] = enumeration_slices()
    else:
        print('SKIP enumeration slices (use --slices or --all)', flush=True)
    saved, prior_parsed = parse_pkg_status_and_prior_logs()
    wall = aggregate_combined(prior_parsed)
    cert['saved_wall'] = saved
    cert['combined_wall'] = wall
    # summary / complete check
    if wall['complete_all_390']:
        summary = HERE / 'search_q10_m38.out'
        summary.write_text(f'DONE q=10 rows={wall["contiguous_prefix"]["rows"]} nodes={wall["contiguous_prefix"]["nodes"]} leaves=0 valid=0 found=0 time=sharded\n')
    if args.write_cert:
        Path(args.cert_path).write_text(json.dumps(cert, indent=2, sort_keys=True) + '\n')
        print(f'CERT_WRITTEN {args.cert_path}', flush=True)
    print('VERIFY_D1_ALL_PASS' if wall['complete_all_390'] else 'VERIFY_D1_SAVED_AUDIT_PASS_PARTIAL_WALL', flush=True)


if __name__ == '__main__':
    main()

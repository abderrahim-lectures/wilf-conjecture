#!/usr/bin/env python3
"""Exact verifier for D9: direct Kunz cell (q,m)=(10,37).

All assertions use Python integers / exact SHA-256.  No floating point occurs
in any assertion or certificate check.  Source audit: C++ sources and compiled
binaries are checked by SHA-256 against the accepted D6 toolchain and against
the prior beyond-8 D10 package (read-only; row shards reused in place).

Checks:
  * audited sources and binaries SHA-256 match accepted D6 and prior D10;
  * row-shard manifest SHA-256 and meta SHA-256 match the prior package;
  * --deep: re-hash all 280 row shards (8,623,036,506 bytes), verify each
    manifest entry, total line count 139,661,324, and concatenated row-list
    SHA-256 670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20;
  * meta fields rows/bytes/shards/chunk/last_shard_rows match;
  * full prior row-verifier log is exact 'VERIFY_ROWS PASS q=10 rows=139661324'
    with recorded SHA-256, and our independently rerun sample log on s_0000 is
    exact 'VERIFY_ROWS PASS q=10 rows=500000';
  * all completed D9 shard search logs are contiguous from s_0000, each has
    exactly one DONE line with q=10, expected row count (500000; last 161324),
    leaves=valid=found=0; exact aggregate rows/nodes and canonical log SHA;
  * if all 280 logs are present, summary search_q10_m37.out must match totals;
    otherwise status.txt (if present) must match the exact partial state and
    the verifier prints VERIFY_D9_SAVED_PARTIAL (not an exclusion claim);
  * positive controls: mode 0, mode 1, and Blev-disabled agree per row on
    valid/found for all 3,490 genuine m<=6 semigroups (q=2..6) and 100 genuine
    q=7..10 semigroups; all genuine rows realized (valid>0), found=0.
"""
import hashlib, os, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
REPO = HERE.parents[2]
PREV8 = REPO / 'research/topheavy-beyond-8/D10_m37_q10'
PREV_D6 = REPO / 'research/topheavy-beyond-6/D6'

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b: break
            h.update(b)
    return h.hexdigest()

def die(msg):
    raise AssertionError(msg)

SRC_HASHES = {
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
BIN_HASHES = {
    'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'gen_rows': '64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba',
    'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
    'fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
    'verify_rows': 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc',
    'compare_multiset': '97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc',
}
PRIOR_BIN_MATCH = {k: BIN_HASHES[k] for k in ('fast_search','gen_rows','gen_rows_stream','verify_rows')}

Q = 10; M = 37
ROWS = 139661324
NSH = 280
CHUNK = 500000
LAST_ROWS = ROWS - (NSH - 1) * CHUNK
ROW_BYTES = 8623036506
ROW_SHA = '670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20'
SHARD_MANIFEST_SHA = '40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac'
META_SHA = 'd362c2f9525f36cde0e57f7e1deea845bdc580c24fbda8d775f6bc3009f6f34b'
VERIFY_LOG_SHA = 'dc6cbaee655e72768bc93a2c8d34a3f425ac8b2cf3b9576ac3d22df6497dde3b'
SAMPLE_VERIFY_SHA = '0a5df1896edda57e1c4f89bfc6659bd9ff32069e161abac835cea9854722173d'
DEEP_AUDIT_LOG_SHA = 'fd739e55d8d408e79b8b77a4e9367c5691647f4ee4420cee2e39ffaa09ea4ca2'

DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

def parse_done_line(line, path):
    m = DONE_RE.match(line)
    if not m: die(f'{path}: malformed DONE {line!r}')
    q,rows,nodes,leaves,valid,found = map(int, m.groups()[:6])
    return dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found)

def parse_done(path, expect_q=None, expect_rows=None):
    lines = [l.rstrip('\n') for l in open(path)]
    d = [l for l in lines if l.startswith('DONE ')]
    if len(d) != 1: die(f'{path}: expected 1 DONE line, got {len(d)}')
    r = parse_done_line(d[0], path)
    if expect_q is not None and r['q'] != expect_q: die(f'{path}: q {r["q"]}!={expect_q}')
    if expect_rows is not None and r['rows'] != expect_rows: die(f'{path}: rows {r["rows"]}!={expect_rows}')
    return r

def parse_controls(path):
    rows = {}; done = None
    for ln in open(path):
        ln = ln.rstrip('\n')
        if ln.startswith('ROW '):
            m = ROW_RE.match(ln)
            if not m: die(f'bad ROW line in {path}: {ln}')
            idx = int(m.group(1)); vals = tuple(map(int, m.groups()[1:]))
            if idx in rows: die(f'duplicate ROW {idx} in {path}')
            rows[idx] = vals
        elif ln.startswith('DONE '):
            if done is not None: die(f'multiple DONE in {path}')
            done = parse_done_line(ln, path)
    if done is None: die(f'no DONE in {path}')
    return rows, done

def check_controls(prefix, qs, expected_valid, expect_rows):
    for q in qs:
        base = Path(str(prefix).replace('{q}', str(q)))
        modes = {}
        for mode in ('mode0','mode1','noblev'):
            p = Path(f'{base}_{mode}.txt')
            if not p.exists(): die(f'missing control output {p}')
            modes[mode] = parse_controls(p)
        rows1, done1 = modes['mode1']
        if done1['q'] != q: die(f'control q mismatch {base}')
        if done1['rows'] != expect_rows[q]: die(f'control rows {base} {done1["rows"]}!={expect_rows[q]}')
        if done1['valid'] != expected_valid[q]: die(f'control valid {base} {done1["valid"]}!={expected_valid[q]}')
        if done1['found'] != 0: die(f'control found nonzero {base}')
        if len(rows1) != expect_rows[q]: die(f'not all control rows realized: {base} {len(rows1)}')
        for mode in ('mode0','noblev'):
            rowsx, donex = modes[mode]
            if donex['valid'] != done1['valid'] or donex['found'] != done1['found']:
                die(f'control aggregate mismatch {base} {mode}: {donex} vs {done1}')
            if set(rowsx) != set(rows1):
                die(f'control row set mismatch {base} {mode}')
            for idx in rows1:
                if rowsx[idx][4:6] != rows1[idx][4:6]:
                    die(f'control per-row valid/found mismatch {base} {mode} row {idx}')
        for idx, v in rows1.items():
            if v[4] <= 0: die(f'control row {idx} not realized in {base}')

def main():
    deep = '--deep' in sys.argv[1:]
    require_complete = '--require-complete' in sys.argv[1:]
    # 1. sources and binaries, prior accepted match
    for name, h in SRC_HASHES.items():
        p = HERE / 'src' / name
        if not p.exists(): die(f'missing source {p}')
        got = sha256(p)
        if got != h: die(f'source {name} sha {got}!={h}')
    for name, h in BIN_HASHES.items():
        p = HERE / 'bin' / name
        if not p.exists(): die(f'missing binary {p}')
        got = sha256(p)
        if got != h: die(f'binary {name} sha {got}!={h}')
    print('SOURCE/BINARY SHA OK (matches accepted D6 toolchain)')
    if PREV_D6.exists() or PREV8.exists():
        for name, h in PRIOR_BIN_MATCH.items():
            for base in (PREV_D6 / 'bin', PREV8 / 'bin'):
                p = base / name
                if p.exists():
                    got = sha256(p)
                    if got != h: die(f'prior binary {p} sha {got}!={h}')
        for name, h in SRC_HASHES.items():
            p = PREV_D6 / 'src' / name
            if p.exists():
                got = sha256(p)
                if got != h: die(f'prior source {p} sha {got}!={h}')
        print('PRIOR D6/D10 SOURCE/BINARY SHA MATCH OK')

    # 2. shard manifest, meta, row-list deep audit
    mdir = HERE / 'work/m37'
    shdir = PREV8 / 'work/m37/shards_rows_q10_m37'
    sm_local = mdir / 'shards_rows_q10_m37/SHA256SUMS'
    if not sm_local.exists() or sha256(sm_local) != SHARD_MANIFEST_SHA:
        die('local shard manifest hash mismatch')
    meta = mdir / 'rows_q10_m37.meta.txt'
    if not meta.exists() or sha256(meta) != META_SHA: die('meta hash mismatch')
    sman = {}
    for ln in open(sm_local):
        h, name = ln.split(); sman[name] = h
    if len(sman) != NSH: die(f'shard manifest entries {len(sman)}!={NSH}')
    ml = meta.read_text().splitlines()
    expect_meta = ['q=10 m=37 minL=30', f'rows={ROWS}', f'bytes={ROW_BYTES}',
                   f'sha256={ROW_SHA}', f'shards={NSH}', f'chunk={CHUNK}',
                   f'last_shard_rows={LAST_ROWS}']
    if ml[:7] != expect_meta: die(f'meta header mismatch: {ml[:7]}')
    if len(ml) != 7 + NSH: die(f'meta lines {len(ml)}!={7+NSH}')
    meta_by_name = {}
    for ln in ml[7:]:
        parts = ln.split()
        if len(parts) != 4: die(f'bad meta shard line {ln}')
        name, sz, nrows, h = parts[0], int(parts[1]), int(parts[2]), parts[3]
        meta_by_name[name] = (sz, nrows, h)
    if len(meta_by_name) != NSH: die('meta duplicate shards')
    missing = 0
    for i in range(NSH):
        name = f's_{i:04d}.txt'
        if name not in sman or name not in meta_by_name: die(f'missing manifest/meta entry {name}')
        h = sman[name]
        sz, nrows, mh = meta_by_name[name]
        if h != mh: die(f'manifest/meta hash mismatch {name}')
        exp_rows = CHUNK if i < NSH - 1 else LAST_ROWS
        if nrows != exp_rows: die(f'meta row count {name} {nrows}!={exp_rows}')
        p = shdir / name
        if not p.exists():
            missing += 1
            continue
        if p.stat().st_size != sz: die(f'shard size mismatch {name}')
    da = HERE / 'logs/deep_shard_audit.out'
    da_ok = False
    if da.exists() and sha256(da) == DEEP_AUDIT_LOG_SHA:
        dt = da.read_text()
        da_ok = ('bad 0 bytes 8623036506 lines 139661324 concat_sha ' + ROW_SHA in dt
                 and 'DEEP_AUDIT_PASS' in dt)
    if missing == 0:
        print(f'SHARD MANIFEST/META/SIZES OK shards={NSH} rows={ROWS}')
    else:
        if not da_ok: die(f'{missing}/{NSH} prior row shards absent and saved deep audit log missing/hash/content mismatch')
        print(f'SHARD MANIFEST/META OK; LIVE PRIOR SHARDS ABSENT={missing}/{NSH}; SAVED DEEP AUDIT LOG SHA OK (external deletion; see logs/deletion_note.txt)')
    if deep:
        if missing == 0:
            ch = hashlib.sha256(); total_lines = 0; total_bytes = 0
            for i in range(NSH):
                name = f's_{i:04d}.txt'; p = shdir / name
                h = hashlib.sha256()
                with open(p, 'rb') as f:
                    while True:
                        b = f.read(1 << 20)
                        if not b: break
                        h.update(b); ch.update(b); total_bytes += len(b); total_lines += b.count(b'\n')
                if h.hexdigest() != sman[name]: die(f'shard sha mismatch {name}')
            if ch.hexdigest() != ROW_SHA: die(f'concatenated shard sha {ch.hexdigest()}!={ROW_SHA}')
            if total_lines != ROWS: die(f'row lines {total_lines}!={ROWS}')
            if total_bytes != ROW_BYTES: die(f'row bytes {total_bytes}!={ROW_BYTES}')
            print(f'DEEP ROW LIST LIVE OK rows={ROWS} bytes={ROW_BYTES} shards={NSH} sha={ROW_SHA}')
        else:
            if not da_ok: die('saved deep audit log missing/hash/content mismatch')
            print(f'SAVED DEEP ROW LIST AUDIT OK (live shards absent: external deletion; log SHA {DEEP_AUDIT_LOG_SHA})')

    # 3. row verifier provenance log + independent sample rerun log
    vr = mdir / 'verify_rows_q10_m37.out'
    if not vr.exists() or sha256(vr) != VERIFY_LOG_SHA: die('prior verify_rows log missing/hash mismatch')
    if vr.read_text().strip() != f'VERIFY_ROWS PASS q={Q} rows={ROWS}': die('prior verify_rows content mismatch')
    sv = HERE / 'logs/verify_rows_sample_s0000_d9.out'
    if not sv.exists() or sha256(sv) != SAMPLE_VERIFY_SHA: die('sample verify_rows log missing/hash mismatch')
    if sv.read_text().strip() != f'VERIFY_ROWS PASS q={Q} rows={CHUNK}': die('sample verify_rows content mismatch')
    print('VERIFY_ROWS PRIOR FULL LOG + INDEPENDENT SAMPLE LOG OK')

    # 4. completed search logs
    logdir = mdir / 'logs_rows_q10_m37'
    logs = sorted(logdir.glob('s_*.out'))
    K = len(logs)
    if K == 0: die('no search logs')
    for idx, p in enumerate(logs):
        if p.name != f's_{idx:04d}.out': die(f'noncontiguous logs: expected s_{idx:04d}.out got {p.name}')
    tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
    canon = hashlib.sha256()
    for i, p in enumerate(logs):
        raw = p.read_bytes(); canon.update(raw)
        lines = raw.decode().rstrip('\n').split('\n')
        if len(lines) != 1: die(f'log has extra lines {p}: {len(lines)}')
        exp_rows = CHUNK if i < NSH - 1 else LAST_ROWS
        d = parse_done(p, expect_q=Q, expect_rows=exp_rows)
        if d['leaves'] != 0 or d['valid'] != 0 or d['found'] != 0:
            die(f'nonzero leaves/valid/found in {p}: {d}')
        tot_rows += d['rows']; tot_nodes += d['nodes']
        tot_leaves += d['leaves']; tot_valid += d['valid']; tot_found += d['found']
    canon_hex = canon.hexdigest()
    lm = logdir / 'SHA256SUMS_logs'
    if lm.exists():
        for ln in open(lm):
            h, name = ln.split()
            if sha256(logdir / name) != h: die(f'log manifest mismatch {name}')
    complete = (K == NSH)
    if complete:
        if tot_rows != ROWS: die(f'total rows {tot_rows}!={ROWS}')
        summary = mdir / 'search_q10_m37.out'
        if not summary.exists(): die('missing final summary search_q10_m37.out')
        txt = summary.read_text().strip()
        expect = f'DONE q={Q} rows={ROWS} nodes={tot_nodes} leaves=0 valid=0 found=0 time=sharded'
        if txt != expect: die(f'summary mismatch: {txt!r} != {expect!r}')
        print(f'SEARCH LOGS COMPLETE shards={K}/{NSH} rows={ROWS} nodes={tot_nodes} leaves=valid=found=0')
        print(f'CANONICAL_LOG_SHA={canon_hex}')
        print(f'SUMMARY_SHA={sha256(summary)}')
    else:
        status = mdir / 'status.txt'
        if status.exists():
            st = dict(line.split('=',1) for line in status.read_text().splitlines() if '=' in line)
            if int(st.get('shards_done', -1)) != K: die('status shards_done mismatch')
            if int(st.get('rows', -1)) != tot_rows: die('status rows mismatch')
            if int(st.get('nodes', -1)) != tot_nodes: die('status nodes mismatch')
            if st.get('canonical_log_sha') != canon_hex: die('status canonical sha mismatch')
            if lm.exists() and st.get('log_manifest_sha') != sha256(lm): die('status log_manifest_sha mismatch')
        print(f'SEARCH LOGS PARTIAL shards={K}/{NSH} rows={tot_rows} nodes={tot_nodes} leaves=valid=found=0')
        print(f'CANONICAL_LOG_SHA={canon_hex}')
        if require_complete: die(f'incomplete: {K}/{NSH} shards')
        print(f'VERIFY_D9_SAVED_PARTIAL shards={K}/{NSH} (NOT an exclusion claim; 280/280 required)')

    # 5. sample shard rerun if present
    rr = mdir / 'rerun_s_0000.out'
    if rr.exists():
        d0 = parse_done(logdir / 's_0000.out', expect_q=Q, expect_rows=CHUNK)
        dr = parse_done(rr, expect_q=Q, expect_rows=CHUNK)
        for k in ('rows','nodes','leaves','valid','found'):
            if dr[k] != d0[k]: die(f'rerun s_0000 mismatch on {k}: {dr} vs {d0}')
        print(f'SAMPLE SHARD RERUN OK s_0000 nodes={dr["nodes"]}')

    # 6. positive controls
    pv2 = {2:89, 3:410, 4:1502, 5:3715, 6:8534}
    pr2 = {2:57, 3:202, 4:488, 5:977, 6:1766}
    check_controls(HERE / 'work/positive2/out_q{q}', range(2, 7), pv2, pr2)
    check_controls(HERE / 'work/positive2_recheck/out_q{q}', range(2, 7), pv2, pr2)
    phq = {7:58, 8:83, 9:82, 10:61}
    prhq = {7:25, 8:25, 9:25, 10:25}
    check_controls(HERE / 'work/positive_highq/out_q{q}', range(7, 11), phq, prhq)
    check_controls(HERE / 'work/positive_highq_recheck/out_q{q}', range(7, 11), phq, prhq)
    for label, pfx_a, pfx_b, qs in (
        ('positive2', HERE / 'work/positive2/out_q{q}', HERE / 'work/positive2_recheck/out_q{q}', range(2, 7)),
        ('positive_highq', HERE / 'work/positive_highq/out_q{q}', HERE / 'work/positive_highq_recheck/out_q{q}', range(7, 11))):
        for q in qs:
            for mode in ('mode0','mode1','noblev'):
                pa = Path(str(pfx_a).replace('{q}', str(q)) + f'_{mode}.txt')
                pb = Path(str(pfx_b).replace('{q}', str(q)) + f'_{mode}.txt')
                ra, da_ = parse_controls(pa); rb, db_ = parse_controls(pb)
                if (da_['valid'], da_['found']) != (db_['valid'], db_['found']): die(f'recheck aggregate mismatch {label} q={q} {mode}')
                if set(ra) != set(rb): die(f'recheck row set mismatch {label} q={q} {mode}')
                for idx in ra:
                    if ra[idx][4:6] != rb[idx][4:6]: die(f'recheck per-row mismatch {label} q={q} {mode} row={idx}')
    print('POSITIVE CONTROLS OK (copied + fresh D9 recheck: mode0=mode1=noblev per row; all genuine rows realized)')
    if complete:
        print('VERIFY_D9_ALL_PASSED')
    elif not require_complete:
        pass
if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('VERIFY_D9_FAILED:', e)
        sys.exit(1)

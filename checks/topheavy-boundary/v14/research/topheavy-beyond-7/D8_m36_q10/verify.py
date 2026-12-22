#!/usr/bin/env python3
"""Exact certificate verifier for D8: direct Kunz cell (q,m)=(10,36).

All assertions use Python integers / exact SHA-256 checks.  No floating point
occurs in any assertion or certificate check.

Checks:
  * audited inherited C++ sources and recompiled binaries match exact SHA-256
    (and match the prior accepted D6 binaries when present);
  * row-list SHA-256 is reproduced by concatenating the 198 deterministic
    500000-row shards in order, with exact total line count 98,753,235;
  * all 198 shard-input SHA-256 entries in shards/SHA256SUMS re-verify
    (--deep; also done by default);
  * independent row-checker log is exactly
    'VERIFY_ROWS PASS q=10 rows=98753235';
  * every one of the 198 shard search logs agrees with its SHA-256 manifest,
    has exactly one DONE line with the expected row count, q=10, and
    leaves=0 valid=0 found=0; exact totals rows/nodes;
  * aggregate summary and canonical concatenated-log SHA-256 match;
  * sample shard s_0000 rerun matches exact nodes/leaves/valid/found;
  * positive controls: mode 0, mode 1 and Blev-disabled agree per row on
    valid/found for all 3490 genuine m<=6 semigroups (q=2..6) and 100 genuine
    q=7..10 semigroups; every genuine row is realized (valid>0), found=0, and
    aggregate valid totals match the accepted D6 values.
"""
import hashlib, os, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PREV8 = REPO / '.ultramath/smxy17cya/m8'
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
PRIOR_BIN_MATCH = {k: BIN_HASHES[k] for k in ('fast_search','gen_rows','gen_rows_stream')}

Q = 10
M = 36
ROWS = 98753235
NODES = 13426025480
NSH = 198
CHUNK = 500000
ROW_SHA = '8290b6bfcf664afdcd3e77a41eb96450102b7a51ae63ae46eebd55d6c3c4ada7'
SHARD_MANIFEST_SHA = '0f2c31716c877e6db88a86e57c707d812f2a1124e1b37b94f202c2c38a4b9446'
LOG_MANIFEST_SHA = 'b02acd1df9de6ad81442b645ec13b2045114f041fd7d2cf7be3dd1ffed972d13'
VERIFY_LOG_SHA = 'd2fd7d232f3212443045a8b615ecd37f6a0e7a9523e752567c7ed94820958720'
SUMMARY_SHA = '399b54e2b2a3f0b17391c3fbfe7e9ee31cf178a2fedd4031d7c53c0b55afb99c'
CANONICAL_LOG_SHA = '4daf7d0b842f47df64e8843b75eeeeb3407cb7a30d02df97f4c3ebbbcb28a932'

DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

def parse_done_line(line, path):
    m = DONE_RE.match(line)
    if not m: die(f'{path}: malformed DONE {line!r}')
    q,rows,nodes,leaves,valid,found = map(int, m.groups())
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
    # 1. sources and binaries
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
    print('SOURCE/BINARY SHA OK')
    if PREV_D6.exists() or PREV8.exists():
        for name, h in PRIOR_BIN_MATCH.items():
            for base in (PREV_D6 / 'bin', PREV8):
                p = base / name
                if p.exists():
                    got = sha256(p)
                    if got != h: die(f'prior binary {p} sha {got}!={h}')
        for name, h in SRC_HASHES.items():
            p = PREV_D6 / 'src' / name
            if p.exists():
                got = sha256(p)
                if got != h: die(f'prior source {p} sha {got}!={h}')
        print('PRIOR D6/m8 SOURCE/BINARY SHA MATCH OK')

    mdir = HERE / 'work/m36'
    shdir = mdir / 'shards_rows_q10_m36'
    logdir = mdir / 'logs_rows_q10_m36'
    sm = shdir / 'SHA256SUMS'
    lm = logdir / 'SHA256SUMS_logs'
    if not sm.exists() or sha256(sm) != SHARD_MANIFEST_SHA: die('shard manifest hash mismatch')
    if not lm.exists() or sha256(lm) != LOG_MANIFEST_SHA: die('log manifest hash mismatch')

    # 2. shard manifest + full concatenated row-list hash/line count
    sman = {}
    for ln in open(sm):
        h, name = ln.split()
        sman[name] = h
    if len(sman) != NSH: die(f'shard manifest entries {len(sman)}!={NSH}')
    ch = hashlib.sha256(); total_lines = 0; total_bytes = 0
    for i in range(NSH):
        name = f's_{i:04d}.txt'
        fp = shdir / name
        if not fp.exists(): die(f'missing shard {fp}')
        if sman.get(name) is None: die(f'shard manifest missing {name}')
        h = hashlib.sha256()
        with open(fp, 'rb') as f:
            while True:
                b = f.read(1 << 20)
                if not b: break
                h.update(b); ch.update(b); total_bytes += len(b)
                total_lines += b.count(b'\n')
        got = h.hexdigest()
        if got != sman[name]: die(f'shard sha mismatch {fp}')
    if ch.hexdigest() != ROW_SHA: die(f'concatenated shard sha {ch.hexdigest()}!={ROW_SHA}')
    if total_lines != ROWS: die(f'row lines {total_lines}!={ROWS}')
    print(f'ROW LIST OK rows={ROWS} shards={NSH} sha={ROW_SHA} bytes={total_bytes}')

    # 3. independent row-checker log
    vr = mdir / 'verify_rows_q10_m36.out'
    if not vr.exists(): die(f'missing verify_rows log {vr}')
    vtxt = open(vr).read().strip()
    if vtxt != f'VERIFY_ROWS PASS q={Q} rows={ROWS}': die(f'verify_rows log content: {vtxt}')
    if sha256(vr) != VERIFY_LOG_SHA: die('verify_rows log hash mismatch')
    print('VERIFY_ROWS LOG OK')

    # 4. all 198 search shard logs
    lman = {}
    for ln in open(lm):
        h, name = ln.split()
        lman[name] = h
    if len(lman) != NSH: die(f'log manifest entries {len(lman)}!={NSH}')
    tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
    canon = hashlib.sha256()
    for i in range(NSH):
        name = f's_{i:04d}.out'
        lp = logdir / name
        if not lp.exists(): die(f'missing log {lp}')
        if sha256(lp) != lman.get(name): die(f'log sha mismatch {lp}')
        raw = lp.read_bytes()
        canon.update(raw)
        lines = raw.decode().rstrip('\n').split('\n')
        if len(lines) != 1: die(f'log has extra lines {lp}: {len(lines)}')
        exp_rows = CHUNK if i < NSH - 1 else ROWS - (NSH - 1) * CHUNK
        d = parse_done(lp, expect_q=Q, expect_rows=exp_rows)
        if d['leaves'] != 0 or d['valid'] != 0 or d['found'] != 0:
            die(f'nonzero leaves/valid/found in {lp}: {d}')
        tot_rows += d['rows']; tot_nodes += d['nodes']; tot_leaves += d['leaves']
        tot_valid += d['valid']; tot_found += d['found']
    if (tot_rows, tot_nodes, tot_leaves, tot_valid, tot_found) != (ROWS, NODES, 0, 0, 0):
        die(f'aggregate mismatch: {(tot_rows, tot_nodes, tot_leaves, tot_valid, tot_found)}')
    if canon.hexdigest() != CANONICAL_LOG_SHA: die(f'canonical log sha {canon.hexdigest()}!={CANONICAL_LOG_SHA}')
    sp = mdir / 'search_q10_m36.out'
    if sha256(sp) != SUMMARY_SHA: die('summary sha mismatch')
    ds = parse_done(sp, expect_q=Q, expect_rows=ROWS)
    if (ds['nodes'], ds['leaves'], ds['valid'], ds['found']) != (NODES, 0, 0, 0):
        die(f'summary mismatch: {ds}')
    print(f'SEARCH LOGS OK shards={NSH} rows={ROWS} nodes={NODES} leaves=valid=found=0 canonical_sha={CANONICAL_LOG_SHA}')

    # 5. sample shard rerun
    rr = mdir / 'rerun_s_0000.out'
    d0 = parse_done(logdir / 's_0000.out', expect_q=Q, expect_rows=CHUNK)
    dr = parse_done(rr, expect_q=Q, expect_rows=CHUNK)
    for k in ('rows','nodes','leaves','valid','found'):
        if dr[k] != d0[k]: die(f'rerun s_0000 mismatch on {k}: {dr} vs {d0}')
    if dr['nodes'] != 14020512: die(f'rerun s_0000 nodes {dr["nodes"]}')
    print('SAMPLE SHARD RERUN OK s_0000 nodes=14020512')

    # 6. positive controls
    pv2 = {2:89, 3:410, 4:1502, 5:3715, 6:8534}
    pr2 = {2:57, 3:202, 4:488, 5:977, 6:1766}
    check_controls(HERE / 'work/positive2/out_q{q}', range(2, 7), pv2, pr2)
    phq = {7:58, 8:83, 9:82, 10:61}
    prhq = {7:25, 8:25, 9:25, 10:25}
    check_controls(HERE / 'work/positive_highq/out_q{q}', range(7, 11), phq, prhq)
    print('POSITIVE CONTROLS OK (mode0=mode1=noblev per row; all genuine rows realized)')
    print('VERIFY_D8_ALL_PASSED')

if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('VERIFY_D8_FAILED:', e)
        sys.exit(1)

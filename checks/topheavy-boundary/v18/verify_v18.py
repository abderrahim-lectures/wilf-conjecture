#!/usr/bin/env python3
"""Exact saved-state checker for Paper 15 v18: direct Kunz cell (q,m)=(10,37).

All assertions use Python integers and SHA-256 only.  The 139,661,324-row
stream (8,623,036,506 bytes) is not stored.  Its public certificate is the
280-shard manifest, the meta file, the 280 canonical shard logs, the 190 new
run logs, the saved positive controls, and the single shard s_0205.txt for a
live rerun of the exact search engine.  The original Open Math OS verifiers
(verify_beyond10_d9.py, verify.py) are included under research/ and add a
SHA-256 pin on the compiled binaries; this checker instead pins the source
files and rebuilds the binaries from source for the live control.
"""
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
R10 = HERE / 'research/topheavy-beyond-10/D9'
R9 = HERE / 'research/topheavy-beyond-9/D9'
R8 = HERE / 'research/topheavy-beyond-8/D10_m37_q10'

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
Q = 10
ROWS = 139661324
BYTES = 8623036506
NSH = 280
CHUNK = 500000
LAST_ROWS = ROWS - (NSH - 1) * CHUNK
ROW_SHA = '670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20'
MAN_SHA = '40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac'
META_SHA = 'd362c2f9525f36cde0e57f7e1deea845bdc580c24fbda8d775f6bc3009f6f34b'
GEN_SHA = 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8'
FAST_SHA = '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb'
VR_SHA = 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc'
TOT_NODES = 22293588212
CANON_SHA = '962da85481a10e22dacf529434c53ce1dc69df01471783c3a63d037caf789bfe'
LOG_MAN_SHA = 'ad35ca7bd9b8ab41f13fd3e287f695f116e37954983a7ba476371ed73a14141c'
SUMMARY_SHA = 'a65240a3af1b465cd2f42804923c64cfcf05bfbf74b1343b70be1de17281f4bb'
CTRL_SHARD = 's_0205.txt'
CTRL_NODES = 11648662
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def die(msg):
    print('VERIFY_V18_FAILED:', msg)
    sys.exit(1)


def done_line(path):
    lines = path.read_bytes().decode().rstrip('\n').split('\n')
    if len(lines) != 1:
        die(f'{path}: expected one line, got {len(lines)}')
    m = DONE_RE.match(lines[0])
    if not m:
        die(f'{path}: malformed DONE line {lines[0]!r}')
    q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
    return dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found)


def parse_controls(path):
    rows, done = {}, None
    for ln in path.read_text().splitlines():
        if ln.startswith('ROW '):
            m = ROW_RE.match(ln)
            if not m:
                die(f'bad ROW line in {path}: {ln}')
            idx = int(m.group(1))
            rows[idx] = tuple(map(int, m.groups()[1:]))
        elif ln.startswith('DONE '):
            if done is not None:
                die(f'multiple DONE in {path}')
            m = DONE_RE.match(ln)
            if not m:
                die(f'bad DONE in {path}')
            q, r, n, l, v, f = map(int, m.groups()[:6])
            done = dict(q=q, rows=r, nodes=n, leaves=l, valid=v, found=f)
    if done is None:
        die(f'no DONE in {path}')
    return rows, done


def check_sources():
    for name, exp in SRC_HASHES.items():
        p = R9 / 'src' / name
        if not p.exists() or sha(p) != exp:
            die(f'source {name} missing or SHA-256 mismatch')
    print('SOURCE SHA OK (9 files, exact D9 toolchain)')


def check_manifest_meta():
    man10 = R10 / 'work/m37/shards_rows_q10_m37/SHA256SUMS'
    man9 = R9 / 'work/m37/shards_rows_q10_m37/SHA256SUMS'
    man8 = R8 / 'work/m37/shards_rows_q10_m37/SHA256SUMS'
    for p in (man10, man9, man8):
        if not p.exists() or sha(p) != MAN_SHA:
            die(f'manifest missing or SHA-256 mismatch: {p}')
    if not (man10.read_bytes() == man9.read_bytes() == man8.read_bytes()):
        die('shard manifests differ byte-wise')
    meta10 = R10 / 'work/m37/rows_q10_m37.regenerated.meta.txt'
    meta9 = R9 / 'work/m37/rows_q10_m37.meta.txt'
    meta8 = R8 / 'work/m37/rows_q10_m37.meta.txt'
    for p in (meta10, meta9, meta8):
        if not p.exists() or sha(p) != META_SHA:
            die(f'meta missing or SHA-256 mismatch: {p}')
    if not (meta10.read_bytes() == meta9.read_bytes() == meta8.read_bytes()):
        die('meta files differ byte-wise')
    man = {}
    for ln in man10.read_text().splitlines():
        h, n = ln.split()
        man[n] = h
    if set(man) != {f's_{i:04d}.txt' for i in range(NSH)}:
        die('manifest shard names mismatch')
    ml = meta10.read_text().splitlines()
    head = ['q=10 m=37 minL=30', f'rows={ROWS}', f'bytes={BYTES}', f'sha256={ROW_SHA}',
            f'shards={NSH}', f'chunk={CHUNK}', f'last_shard_rows={LAST_ROWS}']
    if ml[:7] != head or len(ml) != 7 + NSH:
        die('meta header or line count mismatch')
    for i in range(NSH):
        name = f's_{i:04d}.txt'
        parts = ml[7 + i].split()
        if len(parts) != 4:
            die(f'bad meta line {ml[7 + i]!r}')
        n, sz, nr, h = parts[0], int(parts[1]), int(parts[2]), parts[3]
        exp_rows = CHUNK if i < NSH - 1 else LAST_ROWS
        if n != name or nr != exp_rows or h != man[name]:
            die(f'meta entry mismatch for {name}')
    gen = (R10 / 'work/m37/gen_rows_q10_m37.out').read_text().strip()
    if gen != f'q=10 m=37 minL=30 rows={ROWS}':
        die('gen_rows_stream summary mismatch')
    exp_summary = (f'REGENERATED rows={ROWS} bytes={BYTES} shards={NSH} sha256={ROW_SHA} bad=0\n'
                   'PER_SHARD_SHA_MATCH_PRIOR_MANIFEST=1\n'
                   'PER_SHARD_META_ROW_SIZE_MATCH=1\n'
                   f'PRIOR_MANIFEST_SHA256={MAN_SHA}\n')
    if (R10 / 'work/m37/rows_q10_m37.regenerated_summary.txt').read_text() != exp_summary:
        die('regenerated summary mismatch')
    print(f'SHARD MANIFEST/META OK ({NSH} shards, {ROWS} rows, SHA {ROW_SHA[:12]})')


def check_logs():
    logdir = R9 / 'work/m37/logs_rows_q10_m37'
    logs = sorted(logdir.glob('s_*.out'))
    if len(logs) != NSH:
        die(f'expected {NSH} canonical logs, got {len(logs)}')
    tot = 0
    canon = hashlib.sha256()
    for i, p in enumerate(logs):
        if p.name != f's_{i:04d}.out':
            die(f'noncontiguous log {p.name}')
        raw = p.read_bytes()
        canon.update(raw)
        d = done_line(p)
        exp_rows = CHUNK if i < NSH - 1 else LAST_ROWS
        if (d['q'], d['rows']) != (Q, exp_rows):
            die(f'log q/rows mismatch {p.name}: {d}')
        if d['leaves'] or d['valid'] or d['found']:
            die(f'nonzero leaves/valid/found in {p.name}')
        tot += d['nodes']
    if tot != TOT_NODES:
        die(f'total nodes {tot} != {TOT_NODES}')
    csha = canon.hexdigest()
    if csha != CANON_SHA:
        die(f'canonical log SHA {csha} != {CANON_SHA}')
    lm = logdir / 'SHA256SUMS_logs'
    if not lm.exists() or sha(lm) != LOG_MAN_SHA:
        die('log manifest missing or SHA-256 mismatch')
    entries = lm.read_text().splitlines()
    if len(entries) != NSH:
        die('log manifest entry count mismatch')
    for i, ln in enumerate(entries):
        h, n = ln.split()
        if n != f's_{i:04d}.out' or sha(logdir / n) != h:
            die(f'log manifest mismatch {n}')
    summ = R9 / 'work/m37/search_q10_m37.out'
    want = f'DONE q={Q} rows={ROWS} nodes={TOT_NODES} leaves=0 valid=0 found=0 time=sharded\n'
    if not summ.exists() or summ.read_text() != want or sha(summ) != SUMMARY_SHA:
        die('final summary mismatch')
    print(f'CANONICAL LOGS OK ({NSH}/{NSH} shards, {TOT_NODES} nodes, log SHA {csha[:12]})')

    # new invocation logs cover s_0090..s_0279 exactly once
    done_names = []
    for p in sorted((R10 / 'logs').glob('search_run_*.log')):
        for ln in p.read_text().splitlines():
            m = re.match(r'^shard (s_\d{4}) done wall=\d+s DONE ', ln)
            if m:
                done_names.append(m.group(1))
    want_new = [f's_{i:04d}' for i in range(90, 280)]
    if sorted(done_names) != want_new:
        die(f'new run log coverage mismatch: {len(done_names)} shards')
    print('NEW RUN LOGS OK (s_0090..s_0279 exactly once)')

    # regeneration and row-verify logs
    rt = (R10 / 'logs/regenerate_stream_shards.log').read_text()
    for needle in (f'REGENERATED rows={ROWS} bytes={BYTES} shards={NSH} sha256={ROW_SHA} bad=0',
                   'PER_SHARD_SHA_MATCH_PRIOR_MANIFEST=1', 'PER_SHARD_META_ROW_SIZE_MATCH=1',
                   f'PRIOR_MANIFEST_SHA256={MAN_SHA}', f'gen_out=q=10 m=37 minL=30 rows={ROWS}',
                   'shards_symlinked=280', 'REGEN_STREAM_SHARDS_DONE'):
        if needle not in rt:
            die(f'regeneration log missing {needle!r}')
    vl = (R10 / 'logs/verify_rows_all_shards.log').read_text().splitlines()
    if len(vl) != NSH + 2:
        die(f'verify_rows_all log line count {len(vl)} != {NSH + 2}')
    if vl[0] != f'VERIFY_ROWS_ALL_BEGIN q=10 shards=280 bin_sha={VR_SHA}':
        die('verify_rows_all begin line mismatch')
    if vl[-1] != f'VERIFY_ROWS_ALL_PASS q=10 rows={ROWS} shards=280':
        die('verify_rows_all final line mismatch')
    for i in range(NSH):
        exp = CHUNK if i < NSH - 1 else LAST_ROWS
        if vl[1 + i] != f's_{i:04d}.txt VERIFY_ROWS PASS q=10 rows={exp}':
            die(f'verify_rows_all line {i} mismatch')
    vr = R9 / 'work/m37/verify_rows_q10_m37.out'
    if vr.read_text().strip() != f'VERIFY_ROWS PASS q={Q} rows={ROWS}':
        die('verify_rows full log mismatch')
    print('REGENERATION AND ROW-VERIFY LOGS OK')


def check_controls():
    pv = {2: (89, 57), 3: (410, 202), 4: (1502, 488), 5: (3715, 977), 6: (8534, 1766)}
    ph = {7: (58, 25), 8: (83, 25), 9: (82, 25), 10: (61, 25)}
    for label, base, recheck, exps in (
            ('positive2', R9 / 'work/positive2', R9 / 'work/positive2_recheck', pv),
            ('positive_highq', R9 / 'work/positive_highq', R9 / 'work/positive_highq_recheck', ph)):
        for q, (ev, er) in exps.items():
            modes = {}
            for mode in ('mode0', 'mode1', 'noblev'):
                pa = base / f'out_q{q}_{mode}.txt'
                pb = recheck / f'out_q{q}_{mode}.txt'
                ra, da = parse_controls(pa)
                rb, db = parse_controls(pb)
                if (da['q'], da['rows'], da['valid'], da['found']) != (q, er, ev, 0):
                    die(f'{label} q={q} {mode} aggregate mismatch: {da}')
                if len(ra) != er:
                    die(f'{label} q={q} {mode} row count mismatch')
                for idx, v in ra.items():
                    if v[4] <= 0:
                        die(f'{label} q={q} row {idx} not realized')
                if set(ra) != set(rb) or (db['valid'], db['found']) != (da['valid'], da['found']):
                    die(f'{label} q={q} {mode} recheck mismatch')
                for idx in ra:
                    if ra[idx][4:6] != rb[idx][4:6]:
                        die(f'{label} q={q} recheck row mismatch {idx}')
                modes[mode] = ra
            for mode in ('mode0', 'noblev'):
                if set(modes[mode]) != set(modes['mode1']):
                    die(f'{label} q={q} {mode} row set mismatch')
                for idx in modes['mode1']:
                    if modes[mode][idx][4:6] != modes['mode1'][idx][4:6]:
                        die(f'{label} q={q} {mode} per-row mismatch {idx}')
    print('POSITIVE CONTROLS OK (q=2..6 and q=7..10, mode0=mode1=noblev, rechecked)')


def check_live_control():
    shard = R10 / 'work/m37/shards_rows_q10_m37' / CTRL_SHARD
    if not shard.exists():
        die(f'missing control shard {shard}')
    man = {}
    for ln in (R10 / 'work/m37/shards_rows_q10_m37/SHA256SUMS').read_text().splitlines():
        h, n = ln.split()
        man[n] = h
    if sha(shard) != man[CTRL_SHARD]:
        die('control shard SHA-256 mismatch')
    if shard.stat().st_size != 30950840:
        die('control shard size mismatch')
    saved = done_line(R9 / 'work/m37/logs_rows_q10_m37/s_0205.out')
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        bs = td / 'fast_search'
        vr = td / 'verify_rows'
        r = subprocess.run(['g++', '-O2', '-std=c++17', '-fopenmp', '-o', str(bs),
                            str(R9 / 'src/fast_search.cpp')], capture_output=True, text=True)
        if r.returncode != 0:
            die(f'compile fast_search failed: {r.stderr[:200]}')
        r = subprocess.run(['g++', '-O2', '-std=c++17', '-o', str(vr),
                            str(R9 / 'src/verify_rows.cpp')], capture_output=True, text=True)
        if r.returncode != 0:
            die(f'compile verify_rows failed: {r.stderr[:200]}')
        env = dict(os.environ)
        env['OMP_NUM_THREADS'] = '1'
        r = subprocess.run([str(bs), str(Q), str(shard), '1'], capture_output=True,
                           text=True, env=env)
        if r.returncode != 0:
            die(f'fast_search failed: {r.stderr[:200]}')
        out = r.stdout.strip()
        m = DONE_RE.match(out)
        if not m:
            die(f'fast_search output malformed: {out!r}')
        got = tuple(map(int, m.groups()[:6]))
        if got != (Q, CHUNK, CTRL_NODES, 0, 0, 0):
            die(f'fast_search result {got} != (10, 500000, {CTRL_NODES}, 0, 0, 0)')
        if (saved['q'], saved['rows'], saved['nodes'], saved['leaves'], saved['valid'],
                saved['found']) != got:
            die(f'live control differs from saved s_0205 log: {got} vs {saved}')
        r = subprocess.run([str(vr), str(Q), str(shard)], capture_output=True, text=True)
        if r.returncode != 0 or r.stdout.strip() != f'VERIFY_ROWS PASS q={Q} rows={CHUNK}':
            die(f'verify_rows control failed: rc={r.returncode} out={r.stdout!r}')
    print(f'LIVE CONTROL OK: fast_search s_0205 -> 500000 rows, {CTRL_NODES} nodes, '
          'leaves=valid=found=0, matches saved log; verify_rows PASS')


def main():
    check_sources()
    check_manifest_meta()
    check_logs()
    check_controls()
    check_live_control()
    print('D9_V18_VERIFY_PASSED')


if __name__ == '__main__':
    main()

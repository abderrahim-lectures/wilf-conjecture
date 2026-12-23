#!/usr/bin/env python3
"""Independent exact wall/aggregation verifier for D9: direct Kunz (q,m)=(10,37).

Reads saved artifacts of research/topheavy-beyond-9/D9 (and, when present,
the regenerated row shards placed for it) and independently recomputes the
search wall / aggregate.  All comparisons use Python integers and SHA-256;
time fields are matched syntactically only (never parsed as floats).

What is checked (exact):
  * source/binary SHA-256 of the D9 toolchain (accepted D6 hashes) and every
    immutable file listed in the D9 SHA256SUMS manifest (logs/status excluded);
  * row-shard meta + SHA256SUMS manifests (hashes, 280 entries, 500,000-row
    shards with last 161,324 rows, sizes); if regenerated shards are present
    in a candidate directory their sizes are checked, and with --deep all
    280 shards are re-hashed (per-shard + concatenated stream SHA-256,
    139,661,324 rows / 8,623,036,506 bytes / 670ebbe5...) and verify_rows is
    rerun on s_0000; if absent, the saved pre-deletion deep-audit log SHA is
    checked as the recorded evidence of the earlier live audit;
  * every existing shard search log s_XXXX.out: exactly one DONE line with
    q=10, exact expected row count (500,000; last 161,324), leaves=valid=
    found=0; independent totals over all present logs, contiguous-prefix
    length, gaps, canonical concatenated-log SHA-256 and log-manifest SHA;
  * cross-check of aggregate_m37.py outputs: status.txt when partial,
    search_q10_m37.out when complete (reported CONSISTENT/STALE/ABSENT);
  * positive controls: all saved genuine-semigroup control suites (mode0 /
    mode1 / noblev per-row agreement, every row realized, found=0, fresh
    recheck equality) plus a live fast_search / fast_search_noblev run on the
    q=10 control rows compared with the saved output;
  * optional --with-rerun: live rerun of the completed shard with the fewest
    nodes, compared field-by-field with its saved DONE line.

Exit status 0 iff every integrity check passed; prints D9_WALL_STATUS=PARTIAL
or D9_WALL_STATUS=COMPLETE.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
D9 = REPO / 'research/topheavy-beyond-9/D9'
MDIR = D9 / 'work' / 'm37'
LOGDIR9 = MDIR / 'logs_rows_q10_m37'
PREV8 = REPO / 'research/topheavy-beyond-8/D10_m37_q10'
SH_PRIOR = PREV8 / 'work' / 'm37' / 'shards_rows_q10_m37'
SH_LOCAL = MDIR / 'shards_rows_q10_m37'
LOGDIR = HERE / 'logs'
SCRATCH = HERE / '.scratch'
LOGDIR.mkdir(exist_ok=True)
SCRATCH.mkdir(exist_ok=True)

Q = 10
M = 37
ROWS = 139661324
NSH = 280
CHUNK = 500000
LAST_ROWS = ROWS - (NSH - 1) * CHUNK
ROW_BYTES = 8623036506
ROW_SHA = '670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20'
SHARD_MANIFEST_SHA = '40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac'
META_SHA = 'd362c2f9525f36cde0e57f7e1deea845bdc580c24fbda8d775f6bc3009f6f34b'
DEEP_AUDIT_LOG_SHA = 'fd739e55d8d408e79b8b77a4e9367c5691647f4ee4420cee2e39ffaa09ea4ca2'

SRC_HASHES = {
    'gen_rows.cpp': '8fda92d61cf9738e4650836f102f69d32a41e051df7760202fa465b33d1d8378',
    'gen_rows_stream.cpp': 'bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a',
    'fast_search.cpp': '3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a',
    'fast_search_noblev.cpp': '773a0506c02f6633e5a10d29e2faff2aa6ba6b8796d6e0044570f49976129143',
    'verify_rows.cpp': '28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b',
    'compare_multiset.cpp': '1356e5f8af4904431c1718ef4dfaba151d5bb2c2f7e2abed6c09b57ea38dacb4',
}
BIN_HASHES = {
    'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'gen_rows': '64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba',
    'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
    'fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
    'verify_rows': 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc',
    'compare_multiset': '97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc',
}

DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9]+(?:\.[0-9]+)?)s$')
ROW_CTL_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

CTL_SMALL = {2: (57, 89), 3: (202, 410), 4: (488, 1502), 5: (977, 3715), 6: (1766, 8534)}
CTL_HIGH = {7: (25, 58), 8: (25, 83), 9: (25, 82), 10: (25, 61)}


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def die(msg):
    print(f'D9_VERIFY_FAILED: {msg}')
    sys.exit(1)


def check_sources_and_immutable():
    for name, h in SRC_HASHES.items():
        p = D9 / 'src' / name
        if not p.exists() or sha_file(p) != h:
            die(f'source {name} sha mismatch')
    for name, h in BIN_HASHES.items():
        p = D9 / 'bin' / name
        if not p.exists() or sha_file(p) != h:
            die(f'binary {name} sha mismatch')
    man = D9 / 'SHA256SUMS'
    nchk = 0
    for ln in man.read_text().splitlines():
        if not ln.strip():
            continue
        h, name = ln.split()
        if name.startswith('work/m37/logs_rows_q10_m37/') or name == 'work/m37/status.txt':
            continue
        p = D9 / name
        if not p.exists():
            die(f'D9 manifest file absent: {name}')
        if sha_file(p) != h:
            die(f'D9 immutable file hash mismatch: {name}')
        nchk += 1
    print(f'SOURCES_BINARIES_OK src=6 bin=6 immutable_manifest_entries={nchk}')


def load_meta_and_manifests():
    meta = MDIR / 'rows_q10_m37.meta.txt'
    if not meta.exists() or sha_file(meta) != META_SHA:
        die('rows_q10_m37.meta.txt sha mismatch')
    ml = meta.read_text().splitlines()
    exp_meta = ['q=10 m=37 minL=30', f'rows={ROWS}', f'bytes={ROW_BYTES}',
                f'sha256={ROW_SHA}', f'shards={NSH}', f'chunk={CHUNK}',
                f'last_shard_rows={LAST_ROWS}']
    if ml[:7] != exp_meta or len(ml) != 7 + NSH:
        die('meta header/length mismatch')
    meta_sh = {}
    for ln in ml[7:]:
        parts = ln.split()
        if len(parts) != 4:
            die(f'bad meta shard line {ln!r}')
        name, sz, nrows, h = parts[0], int(parts[1]), int(parts[2]), parts[3]
        if name in meta_sh:
            die(f'duplicate meta shard {name}')
        meta_sh[name] = (sz, nrows, h)
    for i in range(NSH):
        name = f's_{i:04d}.txt'
        if name not in meta_sh:
            die(f'meta missing {name}')
        sz, nrows, h = meta_sh[name]
        if nrows != (CHUNK if i < NSH - 1 else LAST_ROWS):
            die(f'meta rows mismatch {name}')
    for d in (SH_PRIOR, SH_LOCAL):
        p = d / 'SHA256SUMS'
        if not p.exists():
            if d == SH_LOCAL:
                die('local D9 shard manifest absent')
            continue
        if sha_file(p) != SHARD_MANIFEST_SHA:
            die(f'shard manifest sha mismatch in {d}')
        sman = {}
        for ln in p.read_text().splitlines():
            h, name = ln.split()
            sman[name] = h
        if len(sman) != NSH:
            die(f'manifest entries {len(sman)} != {NSH} in {d}')
        for name, h in sman.items():
            if meta_sh[name][2] != h:
                die(f'manifest/meta hash mismatch {name} in {d}')
    return meta_sh


def shard_candidates():
    cands = [SH_PRIOR, SH_LOCAL]
    extra_base = REPO / 'research/topheavy-beyond-10' / 'D9'
    if extra_base.exists():
        for dp, dns, fns in os.walk(extra_base):
            if 's_0000.txt' in fns:
                cands.append(Path(dp))
    out = []
    seen = set()
    for d in cands:
        key = str(d.resolve()) if d.exists() else str(d)
        if key in seen:
            continue
        seen.add(key)
        out.append(d)
    return out


def audit_row_shards(meta_sh, deep):
    best_dir = None
    best_present = []
    dir_info = []
    for d in shard_candidates():
        if not d.exists():
            continue
        raw_present = [i for i in range(NSH) if (d / f's_{i:04d}.txt').exists()]
        ok = []
        inprog = []
        broken = 0
        for i in raw_present:
            p = d / f's_{i:04d}.txt'
            if not os.access(p, os.R_OK):
                broken += 1
                continue
            if p.stat().st_size == meta_sh[f's_{i:04d}.txt'][0]:
                ok.append(i)
            else:
                inprog.append(i)
        dir_info.append((d, len(ok), len(inprog), broken))
        if broken:
            print(f'ROW_SHARD_BROKEN_LINKS dir={d} n={broken}')
        if len(ok) > len(best_present):
            best_dir = d
            best_present = ok
    prior_ok = 0
    if SH_PRIOR.exists():
        prior_ok = sum(1 for i in range(NSH)
                       if (SH_PRIOR / f's_{i:04d}.txt').exists()
                       and os.access(SH_PRIOR / f's_{i:04d}.txt', os.R_OK)
                       and (SH_PRIOR / f's_{i:04d}.txt').stat().st_size == meta_sh[f's_{i:04d}.txt'][0])
    print(f'D9_PRIOR_SHARD_DIR_READY {prior_ok}/{NSH} (D9 verify.py reads the prior dir)')
    if best_dir is None or not best_present:
        saved = D9 / 'logs' / 'deep_shard_audit.out'
        if not saved.exists() or sha_file(saved) != DEEP_AUDIT_LOG_SHA:
            die('row shards absent and saved deep audit log invalid')
        txt = saved.read_text()
        if not ('bad 0 bytes 8623036506 lines 139661324 concat_sha ' + ROW_SHA in txt
                and 'DEEP_AUDIT_PASS' in txt):
            die('saved deep audit log content mismatch')
        print(f'ROW_SHARDS_ABSENT_LIVE=280/280 saved_deep_audit_sha={DEEP_AUDIT_LOG_SHA} '
              f'(pre-deletion evidence; live regeneration not yet present)')
        return None, []
    present = best_present
    inprog_best = [i for i in range(NSH)
                   if (best_dir / f's_{i:04d}.txt').exists()
                   and not (os.access(best_dir / f's_{i:04d}.txt', os.R_OK)
                            and (best_dir / f's_{i:04d}.txt').stat().st_size == meta_sh[f's_{i:04d}.txt'][0])]
    if inprog_best:
        print(f'ROW_SHARDS_IN_PROGRESS dir={best_dir} n={len(inprog_best)} '
              f'first={inprog_best[0]} last={inprog_best[-1]} (size != expected; generation in progress)')
    print(f'ROW_SHARDS_PRESENT dir={best_dir} shards={len(present)}/{NSH} sizes_ok=True')
    if len(present) < NSH:
        print(f'ROW_SHARDS_PARTIAL live_shards={len(present)}/{NSH} (regeneration in progress)')
        if deep:
            die(f'--deep requested but only {len(present)}/{NSH} complete row shards present')
        return best_dir, present
    if not deep:
        saved_live = LOGDIR / 'd9_live_deep_audit.out'
        if saved_live.exists():
            txt = saved_live.read_text()
            if ('bad 0 bytes 8623036506 lines 139661324 concat_sha ' + ROW_SHA in txt
                    and 'DEEP_AUDIT_PASS' in txt):
                print(f'ROW_SHARDS_ALL_PRESENT_saved_live_deep_audit_sha={sha_file(saved_live)} '
                      f'(use --deep to rehash now)')
            else:
                print('ROW_SHARDS_ALL_PRESENT_deep_not_rerun (pass --deep to rehash)')
        else:
            print('ROW_SHARDS_ALL_PRESENT_deep_not_rerun (pass --deep to rehash)')
        return best_dir, present
    # Full live deep audit of all 280 shards.
    ch = hashlib.sha256()
    total_lines = 0
    total_bytes = 0
    bad = 0
    for i in range(NSH):
        name = f's_{i:04d}.txt'
        p = best_dir / name
        h = hashlib.sha256()
        sh_lines = 0
        with open(p, 'rb') as f:
            while True:
                b = f.read(1 << 20)
                if not b:
                    break
                h.update(b)
                ch.update(b)
                total_bytes += len(b)
                sh_lines += b.count(b'\n')
        total_lines += sh_lines
        if sh_lines != meta_sh[name][1]:
            bad += 1
            print(f'ROW_SHARD_BAD_LINES {name} {sh_lines} != {meta_sh[name][1]}')
        if h.hexdigest() != meta_sh[name][2]:
            bad += 1
            print(f'ROW_SHARD_BAD_SHA {name}')
    if bad != 0 or total_lines != ROWS or total_bytes != ROW_BYTES or ch.hexdigest() != ROW_SHA:
        die(f'live deep row audit failed: bad={bad} bytes={total_bytes} '
            f'lines={total_lines} sha={ch.hexdigest()}')
    txt = (f'bad 0 bytes {total_bytes} lines {total_lines} '
           f'concat_sha {ch.hexdigest()}\nDEEP_AUDIT_PASS\n')
    saved_live = LOGDIR / 'd9_live_deep_audit.out'
    saved_live.write_text(txt)
    print(f'ROW_SHARDS_DEEP_OK rows={ROWS} bytes={ROW_BYTES} shards={NSH} '
          f'concat_sha={ROW_SHA} log_sha={sha_file(saved_live)}')
    # Live verify_rows on s_0000.
    env = os.environ.copy()
    env.update({'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
                'MKL_NUM_THREADS': '1', 'NUMEXPR_NUM_THREADS': '1'})
    s0 = best_dir / 's_0000.txt'
    p = subprocess.run([str(D9 / 'bin' / 'verify_rows'), '10', str(s0)],
                       cwd=str(D9), env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    (LOGDIR / 'd9_live_verify_rows_s0000.out').write_text(p.stdout)
    if p.returncode != 0 or p.stdout.strip() != f'VERIFY_ROWS PASS q=10 rows={CHUNK}':
        die(f'live verify_rows s_0000 failed: {p.stdout[-300:]}')
    print(f'ROW_SHARDS_LIVE_VERIFY_ROWS_OK s_0000 rows={CHUNK}')
    return best_dir, present


def parse_done_log(p, idx):
    raw = p.read_bytes()
    txt = raw.decode('ascii')
    if raw and not raw.endswith(b'\n'):
        die(f'{p.name}: missing trailing newline')
    lines = txt.splitlines()
    if len(lines) != 1:
        die(f'{p.name}: expected 1 line, got {len(lines)}')
    m = DONE_RE.match(lines[0])
    if not m:
        die(f'{p.name}: malformed DONE {lines[0]!r}')
    q, rows, nodes, leaves, valid, found = (int(m.group(j)) for j in range(1, 7))
    exp_rows = CHUNK if idx < NSH - 1 else LAST_ROWS
    if q != Q:
        die(f'{p.name}: q={q} != {Q}')
    if rows != exp_rows:
        die(f'{p.name}: rows={rows} != {exp_rows}')
    if leaves != 0 or valid != 0 or found != 0:
        die(f'{p.name}: nonzero leaves/valid/found {(leaves, valid, found)}')
    if nodes < 0:
        die(f'{p.name}: negative nodes')
    return {'rows': rows, 'nodes': nodes, 'leaves': leaves, 'valid': valid,
            'found': found}, raw


def audit_logs():
    present = {}
    raw_by_idx = {}
    for i in range(NSH):
        p = LOGDIR9 / f's_{i:04d}.out'
        if p.exists():
            d, raw = parse_done_log(p, i)
            present[i] = d
            raw_by_idx[i] = raw
    foreign = []
    for p in LOGDIR9.glob('s_*.out'):
        mm = re.match(r'^s_(\d{4})\.out$', p.name)
        if not mm:
            foreign.append(p.name)
        else:
            idx = int(mm.group(1))
            if idx < 0 or idx >= NSH:
                foreign.append(p.name)
    if foreign:
        die(f'foreign log files: {foreign}')
    tmp = sorted(x.name for x in LOGDIR9.glob('.*.tmp'))
    if tmp:
        print(f'IN_PROGRESS_TMP_LOGS n={len(tmp)} first={tmp[0]} last={tmp[-1]}')
    idxs = sorted(present)
    tot = {k: sum(present[i][k] for i in idxs) for k in
           ('rows', 'nodes', 'leaves', 'valid', 'found')}
    pref = 0
    while pref in present:
        pref += 1
    ranges = []
    for c in idxs:
        if ranges and c == ranges[-1][1] + 1:
            ranges[-1][1] = c
        else:
            ranges.append([c, c])
    rtxt = ','.join(f'{a}-{b}' if a != b else str(a) for a, b in ranges) if ranges else '-'
    canon = hashlib.sha256()
    manifests = []
    for i in idxs:
        canon.update(raw_by_idx[i])
        manifests.append(f'{sha_file(LOGDIR9 / f"s_{i:04d}.out")}  s_{i:04d}.out\n')
    canon_sha = canon.hexdigest()
    man_text = ''.join(manifests)
    man_sha = sha_bytes(man_text.encode())
    print(f'SEARCH_LOGS present={len(idxs)}/{NSH} contiguous_prefix={pref} rows={tot["rows"]} '
          f'nodes={tot["nodes"]} leaves={tot["leaves"]} valid={tot["valid"]} found={tot["found"]}')
    print(f'PRESENT_RANGES {rtxt}')
    print(f'CANONICAL_LOG_SHA256={canon_sha} (present logs sorted)')
    print(f'LOG_MANIFEST_SHA256={man_sha} entries={len(idxs)}')
    if pref != len(idxs):
        print('LOG_GAP_WARNING present logs are not a contiguous prefix; '
              'D9 verify.py / aggregate_m37.py require contiguity')
    # Cross-check aggregate outputs.
    status = MDIR / 'status.txt'
    complete = (len(idxs) == NSH)
    if complete:
        if tot['rows'] != ROWS:
            die(f'total rows {tot["rows"]} != {ROWS}')
        summary = MDIR / 'search_q10_m37.out'
        expect = (f'DONE q={Q} rows={ROWS} nodes={tot["nodes"]} leaves=0 '
                  f'valid=0 found=0 time=sharded\n')
        if summary.exists():
            got = summary.read_text()
            if got != expect:
                die(f'search_q10_m37.out mismatch: {got!r} != {expect!r}')
            print(f'AGGREGATE_SUMMARY=CONSISTENT summary_sha={sha_file(summary)} '
                  f'expected_nodes={tot["nodes"]}')
        else:
            print('AGGREGATE_SUMMARY=ABSENT (run aggregate_m37.py to finalize)')
        print(f'D9_WALL_STATUS=COMPLETE shards={NSH}/{NSH} rows={ROWS} '
              f'nodes={tot["nodes"]} leaves=0 valid=0 found=0 '
              f'canonical_log_sha={canon_sha} log_manifest_sha={man_sha}')
    else:
        if status.exists():
            st = {}
            for ln in status.read_text().splitlines():
                if '=' in ln:
                    k, v = ln.split('=', 1)
                    st[k] = v
            ok = (st.get('shards_done') == str(len(idxs)) and
                  st.get('rows') == str(tot['rows']) and
                  st.get('nodes') == str(tot['nodes']) and
                  st.get('leaves') == str(tot['leaves']) and
                  st.get('valid') == str(tot['valid']) and
                  st.get('found') == str(tot['found']) and
                  st.get('canonical_log_sha') == canon_sha and
                  (not (LOGDIR9 / 'SHA256SUMS_logs').exists() or
                   st.get('log_manifest_sha') == sha_file(LOGDIR9 / 'SHA256SUMS_logs')))
            if ok:
                print('AGGREGATE_STATUS=CONSISTENT')
            else:
                print('AGGREGATE_STATUS=STALE (aggregate_m37.py must be rerun; '
                      'not used as evidence)')
        else:
            print('AGGREGATE_STATUS=ABSENT')
        resid_n = NSH - len(idxs)
        resid_rows = ROWS - tot['rows']
        print(f'D9_WALL_STATUS=PARTIAL shards={len(idxs)}/{NSH} rows={tot["rows"]} '
              f'nodes={tot["nodes"]} leaves=0 valid=0 found=0 '
              f'residual_shards={resid_n} residual_rows={resid_rows} '
              f'canonical_log_sha={canon_sha} log_manifest_sha={man_sha}')
    # Cross-check log manifest file if it exists.
    lm = LOGDIR9 / 'SHA256SUMS_logs'
    if lm.exists():
        lt = lm.read_text()
        if lt == man_text:
            print(f'SHA256SUMS_LOGS_FILE=CONSISTENT sha={man_sha}')
        else:
            print('SHA256SUMS_LOGS_FILE=STALE (aggregate_m37.py must be rerun)')
    return present, pref, tot, canon_sha


def parse_ctl(path):
    rows = {}
    done = None
    for ln in path.read_text().splitlines():
        m = ROW_CTL_RE.match(ln)
        if m:
            i = int(m.group(1))
            if i in rows:
                die(f'{path}: duplicate ROW {i}')
            rows[i] = tuple(int(m.group(j)) for j in range(2, 8))  # m,rho,nodes,leaves,valid,found
            continue
        md = DONE_RE.match(ln)
        if md:
            if done is not None:
                die(f'{path}: multiple DONE')
            done = (int(md.group(1)),) + tuple(int(md.group(j)) for j in range(2, 7))
            continue
        die(f'{path}: foreign line {ln!r}')
    if done is None:
        die(f'{path}: missing DONE')
    return rows, done


def audit_controls_live():
    env = os.environ.copy()
    env.update({'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
                'MKL_NUM_THREADS': '1', 'NUMEXPR_NUM_THREADS': '1'})
    suites = [('positive2', CTL_SMALL), ('positive2_recheck', CTL_SMALL),
              ('positive_highq', CTL_HIGH), ('positive_highq_recheck', CTL_HIGH)]
    nctl = 0
    for sname, table in suites:
        base = D9 / 'work' / sname
        for q, (exp_rows, exp_valid) in table.items():
            modes = {}
            for mode in ('mode0', 'mode1', 'noblev'):
                p = base / f'out_q{q}_{mode}.txt'
                if not p.exists():
                    die(f'missing control output {p}')
                rows, done = parse_ctl(p)
                dq, drows, dnodes, dleaves, dvalid, dfound = done
                if dq != q or drows != exp_rows or dvalid != exp_valid or dfound != 0:
                    die(f'{p}: DONE mismatch {done} expected q={q} rows={exp_rows} valid={exp_valid} found=0')
                if set(rows) != set(range(exp_rows)):
                    die(f'{p}: row index set mismatch')
                for i, v in rows.items():
                    if v[4] <= 0 or v[5] != 0:
                        die(f'{p}: row {i} not realized or found nonzero: {v}')
                modes[mode] = (rows, done)
                nctl += 1
            r1, d1 = modes['mode1']
            for mode in ('mode0', 'noblev'):
                rx, dx = modes[mode]
                if (dx[4], dx[5]) != (d1[4], d1[5]):
                    die(f'{sname} q={q} {mode} aggregate valid/found mismatch')
                if set(rx) != set(r1):
                    die(f'{sname} q={q} {mode} row set mismatch')
                for i in r1:
                    if rx[i][4:6] != r1[i][4:6]:
                        die(f'{sname} q={q} {mode} row {i} valid/found mismatch')
    # Recheck vs original per-row.
    for sname_a, sname_b, table in (('positive2', 'positive2_recheck', CTL_SMALL),
                                    ('positive_highq', 'positive_highq_recheck', CTL_HIGH)):
        for q in table:
            for mode in ('mode0', 'mode1', 'noblev'):
                ra, da = parse_ctl(D9 / 'work' / sname_a / f'out_q{q}_{mode}.txt')
                rb, db = parse_ctl(D9 / 'work' / sname_b / f'out_q{q}_{mode}.txt')
                if (da[4], da[5]) != (db[4], db[5]) or set(ra) != set(rb):
                    die(f'recheck mismatch {sname_a} q={q} {mode}')
                for i in ra:
                    if ra[i][4:6] != rb[i][4:6]:
                        die(f'recheck per-row mismatch {sname_a} q={q} {mode} row {i}')
    print(f'POSITIVE_CONTROLS_SAVED_OK files={nctl} suites=4 q=2..10 mode0=mode1=noblev all_realized')

    # Live control: fast_search and fast_search_noblev on q=10 rows.
    rows_file = D9 / 'work' / 'positive_highq' / 'rows_q10.txt'
    saved_rows, saved_done = parse_ctl(D9 / 'work' / 'positive_highq' / 'out_q10_mode1.txt')
    for binname, tag in (('fast_search', 'mode1'), ('fast_search_noblev', 'noblev')):
        p = subprocess.run([str(D9 / 'bin' / binname), '10', str(rows_file), '1'],
                           cwd=str(D9), env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        (LOGDIR / f'd9_live_positive_q10_{tag}.out').write_text(p.stdout)
        if p.returncode != 0:
            die(f'live control {binname} failed: {p.stdout[-300:]}')
        tmp = SCRATCH / f'ctl_{tag}.txt'
        tmp.write_text(p.stdout)
        rows_live, done_live = parse_ctl(tmp)
        if done_live != saved_done:
            die(f'live control {binname} DONE {done_live} != saved {saved_done}')
        if set(rows_live) != set(saved_rows):
            die(f'live control {binname} row set mismatch')
        for i in saved_rows:
            if rows_live[i][4:6] != saved_rows[i][4:6]:
                die(f'live control {binname} row {i} valid/found mismatch')
    print(f'POSITIVE_CONTROLS_LIVE_OK q=10 rows=25 mode1=noblev match saved '
          f'(valid={saved_done[4]} found={saved_done[5]} nodes={saved_done[2]})')


def rerun_lightest_shard(shard_dir, present, logs):
    env = os.environ.copy()
    env.update({'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
                'MKL_NUM_THREADS': '1', 'NUMEXPR_NUM_THREADS': '1'})
    if shard_dir is None:
        print('RERUN_SKIPPED row shards not present')
        return
    cand = [i for i in sorted(logs) if (shard_dir / f's_{i:04d}.txt').exists()]
    if not cand:
        print('RERUN_SKIPPED no completed shard with live row file')
        return
    i = min(cand, key=lambda j: (logs[j]['nodes'], j))
    p_in = shard_dir / f's_{i:04d}.txt'
    p = subprocess.run([str(D9 / 'bin' / 'fast_search'), '10', str(p_in), '1'],
                       cwd=str(D9), env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    outlog = LOGDIR / f'd9_live_rerun_s_{i:04d}.out'
    outlog.write_text(p.stdout)
    if p.returncode != 0:
        die(f'live rerun s_{i:04d} failed: {p.stdout[-300:]}')
    tmp = SCRATCH / f'rerun_s_{i:04d}.out'
    tmp.write_text(p.stdout)
    d, _ = parse_done_log(tmp, i)
    saved = logs[i]
    for k in ('rows', 'nodes', 'leaves', 'valid', 'found'):
        if d[k] != saved[k]:
            die(f'live rerun s_{i:04d} mismatch on {k}: {d[k]} vs {saved[k]}')
    print(f'LIVE_SHARD_RERUN_OK s_{i:04d} rows={d["rows"]} nodes={d["nodes"]} '
          f'leaves=0 valid=0 found=0 exact_match=True')


def main():
    deep = '--deep' in sys.argv
    with_rerun = '--with-rerun' in sys.argv
    no_controls = '--no-controls' in sys.argv
    check_sources_and_immutable()
    meta_sh = load_meta_and_manifests()
    shard_dir, present_shards = audit_row_shards(meta_sh, deep)
    logs, pref, tot, canon_sha = audit_logs()
    if not no_controls:
        audit_controls_live()
    else:
        print('CONTROLS_SKIPPED --no-controls')
    if with_rerun:
        rerun_lightest_shard(shard_dir, present_shards, logs)
    shutil.rmtree(SCRATCH, ignore_errors=True)
    print('D9_INDEPENDENT_VERIFY_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

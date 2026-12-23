#!/usr/bin/env python3
"""Exact beyond-10 verifier for D4: D9 direct Kunz cell (q,m)=(10,37).

Checks, using Python integers / exact SHA-256 only (no float arithmetic in any
assertion; the DONE time field is ignored as a number):
  * audited D9 binaries SHA-256 (gen_rows_stream, fast_search, verify_rows);
  * prior beyond-8 shard manifest/meta/.gen_done unchanged;
  * regenerated 280-shard directory: SHA256SUMS byte-identical to the prior
    manifest, regenerated meta byte-identical to the prior meta, exact summary;
  * regeneration log and all-280-shard verify_rows PASS log content;
  * with --deep: live rehash of all 280 regenerated shards (per-shard hashes
    against the prior manifest/meta, global SHA 670ebbe5, bytes 8623036506,
    rows 139661324) and symlink placement in the prior directory;
  * all 280 D9 canonical shard logs contiguous s_0000..s_0279, one exact DONE
    line each with expected rows (500000; last 161324), leaves=valid=found=0,
    exact total nodes 22293588212, canonical log SHA 962da854..., log
    manifest SHA ad35ca7b..., summary SHA a65240a3...
  * the new beyond-10 search invocation logs cover s_0090..s_0279 exactly once;
  * runs the unmodified D9 scripts/verify.py --deep --require-complete and
    asserts VERIFY_D9_ALL_PASSED plus all component tokens;
  * exact engine controls: rerun audited fast_search on regenerated s_0205
    (q=10, rows=500000, nodes=11648662, leaves=valid=found=0, matching the
    canonical saved log) and rerun verify_rows on s_0205
    (VERIFY_ROWS PASS q=10 rows=500000).
"""
import hashlib, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
REPO = HERE.parents[2]
D9 = REPO / 'research/topheavy-beyond-9/D9'
PREV8 = REPO / 'research/topheavy-beyond-8/D10_m37_q10'
SH = HERE / 'work/m37/shards_rows_q10_m37'
PREVSH = PREV8 / 'work/m37/shards_rows_q10_m37'
MDIR = HERE / 'work/m37'
LOGS = HERE / 'logs'
D9MDIR = D9 / 'work/m37'
D9LOG = D9MDIR / 'logs_rows_q10_m37'

Q = 10; ROWS = 139661324; BYTES = 8623036506; NSH = 280; CHUNK = 500000
LAST_ROWS = ROWS - (NSH - 1) * CHUNK
ROW_SHA = '670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20'
PRIOR_MAN_SHA = '40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac'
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

def sha256(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b: break
            h.update(b)
    return h.hexdigest()

def die(msg):
    raise AssertionError(msg)

def parse_done_exact(path):
    raw = path.read_bytes()
    lines = raw.decode().rstrip('\n').split('\n')
    if len(lines) != 1: die(f'{path}: expected exactly one line, got {len(lines)}')
    m = DONE_RE.match(lines[0])
    if not m: die(f'{path}: malformed DONE line {lines[0]!r}')
    q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
    return raw, dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found)

def main():
    deep = '--deep' in sys.argv[1:]
    # A. audited binaries
    for name, h in (('gen_rows_stream', GEN_SHA), ('fast_search', FAST_SHA), ('verify_rows', VR_SHA)):
        p = D9 / 'bin' / name
        if not p.exists(): die(f'missing audited binary {p}')
        got = sha256(p)
        if got != h: die(f'binary {name} sha {got}!={h}')
    print('AUDITED BINARIES SHA OK (gen_rows_stream, fast_search, verify_rows)')
    # B. prior manifest/meta untouched
    prior_man = PREVSH / 'SHA256SUMS'
    if not prior_man.exists() or sha256(prior_man) != PRIOR_MAN_SHA: die('prior manifest missing or hash changed')
    prior_meta = PREV8 / 'work/m37/rows_q10_m37.meta.txt'
    if not prior_meta.exists() or sha256(prior_meta) != META_SHA: die('prior meta missing or hash changed')
    gd = PREVSH / '.gen_done'
    if not gd.exists() or sha256(gd) != 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855':
        die('prior .gen_done missing or content changed')
    # C. regenerated manifest/meta/summary
    our_man = SH / 'SHA256SUMS'
    if not our_man.exists(): die('missing regenerated SHA256SUMS')
    if our_man.read_bytes() != prior_man.read_bytes(): die('regenerated SHA256SUMS bytes differ from prior')
    if sha256(our_man) != PRIOR_MAN_SHA: die('regenerated SHA256SUMS hash mismatch')
    our_meta = MDIR / 'rows_q10_m37.regenerated.meta.txt'
    if not our_meta.exists(): die('missing regenerated meta')
    if our_meta.read_bytes() != prior_meta.read_bytes(): die('regenerated meta bytes differ from prior')
    if sha256(our_meta) != META_SHA: die('regenerated meta hash mismatch')
    if (MDIR / 'gen_rows_q10_m37.out').read_text().strip() != f'q=10 m=37 minL=30 rows={ROWS}':
        die('gen_rows_stream stdout summary mismatch')
    expect_summary = (f'REGENERATED rows={ROWS} bytes={BYTES} shards={NSH} sha256={ROW_SHA} bad=0\n'
                      'PER_SHARD_SHA_MATCH_PRIOR_MANIFEST=1\n'
                      'PER_SHARD_META_ROW_SIZE_MATCH=1\n'
                      f'PRIOR_MANIFEST_SHA256={PRIOR_MAN_SHA}\n')
    if (MDIR / 'rows_q10_m37.regenerated_summary.txt').read_text() != expect_summary:
        die('regenerated summary content mismatch')
    print('REGENERATED MANIFEST/META/SUMMARY OK (meta+manifest byte-identical to prior; global SHA 670ebbe5)')
    # D. regeneration + verify_rows logs
    rt = (LOGS / 'regenerate_stream_shards.log').read_text()
    for needle in (f'REGENERATED rows={ROWS} bytes={BYTES} shards={NSH} sha256={ROW_SHA} bad=0',
                   'PER_SHARD_SHA_MATCH_PRIOR_MANIFEST=1', 'PER_SHARD_META_ROW_SIZE_MATCH=1',
                   f'PRIOR_MANIFEST_SHA256={PRIOR_MAN_SHA}', 'gen_out=q=10 m=37 minL=30 rows=139661324',
                   'shards_symlinked=280', 'REGEN_STREAM_SHARDS_DONE'):
        if needle not in rt: die(f'regen log missing {needle!r}')
    vl = (LOGS / 'verify_rows_all_shards.log').read_text().splitlines()
    if len(vl) != NSH + 2: die(f'verify_rows_all log line count {len(vl)}!={NSH+2}')
    if vl[0] != f'VERIFY_ROWS_ALL_BEGIN q=10 shards=280 bin_sha={VR_SHA}': die('verify_rows_all begin line mismatch')
    if vl[-1] != f'VERIFY_ROWS_ALL_PASS q=10 rows={ROWS} shards=280': die('verify_rows_all final line mismatch')
    for i in range(NSH):
        exp = CHUNK if i < NSH - 1 else LAST_ROWS
        if vl[1 + i] != f's_{i:04d}.txt VERIFY_ROWS PASS q=10 rows={exp}': die(f'verify_rows_all line {i} mismatch')
    print('REGENERATION LOG + ALL-280 VERIFY_ROWS LOG OK')
    # E. manifest/meta parse + size checks
    man = {}
    for ln in our_man.read_text().splitlines():
        parts = ln.split()
        if len(parts) != 2: die(f'bad manifest line {ln!r}')
        man[parts[1]] = parts[0]
    ml = our_meta.read_text().splitlines()
    if len(ml) != 7 + NSH: die('meta line count mismatch')
    meta = {}
    for ln in ml[7:]:
        name, sz, nr, h = ln.split()
        meta[name] = (int(sz), int(nr), h)
    if set(man) != {f's_{i:04d}.txt' for i in range(NSH)} or set(meta) != set(man):
        die('manifest/meta shard names mismatch')
    if ml[:7] != ['q=10 m=37 minL=30', f'rows={ROWS}', f'bytes={BYTES}', f'sha256={ROW_SHA}',
                  f'shards={NSH}', 'chunk=500000', f'last_shard_rows={LAST_ROWS}']:
        die('meta header mismatch')
    for i in range(NSH):
        name = f's_{i:04d}.txt'
        exp_rows = CHUNK if i < NSH - 1 else LAST_ROWS
        if meta[name][1] != exp_rows: die(f'meta rows mismatch {name}')
        if meta[name][2] != man[name]: die(f'meta/manifest hash mismatch {name}')
    # F. live shards / deep hash / symlinks
    names = [f's_{i:04d}.txt' for i in range(NSH)]
    live = all((SH / n).is_file() for n in names)
    if deep and not live:
        die('--deep requires all 280 regenerated shard files present')
    if live:
        for n in names:
            p = SH / n
            if p.is_symlink(): die(f'regenerated shard {n} must be a regular file')
            if p.stat().st_size != meta[n][0]: die(f'size mismatch {n}')
        if deep:
            g = hashlib.sha256(); tot_b = 0; tot_l = 0
            for i, n in enumerate(names):
                p = SH / n
                h = hashlib.sha256()
                with open(p, 'rb') as f:
                    while True:
                        b = f.read(1 << 20)
                        if not b: break
                        h.update(b); g.update(b); tot_b += len(b); tot_l += b.count(b'\n')
                if h.hexdigest() != man[n]: die(f'live shard hash mismatch {n}')
                q = PREVSH / n
                if not q.exists(): die(f'prior-dir symlink missing {n}')
                if os.path.realpath(str(q)) != os.path.realpath(str(p)):
                    die(f'prior-dir {n} does not resolve to regenerated shard')
            if tot_b != BYTES: die(f'live bytes {tot_b}!={BYTES}')
            if tot_l != ROWS: die(f'live lines {tot_l}!={ROWS}')
            if g.hexdigest() != ROW_SHA: die(f'live global sha {g.hexdigest()}!={ROW_SHA}')
            print(f'DEEP REGENERATED ROW LIST LIVE OK rows={ROWS} bytes={BYTES} shards={NSH} sha={ROW_SHA}')
        else:
            print(f'REGENERATED SHARDS LIVE (280 files, sizes OK; {ROWS} rows; use --deep to rehash)')
    else:
        print(f'REGENERATED SHARDS ABSENT; saved regeneration log SHA {sha256(LOGS / "regenerate_stream_shards.log")} attests {ROW_SHA}')
    # G. canonical D9 logs / aggregate exact state
    logs = sorted(D9LOG.glob('s_*.out'))
    if len(logs) != NSH: die(f'expected {NSH} canonical shard logs, got {len(logs)}')
    tot_nodes = 0; canon = hashlib.sha256()
    for i, p in enumerate(logs):
        if p.name != f's_{i:04d}.out': die(f'noncontiguous log {p.name}')
        raw, d = parse_done_exact(p)
        exp_rows = CHUNK if i < NSH - 1 else LAST_ROWS
        if d['q'] != Q or d['rows'] != exp_rows: die(f'log row/q mismatch {p.name}: {d}')
        if d['leaves'] != 0 or d['valid'] != 0 or d['found'] != 0: die(f'nonzero leaves/valid/found in {p.name}: {d}')
        tot_nodes += d['nodes']; canon.update(raw)
    if tot_nodes != TOT_NODES: die(f'total nodes {tot_nodes}!={TOT_NODES}')
    csha = canon.hexdigest()
    if csha != CANON_SHA: die(f'canonical log sha {csha}!={CANON_SHA}')
    lm = D9LOG / 'SHA256SUMS_logs'
    if not lm.exists(): die('missing SHA256SUMS_logs')
    lml = lm.read_text().splitlines()
    if len(lml) != NSH: die('log manifest entry count mismatch')
    for i, ln in enumerate(lml):
        h, n = ln.split()
        if n != f's_{i:04d}.out': die(f'log manifest order mismatch {n}')
        if sha256(D9LOG / n) != h: die(f'log manifest hash mismatch {n}')
    if sha256(lm) != LOG_MAN_SHA: die(f'log manifest sha mismatch {sha256(lm)}')
    summ = D9MDIR / 'search_q10_m37.out'
    if not summ.exists(): die('missing search_q10_m37.out')
    want = f'DONE q={Q} rows={ROWS} nodes={TOT_NODES} leaves=0 valid=0 found=0 time=sharded\n'
    if summ.read_text() != want: die('final summary content mismatch')
    if sha256(summ) != SUMMARY_SHA: die('final summary sha mismatch')
    print(f'D9 CANONICAL LOGS COMPLETE shards={NSH}/280 rows={ROWS} nodes={TOT_NODES} leaves=valid=found=0')
    print(f'CANONICAL_LOG_SHA={csha}')
    print(f'LOG_MANIFEST_SHA={sha256(lm)}')
    print(f'SUMMARY_SHA={sha256(summ)}')
    # H. new beyond-10 invocation logs cover s_0090..s_0279 exactly once
    done_names = []
    for p in sorted(LOGS.glob('search_run_*.log')):
        for ln in p.read_text().splitlines():
            m = re.match(r'^shard (s_\d{4}) done wall=\d+s DONE ', ln)
            if m: done_names.append(m.group(1))
    want_new = [f's_{i:04d}' for i in range(90, 280)]
    if sorted(done_names) != want_new or len(done_names) != len(set(done_names)):
        die(f'new invocation logs coverage mismatch: {len(done_names)} lines')
    print('NEW SEARCH INVOCATION LOGS COVER s_0090..s_0279 EXACTLY ONCE (190 shards)')
    # I. run unmodified D9 exact verifier
    r = subprocess.run([sys.executable, str(D9 / 'scripts/verify.py'), '--deep', '--require-complete'],
                       capture_output=True, text=True)
    if r.returncode != 0:
        die(f'D9 verify.py --deep --require-complete failed rc={r.returncode}: {r.stdout}\n{r.stderr}')
    out = r.stdout
    for needle in ('SOURCE/BINARY SHA OK (matches accepted D6 toolchain)',
                   'SEARCH LOGS COMPLETE shards=280/280 rows=139661324 nodes=22293588212 leaves=valid=found=0',
                   f'CANONICAL_LOG_SHA={CANON_SHA}', f'SUMMARY_SHA={SUMMARY_SHA}',
                   'POSITIVE CONTROLS OK (copied + fresh D9 recheck: mode0=mode1=noblev per row; all genuine rows realized)',
                   'VERIFY_D9_ALL_PASSED'):
        if needle not in out: die(f'D9 verify.py output missing {needle!r}')
    if not ('DEEP ROW LIST LIVE OK' in out or 'SAVED DEEP ROW LIST AUDIT OK' in out):
        die('D9 verify.py deep row-list audit token missing')
    print('D9 VERIFY.PY --DEEP --REQUIRE-COMPLETE: VERIFY_D9_ALL_PASSED')
    # J. exact controls on regenerated s_0205
    if live:
        env = dict(os.environ); env['OMP_NUM_THREADS'] = '1'
        r1 = subprocess.run([str(D9 / 'bin/fast_search'), str(Q), str(SH / CTRL_SHARD), '1'],
                            capture_output=True, text=True, env=env)
        if r1.returncode != 0: die(f'control fast_search failed: {r1.stderr}')
        ctrl = r1.stdout.strip()
        m = DONE_RE.match(ctrl)
        if not m: die(f'control fast_search malformed output {ctrl!r}')
        got = tuple(map(int, m.groups()[:6]))
        if got != (Q, CHUNK, CTRL_NODES, 0, 0, 0):
            die(f'control fast_search result {got} != expected (10, 500000, {CTRL_NODES}, 0, 0, 0)')
        _, saved = parse_done_exact(D9LOG / 's_0205.out')
        if (saved['q'], saved['rows'], saved['nodes'], saved['leaves'], saved['valid'], saved['found']) != got:
            die(f'control rerun differs from saved s_0205 log: {got} vs {saved}')
        r2 = subprocess.run([str(D9 / 'bin/verify_rows'), str(Q), str(SH / CTRL_SHARD)],
                            capture_output=True, text=True)
        if r2.returncode != 0 or r2.stdout.strip() != f'VERIFY_ROWS PASS q={Q} rows={CHUNK}':
            die(f'control verify_rows failed: rc={r2.returncode} out={r2.stdout!r}')
        print(f'CONTROLS OK: fast_search rerun {CTRL_SHARD} q=10 rows=500000 nodes={CTRL_NODES} leaves=valid=found=0 matches saved; verify_rows PASS')
    print('VERIFY_BEYOND10_D9_ALL_PASSED')

if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('VERIFY_BEYOND10_D9_FAILED:', e)
        sys.exit(1)

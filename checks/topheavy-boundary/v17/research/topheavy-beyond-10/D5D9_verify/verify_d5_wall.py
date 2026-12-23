#!/usr/bin/env python3
"""Independent exact wall/aggregation verifier for cell (q,|L|)=(5,38).

Reads only saved artifacts in research/topheavy-beyond-9/D5_q5_L38 and
recomputes every aggregate exactly from the deterministic chunk files
(chunks_manifest.txt + chunk_XXX.txt) and the completed chunk outputs
(chunk_XXX.out).  All comparisons use Python integers and SHA-256; time
fields are matched syntactically only (never parsed as floats).

What is checked (exact):
  * SHA-256 of search_v7 / search_v7.cpp / unpruned_search / unpruned_search.cpp
    against the accepted D5 package values;
  * chunks_manifest.txt SHA-256, structure 929 chunks (0..71 of 125 rows,
    72..928 of 25 rows, contiguous starts, total 30,425 rows), every chunk
    file SHA-256, concatenation equals width_feasible_q5_L38.txt, and the
    SHA-256 of width_feasible_q5_L38.txt;
  * search_v7 key uniqueness across all 30,425 rows (so the engine's internal
    dedupe cannot drop any row);
  * every existing chunk_XXX.out: ROW lines numbered 0..rows-1, leaves=valid=
    found=0 on every row, exactly one DONE q=5 line matching the exact row
    totals, no foreign lines;
  * independent aggregation of all completed chunks: rows, nodes, zeros,
    canonical per-row text SHA-256, merged-log SHA-256, chunk-output manifest;
  * if all 929 chunks are complete: byte-exact equality of the recomputed
    canonical file, merged log and chunk stats with the saved merge_search.py
    outputs (search_v7_canonical.txt, search_v7_all.out, search_chunk_stats.txt);
  * positive controls: saved sample-50 hash/lines/totals; live rerun of the
    50-row sample; live rerun of chunk_000 compared row-by-row with saved
    output; pruned (search_v7) vs unpruned (unpruned_search) row-equality on
    the 1,109-row positive control file with the accepted expected totals.

Exit status 0 iff every check passed; prints D5_WALL_STATUS=PARTIAL or
D5_WALL_STATUS=COMPLETE.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PKG = REPO / 'research/topheavy-beyond-9/D5_q5_L38'
CELL = PKG / 'cells' / 'q5_L38'
CH = CELL / 'search_chunks'
LOGDIR = HERE / 'logs'
SCRATCH = HERE / '.scratch'
LOGDIR.mkdir(exist_ok=True)
SCRATCH.mkdir(exist_ok=True)

EXP_SRC = {
    'search_v7.cpp': '6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c',
    'search_v7': '43448e5ea26be3eb0c46191fcdc5af39a8439af674fe5fc820dbb38b272eeeed',
    'unpruned_search.cpp': 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5',
    'unpruned_search': 'b8d23c23b34fa2ff4c5e7be00d205335a63df68fae6b68c7ac0db08169a1a09f',
}
EXP_WIDTH_SHA = 'a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6'
EXP_WIDTH_ROWS = 30425
EXP_MANIFEST_SHA = '5b956afddfd788495a6a85994f09d7e0d458b0562349d93b55625ec27bf9dcc6'
EXP_NCH = 929
EXP_SAMPLE50_SHA = 'db501bfe43632cc098833366e28e1993e129d5a2db787f898995d054b1cebed4'
EXP_SAMPLE50_DONE = (50, 58871, 0, 0, 0)
POSITIVE_ROWS = REPO / '.ultramath' / 'smxy17cya' / 'm1' / 'cells' / 'positive_rows.txt'
POS_V7_EXP = (1109, 44775, 11774, 3771, 0)
POS_UNP_EXP = (1109, 47360, 11774, 3771, 0)
CORE_ARTIFACTS = {
    'cells/q5_L38/sigs_q5_L38.txt': '47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce',
    'cells/q5_L38/sigs_q5_L38_lp_surv.txt': '17078eb1b78a1fa4d0895e8c28024bdeeed23f060e81ba7c825cb952c25e7e5e',
    'cells/q5_L38/farkas_q5_L38.jsonl.gz': '28e60f9068fd8a60d6957491d170d91cd61b9d2e01ce757b7f230bf5f63fc6a6',
    'cells/q5_L38/survkeys_q5_L38.jsonl': '8fb1dc6159d2ebaa9fb0535542b9b3e59c448a84b30424fe9a28688dbe750e55',
    'cells/q5_L38/sharp_feasible_q5_L38.txt': 'cee89b6da8dae4928db2dd8534b42787614ff748a81bcf0874e5c2828c69fe83',
    'cells/q5_L38/width_farkas_q5_L38.jsonl.gz': '894f20e889ab24209fe32185eff8f0dff51d6a4ad1e63ba14db616b516347707',
    'cells/q5_L38/width_fail_q5_L38.txt': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
}

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9]+\.[0-9]+)$')
DONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9]+\.[0-9]+)s$')
ROW_ORIG_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')
DONE_LOOSE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9]+\.[0-9]+)s$')


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def die(msg):
    print(f'D5_VERIFY_FAILED: {msg}')
    sys.exit(1)


def load_manifest():
    p = CH / 'chunks_manifest.txt'
    raw = p.read_bytes()
    got = sha_bytes(raw)
    if got != EXP_MANIFEST_SHA:
        die(f'chunks_manifest.txt sha {got} != {EXP_MANIFEST_SHA}')
    entries = []
    for ln in raw.decode().splitlines():
        tok = ln.split()
        if len(tok) != 5:
            die(f'bad manifest line {ln!r}')
        i = int(tok[0])
        vals = {}
        for x in tok[1:]:
            k, v = x.split('=')
            vals[k] = v
        if set(vals) != {'start', 'end', 'rows', 'sha256'}:
            die(f'bad manifest fields {ln!r}')
        entries.append((i, int(vals['start']), int(vals['end']),
                        int(vals['rows']), vals['sha256']))
    if len(entries) != EXP_NCH:
        die(f'manifest entries {len(entries)} != {EXP_NCH}')
    for pos, e in enumerate(entries):
        if e[0] != pos:
            die(f'manifest index order {pos} got {e[0]}')
        exp_rows = 125 if pos < 72 else 25
        if e[3] != exp_rows:
            die(f'chunk {pos} rows {e[3]} != {exp_rows}')
        if e[2] - e[1] != e[3]:
            die(f'chunk {pos} start/end/rows mismatch')
        if pos == 0 and e[1] != 0:
            die('chunk 0 start != 0')
        if pos > 0 and e[1] != entries[pos - 1][2]:
            die(f'chunk {pos} not contiguous')
    if entries[-1][2] != EXP_WIDTH_ROWS:
        die(f'manifest total rows {entries[-1][2]} != {EXP_WIDTH_ROWS}')
    return entries


def check_inputs(entries):
    for name, exp in EXP_SRC.items():
        p = PKG / 'scripts' / name
        if not p.exists():
            die(f'missing {p}')
        got = sha_file(p)
        if got != exp:
            die(f'{name} sha {got} != {exp}')
    print('SOURCES_OK ' + ' '.join(f'{k}={v}' for k, v in sorted(EXP_SRC.items())))
    for rel, exp in CORE_ARTIFACTS.items():
        p = PKG / rel
        if not p.exists():
            die(f'missing core artifact {rel}')
        got = sha_file(p)
        if got != exp:
            die(f'core artifact {rel} sha {got} != {exp}')
    print(f'CORE_ARTIFACTS_OK n={len(CORE_ARTIFACTS)} '
          f'sigs_sha={CORE_ARTIFACTS["cells/q5_L38/sigs_q5_L38.txt"]}')
    wf = CELL / 'width_feasible_q5_L38.txt'
    wraw = wf.read_bytes()
    if sha_bytes(wraw) != EXP_WIDTH_SHA:
        die('width_feasible_q5_L38.txt sha mismatch')
    wlines = wraw.decode().splitlines()
    if len(wlines) != EXP_WIDTH_ROWS or wraw != (''.join(l + '\n' for l in wlines)).encode():
        die('width_feasible_q5_L38.txt row count/newlines mismatch')
    seen = set()
    seen_keys = set()
    for ln in wlines:
        v = tuple(int(x) for x in ln.split())
        if len(v) != 18 or v[0] != 38:
            die(f'bad width-feasible row {ln!r}')
        if v in seen:
            die('duplicate width-feasible row')
        seen.add(v)
        # search_v7.cpp dedupe key for q=5 (v[2q+3], v[2q+5], v[1..q-1],
        # v[5..7], v[2q+1], v[2q+2]) = (m, rho, a1..a4, p2..p4, aq, pq)
        k = (v[13], v[15], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[11], v[12])
        if k in seen_keys:
            die(f'duplicate search_v7 key at row {ln!r}')
        seen_keys.add(k)
    concat = []
    for (i, st, en, nr, h) in entries:
        p = CH / f'chunk_{i:03d}.txt'
        if not p.exists():
            die(f'missing chunk input {p}')
        cbytes = p.read_bytes()
        if sha_bytes(cbytes) != h:
            die(f'chunk_{i:03d}.txt sha mismatch')
        clines = cbytes.decode().splitlines()
        if len(clines) != nr:
            die(f'chunk_{i:03d}.txt line count {len(clines)} != {nr}')
        concat.extend(clines)
    if concat != wlines:
        die('concatenated chunk inputs != width_feasible_q5_L38.txt')
    print(f'INPUT_MANIFEST_OK chunks={EXP_NCH} rows={EXP_WIDTH_ROWS} '
          f'width_feasible_sha={EXP_WIDTH_SHA} manifest_sha={EXP_MANIFEST_SHA} '
          f'search_v7_key_unique={len(seen_keys)}')


def parse_chunk_out(i, st, nr, p):
    if not p.exists():
        return None
    data = p.read_bytes()
    txt = data.decode('ascii')
    if data and not data.endswith(b'\n'):
        die(f'{p.name}: no trailing newline (fragment?)')
    rows_local = []
    done = None
    for ln in txt.splitlines():
        m = ROW_RE.match(ln)
        if m:
            if done is not None:
                die(f'{p.name}: ROW after DONE')
            idx = int(m.group(1))
            if idx != len(rows_local):
                die(f'{p.name}: ROW index {idx} != {len(rows_local)}')
            nn, ll, vv, ff = (int(m.group(j)) for j in range(2, 6))
            if ll != 0 or vv != 0 or ff != 0:
                die(f'{p.name}: nonzero leaves/valid/found at row {idx}: {(ll, vv, ff)}')
            rows_local.append((nn, m.group(6)))
            continue
        md = DONE_RE.match(ln)
        if md:
            if done is not None:
                die(f'{p.name}: multiple DONE lines')
            done = tuple(int(md.group(j)) for j in range(1, 6))
            continue
        die(f'{p.name}: foreign line {ln!r}')
    if len(rows_local) != nr:
        die(f'{p.name}: saw {len(rows_local)} ROW lines, expected {nr}')
    if done is None:
        die(f'{p.name}: no DONE line')
    cn = sum(x[0] for x in rows_local)
    if done != (nr, cn, 0, 0, 0):
        die(f'{p.name}: DONE {done} != {(nr, cn, 0, 0, 0)}')
    return rows_local, cn


def controls_rerun():
    sv = PKG / 'scripts' / 'search_v7'
    up = PKG / 'scripts' / 'unpruned_search'
    env = os.environ.copy()
    env.update({'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
                'MKL_NUM_THREADS': '1', 'NUMEXPR_NUM_THREADS': '1'})

    # Saved sample-50 prefix / totals.
    samp = CELL / 'sample_q5_L38_50.txt'
    sraw = samp.read_bytes()
    if sha_bytes(sraw) != EXP_SAMPLE50_SHA:
        die('sample_q5_L38_50.txt sha mismatch')
    chunk0 = (CH / 'chunk_000.txt').read_bytes().decode().splitlines()
    if sraw.decode().splitlines() != chunk0[:50]:
        die('sample_q5_L38_50.txt != first 50 lines of chunk_000.txt')
    saved50 = (PKG / 'logs' / 'sample_q5_L38_50_v7_verify.out').read_text()
    ms = None
    for ln in saved50.splitlines():
        mm = DONE_LOOSE_RE.match(ln)
        if mm and mm.group(1) == '5':
            ms = tuple(int(mm.group(j)) for j in range(2, 7))
    if ms != EXP_SAMPLE50_DONE:
        die(f'saved sample-50 DONE {ms} != {EXP_SAMPLE50_DONE}')

    # Live rerun sample-50.
    p = subprocess.run([str(sv), '5', str(samp)], cwd=str(PKG), env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        die(f'live sample-50 rerun failed: {p.stdout[-500:]}')
    (LOGDIR / 'd5_live_sample50.out').write_text(p.stdout)
    d50 = None
    for ln in p.stdout.splitlines():
        mm = DONE_RE.match(ln)
        if mm:
            d50 = tuple(int(mm.group(j)) for j in range(1, 6))
    if d50 != EXP_SAMPLE50_DONE:
        die(f'live sample-50 DONE {d50} != {EXP_SAMPLE50_DONE}')

    # Live rerun chunk_000 compared row-by-row with saved output.
    c0 = CH / 'chunk_000.txt'
    p = subprocess.run([str(sv), '5', str(c0)], cwd=str(PKG), env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        die(f'live chunk_000 rerun failed: {p.stdout[-500:]}')
    (LOGDIR / 'd5_rerun_chunk_000.out').write_text(p.stdout)
    saved_rows = []
    for ln in (CH / 'chunk_000.out').read_text().splitlines():
        mm = ROW_RE.match(ln)
        if mm:
            saved_rows.append(tuple(int(mm.group(j)) for j in range(2, 6)))
    live_rows = []
    live_done = None
    for ln in p.stdout.splitlines():
        mm = ROW_RE.match(ln)
        if mm:
            live_rows.append(tuple(int(mm.group(j)) for j in range(2, 6)))
            continue
        md = DONE_RE.match(ln)
        if md:
            live_done = tuple(int(md.group(j)) for j in range(1, 6))
        else:
            die(f'live chunk_000 foreign line {ln!r}')
    if live_rows != saved_rows:
        die('live chunk_000 rerun rows differ from saved chunk_000.out')
    if live_done != (125, sum(r[0] for r in saved_rows), 0, 0, 0):
        die(f'live chunk_000 DONE {live_done} mismatch')
    print(f'SAMPLE_CONTROLS_OK sample50={d50} chunk_000_rows=125 '
          f'chunk_000_nodes={live_done[1]} exact_match=True')

    # Pruned vs unpruned on the positive control rows.
    if not POSITIVE_ROWS.exists():
        die(f'missing control file {POSITIVE_ROWS}')
    tmp = SCRATCH / 'd5_pos_rows.txt'
    shutil.copyfile(POSITIVE_ROWS, tmp)
    pu = subprocess.run([str(up), '5', str(tmp)], cwd=str(PKG), env=env,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if pu.returncode != 0:
        die(f'unpruned positive control failed: {pu.stdout[-500:]}')
    (LOGDIR / 'd5_positive_unpruned.out').write_text(pu.stdout)
    pv = subprocess.run([str(sv), '5', str(tmp)], cwd=str(PKG), env=env,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if pv.returncode != 0:
        die(f'search_v7 positive control failed: {pv.stdout[-500:]}')
    (LOGDIR / 'd5_positive_v7.out').write_text(pv.stdout)
    up_rows = {}
    up_done = None
    for ln in pu.stdout.splitlines():
        m = ROW_ORIG_RE.match(ln)
        if m:
            i = int(m.group(1))
            if i in up_rows:
                die('duplicate unpruned ROW')
            up_rows[i] = (int(m.group(5)), int(m.group(6)), int(m.group(7)))
            continue
        md = DONE_LOOSE_RE.match(ln)
        if md:
            up_done = tuple(int(md.group(j)) for j in range(2, 7))
        else:
            die(f'unpruned foreign line {ln!r}')
    v7_rows = {}
    v7_done = None
    for ln in pv.stdout.splitlines():
        m = ROW_RE.match(ln)
        if m:
            i = int(m.group(1))
            if i in v7_rows:
                die('duplicate v7 ROW')
            v7_rows[i] = (int(m.group(3)), int(m.group(4)), int(m.group(5)))
            continue
        md = DONE_RE.match(ln)
        if md:
            v7_done = tuple(int(md.group(j)) for j in range(1, 6))
        else:
            die(f'v7 foreign line {ln!r}')
    if up_done != POS_UNP_EXP:
        die(f'unpruned DONE {up_done} != {POS_UNP_EXP}')
    if v7_done != POS_V7_EXP:
        die(f'v7 DONE {v7_done} != {POS_V7_EXP}')
    if len(v7_rows) != POS_V7_EXP[0]:
        die(f'v7 rows {len(v7_rows)} != {POS_V7_EXP[0]}')
    for i, tup in up_rows.items():
        if v7_rows.get(i) != tup:
            die(f'positive control row {i} mismatch: unpruned {tup} v7 {v7_rows.get(i)}')
    for i, tup in v7_rows.items():
        if (tup[1] or tup[2]) and i not in up_rows:
            die(f'positive control extra valid/found row {i} in v7: {tup}')
    print(f'PRUNED_VS_UNPRUNED_CONTROL_OK rows={len(v7_rows)} valid_rows={len(up_rows)} '
          f'v7={v7_done} unpruned={up_done}')


def main():
    entries = load_manifest()
    check_inputs(entries)

    completed = []
    canonical = []
    log_lines = []
    stats_lines = []
    total_nodes = total_leaves = total_valid = total_found = 0
    total_rows = 0
    out_manifest_lines = []
    max_chunk_nodes = (0, -1)
    for (i, st, en, nr, h) in entries:
        p = CH / f'chunk_{i:03d}.out'
        res = parse_chunk_out(i, st, nr, p)
        if res is None:
            continue
        rows_local, cn = res
        completed.append(i)
        total_rows += nr
        total_nodes += cn
        if cn > max_chunk_nodes[0]:
            max_chunk_nodes = (cn, i)
        for local, (nn, tstr) in enumerate(rows_local):
            gidx = st + local
            canonical.append(f'{gidx} {nn} 0 0 0\n')
            log_lines.append(f'ROW {gidx} nodes={nn} leaves=0 valid=0 found=0 t={tstr}\n')
        stats_lines.append(f'chunk={i:03d} rows={nr} nodes={cn} leaves=0 valid=0 found=0\n')
        out_manifest_lines.append(f'{sha_file(p)}  chunk_{i:03d}.out\n')
    tmpfiles = sorted(x.name for x in CH.glob('chunk_*.out.tmp.*'))
    if tmpfiles:
        print(f'IN_PROGRESS_TMP_FILES n={len(tmpfiles)} first={tmpfiles[0]} last={tmpfiles[-1]}')

    residual = [i for i in range(EXP_NCH) if i not in set(completed)]
    residual_rows = sum(entries[i][3] for i in residual)
    ranges = []
    for c in completed:
        if ranges and c == ranges[-1][1] + 1:
            ranges[-1][1] = c
        else:
            ranges.append([c, c])
    rtxt = ','.join(f'{a}-{b}' if a != b else str(a) for a, b in ranges)
    can_text = ''.join(canonical)
    can_sha = sha_bytes(can_text.encode())
    out_man_sha = sha_bytes(''.join(out_manifest_lines).encode())
    print(f'CHUNK_OUTPUTS completed={len(completed)}/{EXP_NCH} rows={total_rows} '
          f'nodes={total_nodes} leaves=0 valid=0 found=0 '
          f'residual_chunks={len(residual)} residual_rows={residual_rows} '
          f'max_chunk_nodes={max_chunk_nodes[0]} at={max_chunk_nodes[1]}')
    print(f'COMPLETED_RANGES {rtxt}')
    print(f'CANONICAL_COMPLETED_SHA256={can_sha} rows={total_rows}')
    print(f'CHUNK_OUT_MANIFEST_SHA256={out_man_sha}')

    complete = (len(completed) == EXP_NCH)
    merge_files = [CELL / 'search_v7_canonical.txt', CELL / 'search_v7_all.out',
                   CELL / 'search_chunk_stats.txt']
    if complete:
        if total_rows != EXP_WIDTH_ROWS:
            die(f'total rows {total_rows} != {EXP_WIDTH_ROWS}')
        expected_log = ''.join(log_lines) + (
            f'DONE q=5 rows={EXP_WIDTH_ROWS} nodes={total_nodes} '
            f'leaves=0 valid=0 found=0 time=merged\n')
        expected_stats = ''.join(stats_lines) + (
            f'TOTAL rows={EXP_WIDTH_ROWS} nodes={total_nodes} '
            f'leaves=0 valid=0 found=0\n')
        allow_missing = '--allow-missing-merge' in sys.argv
        missing = [p.name for p in merge_files if not p.exists()]
        if missing:
            if not allow_missing:
                die(f'COMPLETE but missing merged output(s): {missing}')
            print(f'MERGE_FILES_ABSENT {missing} (--allow-missing-merge; '
                  f'independent complete aggregate verified; merge not yet run)')
        else:
            if merge_files[0].read_text() != can_text:
                die('search_v7_canonical.txt differs from independent recomputation')
            if merge_files[1].read_text() != expected_log:
                die('search_v7_all.out differs from independent recomputation')
            if merge_files[2].read_text() != expected_stats:
                die('search_chunk_stats.txt differs from independent recomputation')
            print(f'MERGE_FILES_EXACT canonical_sha256={can_sha} '
                  f'log_sha256={sha_bytes(expected_log.encode())} '
                  f'stats_sha256={sha_bytes(expected_stats.encode())}')
        print(f'D5_WALL_STATUS=COMPLETE chunks={EXP_NCH}/{EXP_NCH} '
              f'rows={EXP_WIDTH_ROWS} nodes={total_nodes} leaves=0 valid=0 found=0 '
              f'canonical_sha256={can_sha} '
              f'log_sha256={sha_bytes(expected_log.encode())} '
              f'stats_sha256={sha_bytes(expected_stats.encode())}')
    else:
        for p in merge_files:
            if p.exists():
                die(f'partial state but merged output {p.name} exists')
        # Cross-check optional partial stats/residual files if present.
        ps = CELL / 'search_partial_stats.txt'
        if ps.exists():
            txt = ps.read_text()
            last = txt.strip().splitlines()[-2:]
            exp_lines = [
                f'COMPLETED chunks={len(completed)} rows={total_rows} nodes={total_nodes} '
                f'leaves=0 valid=0 found=0',
                f'RESIDUAL chunks={len(residual)} first={residual[0] if residual else -1} '
                f'last={residual[-1] if residual else -1} rows={residual_rows}']
            if last == exp_lines:
                print('PARTIAL_STATS_FILE=CONSISTENT')
            else:
                print('PARTIAL_STATS_FILE=STALE (informational; not used as evidence)')
        print(f'D5_WALL_STATUS=PARTIAL completed={len(completed)}/{EXP_NCH} '
              f'rows={total_rows} nodes={total_nodes} leaves=0 valid=0 found=0 '
              f'residual_chunks={len(residual)} residual_rows={residual_rows} '
              f'canonical_completed_sha256={can_sha}')

    if '--no-controls' not in sys.argv:
        controls_rerun()
    else:
        print('CONTROLS_SKIPPED --no-controls')
    shutil.rmtree(SCRATCH, ignore_errors=True)
    print('D5_INDEPENDENT_VERIFY_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

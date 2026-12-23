#!/usr/bin/env python3
"""Exact saved-state checker for Paper 15 v19: K=11 forced-both exclusion.

All assertions use Python integers and SHA-256 only.  The package holds the
canonical K=11 forced-both data files, the 16 deterministic shard outputs,
the exact search source and the saved brute-force controls.  The checker
verifies the pinned hashes, rebuilds the case list from the canonical data,
reads every shard output, and rebuilds the search program from source for the
live controls.  The compiled binary and the non-forced stream are not
stored.  The original Open Math OS verifier verify_k11_forced.py is included
unchanged under research/topheavy-beyond-10/K11/scripts/.  It also pins the
compiled binary and the D10 originals, which are not published here.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
K11 = HERE / 'research/topheavy-beyond-10/K11'
BRUTE = HERE / 'research/topheavy-beyond-9/D10/work/brute_k11'
SRC = K11 / 'scripts' / 'search_k11_gen.cpp'

SRC_SHA = '129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2'
DATA_SHA = {
    'k11_cases_full.txt': '7696251fad307c9cb4f7a0514b4f5c131d0195be2dea1c96b92748a89df9f673',
    'k11_allowed_full.txt': '6a17d478aab69f995ec7e7c8f2994f9a6cef8a9ea55731e982b9c4887adc95d5',
    'k11_survD3.txt': 'a5e9f5f2d2ca3c1f7a5fcae44a7d92d3e22ee06354aa289c64e7cb46ad0b324b',
    'k11_forced.txt': 'adcb002edada670b5c803dc4c21e2402879b4fb9cb8cc6f63ce489e0ddbd2f5a',
    'k11_forced_cases_search.txt': '857d68f8014d7c9904c623103e29b4c36b10c3fe01cc5efd931b6d3c9a61c05a',
}
MAXA = 66
NSH = 16
TOTAL = 46687
NODES = 48058881
CANON_SHA = '50a3a3839d303b78b1b22604893371f6ba18b8812642e91de021f483542ea781'
SAMPLE_IDX = [0, 7, 100, 999, 5000, 12345, 23456, 30000, 38000, 42000,
              44000, 45500, 46176, 46300, 46686]
SAMPLE_NODES = 151652
CASE_RE = re.compile(
    r'^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) '
    r'leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$')


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def die(msg):
    print('K11_V19_VERIFY_FAILED:', msg)
    sys.exit(1)


def parse_case11(text, source, require_zero=True):
    out = {}
    for lineno, raw in enumerate(text.splitlines(), 1):
        if not raw.strip():
            continue
        m = CASE_RE.match(raw)
        if not m:
            die(f'{source}:{lineno}: bad CASE11 line {raw[:120]!r}')
        a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
        D = list(map(int, m.group(11).split(',')))
        rest = m.group(12)
        if rest not in ('', ' CAPPED'):
            die(f'{source}:{lineno}: bad trailing text {rest!r}')
        if len(D) != 12 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nodes:
            die(f'{source}:{lineno}: bad D array')
        if nodes < 1 or 'CAPPED' in rest:
            die(f'{source}:{lineno}: bad node count or CAPPED line')
        if require_zero and (dmax != 0 or leaves != 0 or found != 0):
            die(f'{source}:{lineno}: nonzero dmax/leaves/found')
        key = (a2, a3, a4, de, rho, p4)
        if key in out:
            die(f'{source}:{lineno}: duplicate key {key}')
        out[key] = dict(line=raw, dmax=dmax, nodes=nodes, leaves=leaves, found=found)
    return out


def check_sources_and_data():
    if sha(SRC) != SRC_SHA:
        die('source SHA-256 mismatch for search_k11_gen.cpp')
    print('SOURCE SHA OK (search_k11_gen.cpp)')
    for name, exp in DATA_SHA.items():
        p = K11 / 'data' / name
        if not p.exists() or sha(p) != exp:
            die(f'data file missing or SHA-256 mismatch: {name}')
    print('DATA SHA OK (5 canonical K=11 forced-both files)')

    full_rows = []
    keys = {}
    sigs = set()
    for ln in (K11 / 'data' / 'k11_cases_full.txt').read_text().splitlines():
        p = ln.split()
        if not p:
            continue
        if len(p) != 8 or p[0] != 'forced':
            die(f'bad k11_cases_full line: {ln[:120]!r}')
        a2, a3, a4, de, rho, p4, nallow = map(int, p[1:])
        if de != 616 + 20 * a2 + 8 * a3 - 4 * a4:
            die(f'defect formula mismatch: {ln[:120]!r}')
        key = (a2, a3, a4, de, rho, p4)
        if key in keys:
            die(f'duplicate case key {key}')
        keys[key] = (0, nallow)
        sigs.add((a2, a3, a4))
        full_rows.append((a2, a3, a4, de, rho, p4, 0, nallow))
    if len(full_rows) != TOTAL:
        die(f'expected {TOTAL} cases, got {len(full_rows)}')
    surv = set(tuple(map(int, ln.split()))
               for ln in (K11 / 'data' / 'k11_survD3.txt').read_text().splitlines() if ln.strip())
    if len(surv) != 1172 or sigs != surv:
        die('signature set differs from k11_survD3.txt')
    reg_lines = ''.join('forced %d %d %d %d %d %d %d %d\n' % r for r in full_rows).encode()
    if hashlib.sha256(reg_lines).hexdigest() != DATA_SHA['k11_forced_cases_search.txt']:
        die('rebuilt search-ready cases differ from the pinned file')
    if (K11 / 'data' / 'k11_forced_cases_search.txt').read_bytes() != reg_lines:
        die('search-ready cases file is not byte-identical to the rebuild')

    rows = []
    for ln in (K11 / 'data' / 'k11_forced_cases_search.txt').read_text().splitlines():
        p = ln.split()
        if not p:
            continue
        a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
        key = (a2, a3, a4, de, rho, p4)
        if dmax != 0 or key not in keys or keys[key] != (dmax, nallow):
            die(f'search-ready row mismatch: {ln[:120]!r}')
        rows.append(key)
    if len(rows) != TOTAL or len(set(rows)) != TOTAL:
        die('search-ready keys are not unique')

    group = {}
    nallow_lines = 0
    maxgrp = 0
    for ln in (K11 / 'data' / 'k11_allowed_full.txt').read_text().splitlines():
        p = ln.split()
        if not p:
            continue
        if len(p) != 9 or p[5] != 'forced':
            die(f'bad allowed line: {ln[:120]!r}')
        a2, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
        if U + a2 != MAXA or U < 0 or V < 1 or W < 0:
            die(f'bad allowed triple: {ln[:120]!r}')
        group.setdefault((a2, a3, a4, rho, p4), []).append((U, V, W))
        nallow_lines += 1
    if nallow_lines != 627998 or len(group) != TOTAL:
        die('allowed file count mismatch')
    for key in rows:
        a2, a3, a4, de, rho, p4 = key
        kk = (a2, a3, a4, rho, p4)
        nallow = keys[key][1]
        if kk not in group or len(group[kk]) != nallow or len(set(group[kk])) != nallow:
            die(f'allowed group mismatch for {key}')
        maxgrp = max(maxgrp, nallow)
    if maxgrp != 95:
        die(f'max allowed group {maxgrp}, expected 95')
    print('DATA CONSISTENCY OK (46,687 cases, 1,172 signatures, 627,998 allowed triples, max group 95)')
    return rows


def check_shards(rows):
    cert = json.loads((K11 / 'logs' / 'k11_forced_certificate.json').read_text())
    summary = (cert['total_cases'], cert['num_shards'], cert['unique_completed'], cert['residual'],
               cert['nodes'], cert['leaves'], cert['found'], cert['capped'],
               cert['complete'], cert['search_ready_cases_sha256'])
    if summary != (TOTAL, NSH, TOTAL, 0, NODES, 0, 0, 0, True,
                   DATA_SHA['k11_forced_cases_search.txt']):
        die('certificate summary mismatch')
    exp_by_shard = [set() for _ in range(NSH)]
    for idx, key in enumerate(rows):
        exp_by_shard[idx % NSH].add(key)
    by_key = {}
    total_nodes = 0
    for si in range(NSH):
        fn = K11 / 'outputs' / 'shards' / ('shard_%02d_of_16.txt' % si)
        if not fn.exists() or sha(fn) != cert['shards'][si]['sha256']:
            die(f'shard {si:02d} missing or SHA-256 mismatch')
        got = parse_case11(fn.read_text(), fn.name)
        if set(got) != exp_by_shard[si]:
            die(f'shard {si:02d} does not cover its expected keys exactly')
        for key, val in got.items():
            if key in by_key:
                die(f'duplicate key across shards: {key}')
            by_key[key] = val
            total_nodes += val['nodes']
    if len(by_key) != TOTAL or total_nodes != NODES:
        die('aggregate key or node count mismatch')
    h = hashlib.sha256()
    for key in rows:
        h.update((by_key[key]['line'] + '\n').encode())
    if h.hexdigest() != CANON_SHA:
        die(f'canonical case-order SHA-256 mismatch: {h.hexdigest()}')
    print(f'SHARD OUTPUTS OK ({NSH} shards, {TOTAL} keys, {total_nodes} nodes, canonical SHA 50a3a383...)')
    return by_key


def check_brute_controls(exe, td):
    # Control 1: no allowed list.  Each signature group has its expected count.
    exp_none = {}
    for ln in (BRUTE / 'brute_expected_none.txt').read_text().splitlines():
        a2, a3, a4, rho, p4, count = map(int, ln.split())
        exp_none[(a2, a3, a4, rho, p4)] = count
    out = os.path.join(td, 'out_none.txt')
    subprocess.run([exe, '--batch', str(BRUTE / 'brute_cases_none.txt'), 'NONE', out, '0', '1'],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got = parse_case11(Path(out).read_text(), 'out_none.txt', require_zero=False)
    saved = parse_case11((BRUTE / 'brute_out_none.txt').read_text(), 'brute_out_none.txt',
                         require_zero=False)
    if set(got) != set(saved) or len(got) != 6:
        die('brute none control key set mismatch')
    found = nodes = 0
    for key, val in got.items():
        a2, a3, a4, de, rho, p4 = key
        if val['line'] != saved[key]['line'] or val['dmax'] != MAXA:
            die(f'brute none control line differs for {key}')
        if val['found'] != exp_none[(a2, a3, a4, rho, p4)]:
            die(f'brute none found count differs for {key}')
        found += val['found']
        nodes += val['nodes']
    if found != 92 or nodes != 6299:
        die(f'brute none totals found={found} nodes={nodes}')
    print('BRUTE CONTROL NONE OK (6 groups, 92 realizations, 6299 nodes, byte-identical to saved)')

    # Control 2: allowed tuple list.  Each key has one allowed tuple group.
    exp_tup = {}
    for ln in (BRUTE / 'brute_expected_tuple.txt').read_text().splitlines():
        a2, a3, a4, rho, p4, U, V, W, count = map(int, ln.split())
        exp_tup[(a2, a3, a4, rho, p4)] = (U, V, W, count)
    out = os.path.join(td, 'out_tuple.txt')
    subprocess.run([exe, '--batch', str(BRUTE / 'brute_cases_tuple.txt'),
                    str(BRUTE / 'brute_allowed_tuple.txt'), out, '0', '1'],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    got = parse_case11(Path(out).read_text(), 'out_tuple.txt', require_zero=False)
    saved = parse_case11((BRUTE / 'brute_out_tuple.txt').read_text(), 'brute_out_tuple.txt',
                         require_zero=False)
    if set(got) != set(saved) or len(got) != 6:
        die('brute tuple control key set mismatch')
    found = nodes = 0
    for key, val in got.items():
        a2, a3, a4, de, rho, p4 = key
        U, V, W, count = exp_tup[(a2, a3, a4, rho, p4)]
        if val['line'] != saved[key]['line']:
            die(f'brute tuple control line differs for {key}')
        if val['dmax'] != MAXA - (U + a2) or val['found'] != count:
            die(f'brute tuple count or dmax differs for {key}')
        found += val['found']
        nodes += val['nodes']
    if found != 92 or nodes != 3793:
        die(f'brute tuple totals found={found} nodes={nodes}')
    print('BRUTE CONTROL TUPLE OK (6 groups, 92 realizations, 3793 nodes, byte-identical to saved)')


def check_controls(by_key):
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, 'search_k11_gen')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, str(SRC)], check=True)
        print('ENGINE BUILD OK (g++ -O2 -std=c++17 from source)')
        check_brute_controls(exe, td)

        lines = [ln for ln in (K11 / 'data' / 'k11_forced_cases_search.txt').read_text().splitlines()
                 if ln.strip()]
        sample = [lines[i] for i in SAMPLE_IDX]
        cases = os.path.join(td, 'sample_cases.txt')
        Path(cases).write_text('\n'.join(sample) + '\n')
        out = os.path.join(td, 'sample_out.txt')
        subprocess.run([exe, '--batch', cases, str(K11 / 'data' / 'k11_allowed_full.txt'),
                        out, '0', '1'], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        got = parse_case11(Path(out).read_text(), 'sample_out.txt')
        if len(got) != len(SAMPLE_IDX):
            die('sample rerun key count mismatch')
        total_nodes = 0
        for key, val in got.items():
            if key not in by_key or val['line'] != by_key[key]['line']:
                die(f'sample rerun line differs for {key}')
            total_nodes += val['nodes']
        if total_nodes != SAMPLE_NODES:
            die(f'sample rerun nodes {total_nodes}, expected {SAMPLE_NODES}')
        print(f'SAMPLE RERUN OK ({len(got)} cases, {total_nodes} nodes, all lines byte-identical)')


def main():
    rows = check_sources_and_data()
    by_key = check_shards(rows)
    check_controls(by_key)
    print('K11_V19_VERIFY_PASSED')


if __name__ == '__main__':
    main()

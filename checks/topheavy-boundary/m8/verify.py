#!/usr/bin/env python3
"""Exact certificate verifier for member m8 (swarm smxy17cya).

Checks saved exact-search logs, SHA-256 manifests, row-count/node totals, and
positive-control differential outputs.  All arithmetic is Python integer
arithmetic; no floating point occurs in any assertion.
"""
import hashlib, os, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]  # .../repo
PREV = REPO / '.ultramath/smxxp4gfx/m8'

DONE_RE = re.compile(
    r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

def parse_done(path, expect_q=None):
    lines = [l.strip() for l in open(path) if l.startswith('DONE ')]
    assert len(lines) == 1, f'{path}: expected exactly one DONE line, got {len(lines)}'
    m = DONE_RE.match(lines[0])
    assert m, f'{path}: malformed DONE line: {lines[0]}'
    q, rows, nodes, leaves, valid, found = map(int, m.groups())
    if expect_q is not None:
        assert q == expect_q, f'{path}: q={q} != {expect_q}'
    return dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found)

def main():
    # 1. Expected totals for our new cells.
    expected = {
        'q10_m32': dict(rows=20795375, nodes=1861107309, files=84),
        'q7_m33':  dict(rows=877994,   nodes=227209146),
        'q8_m33':  dict(rows=3079682,  nodes=543566931),
        'q9_m33':  dict(rows=10975408, nodes=1443973528),
        'q10_m33': dict(rows=31583813, nodes=3185093234),
    }

    # 2. q=10, m=32: 84 deterministic chunks (83 x 250000 + 45375 rows).
    rows_tot = nodes_tot = 0
    for i in range(84):
        p = HERE / f'results_q10_m32/chunk_{i:04d}.out'
        d = parse_done(p, expect_q=10)
        erows = 45375 if i == 83 else 250000
        assert d['rows'] == erows, f'{p}: rows {d["rows"]} != {erows}'
        assert d['leaves'] == 0 and d['valid'] == 0 and d['found'] == 0, f'{p}: nonzero leaf/valid/found'
        rows_tot += d['rows']; nodes_tot += d['nodes']
    assert rows_tot == expected['q10_m32']['rows'], (rows_tot, expected['q10_m32']['rows'])
    assert nodes_tot == expected['q10_m32']['nodes'], (nodes_tot, expected['q10_m32']['nodes'])
    print(f'q10_m32 OK rows={rows_tot} nodes={nodes_tot} leaves=valid=found=0')

    # 3. m=33, q=7..10 search logs.
    grand_rows = rows_tot; grand_nodes = nodes_tot
    for q in (7, 8, 9, 10):
        p = HERE / f'work/m33/search_q{q}_m33.out'
        d = parse_done(p, expect_q=q)
        ex = expected[f'q{q}_m33']
        assert d['rows'] == ex['rows'], (q, d['rows'], ex['rows'])
        assert d['nodes'] == ex['nodes'], (q, d['nodes'], ex['nodes'])
        assert d['leaves'] == 0 and d['valid'] == 0 and d['found'] == 0
        grand_rows += d['rows']; grand_nodes += d['nodes']
        print(f'q{q}_m33 OK rows={d["rows"]} nodes={d["nodes"]} leaves=valid=found=0')
    print(f'NEW CELLS TOTAL rows={grand_rows} nodes={grand_nodes}')
    assert grand_rows == 67312272 and grand_nodes == 7260950148

    # 4. Row-list SHA-256 values (deterministic enumerators).
    row_hashes = {
        'work/m33/rows_q7_m33.txt':  '899b56ce877edb985aa2406606c823096fad36349019f2d490a09d309687975f',
        'work/m33/rows_q8_m33.txt':  '98f00956b1f911ef2f7c1f530e7c0645cd4feca28418b1ad388c6531c930fbad',
        'work/m33/rows_q9_m33.txt':  'fbd6c86687e0dd0b06121ee844fb018d006f48b36727419d6553cd1d56a76c1b',
        'work/m33/rows_q10_m33.txt': 'b9a2206528f35ea2fa30dbe5368a2c927129084f111df4950e6ab6c9a3ecaaa9',
    }
    for rel, h in row_hashes.items():
        p = HERE / rel
        if not p.exists():
            print(f'NOTE row list {rel} not published; regenerate it with gen_rows (expected sha256 {h})')
            continue
        got = sha256(p)
        assert got == h, f'{rel}: sha256 {got} != {h}'
        print(f'SHA256 OK {rel} {h}')

    # 5. The q=10,m=32 input row file and its 84 input chunks (from the
    #    accepted previous-swarm m8 work package, read-only).
    rowp = PREV / 'outputs/rows/rows_q10_m32.txt'
    if rowp.exists():
        got = sha256(rowp)
        assert got == '550a3921170d4b3c91c238aacdfd42c380eda593ae1e23573598d4ec67fd4c6d', got
        print('SHA256 OK previous rows_q10_m32.txt')
    else:
        print('NOTE previous q10_m32 row file absent; checking chunk hashes only')
    chunk_dir = PREV / 'work/chunks_q10_m32'
    manifest = HERE / 'work/m33/chunks_q10_m32_input_basename.sha256'
    if chunk_dir.exists():
        n = 0
        for ln in open(manifest):
            h, name = ln.split()
            got = sha256(chunk_dir / name)
            assert got == h, f'chunk {name}: sha256 {got} != {h}'
            n += 1
        assert n == 84, n
        print(f'SHA256 OK all {n} q10_m32 input chunks')
    else:
        print('NOTE previous chunk directory absent; skipping input chunk hashes')

    # 6. Cross-check: baseline mode 0 reproduces the accepted m8 chunk-0 node count.
    d = parse_done(HERE / 'work/crosscheck_q10m32_chunk0000_mode0.out', expect_q=10)
    assert d['rows'] == 250000 and d['nodes'] == 20279518
    assert d['leaves'] == 0 and d['valid'] == 0 and d['found'] == 0
    print('cross-check mode0 chunk_0000 OK nodes=20279518')

    # 7. Positive controls: for actual small semigroups (m<=5, q=2..6), mode 0 and
    #    the pruned mode 1 must agree on valid and found counts.
    for q in range(2, 7):
        for mode in (0, 1):
            p = HERE / f'work/positive/out_q{q}_mode{mode}.txt'
            d = parse_done(p, expect_q=q)
            if mode == 0:
                v0, f0 = d['valid'], d['found']
            else:
                assert d['valid'] == v0 and d['found'] == f0, f'positive q={q}: mode mismatch'
                assert v0 > 0, f'positive q={q}: no valid witness found'
        print(f'positive control q={q} OK valid={v0} found={f0}')

    print('VERIFY_M8_ALL_PASSED')

if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('VERIFY_M8_FAILED:', e)
        sys.exit(1)

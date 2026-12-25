#!/usr/bin/env python3
"""Exact verifier for member m3 package (swarm smy25t8b8, RIT n=3).

All assertions use Python integers only. networkx max_weight_matching is an
exact combinatorial algorithm with integer weights.
"""
import sys, os, itertools, subprocess, time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
from boxgen import all_divsets_degree
from ritlib import graph_invariants, has_injection_py, vm_exact, greedy_vm
import book_check

def parse_wild_file(path, has_D=True):
    rows = []
    for line in open(path):
        t = line.split()
        if not t: continue
        if has_D:
            m, Ddecl, nc, nV, vm, ln = map(int, t[:6])
        else:
            m, _, nc, nV, vm, ln = map(int, t[:6])
            Ddecl = None
        coords = [tuple(map(int, s.split(','))) for s in t[6:6+ln]]
        rows.append((m, Ddecl, nc, nV, vm, frozenset(coords), t))
    return rows

def is_downset(X):
    for u in X:
        for i in range(3):
            if u[i] > 0:
                v = list(u); v[i] -= 1
                if tuple(v) not in X: return False
    return True

def main():
    t0 = time.time()
    print('[1] Lemma A (non-vertices = nonzero maximal monomials) and Theorem 1 (c<=3) on all degree<=3 downsets')
    ct = Counter(); n_shapes = 0
    for X in all_divsets_degree(3, 3):
        n_shapes += 1
        inv = graph_invariants(X)
        c = len(inv['corners'])
        # Lemma A identity (for X != {0})
        if inv['m'] > 1:
            assert inv['s'] >= 1
            assert len(inv['V']) == inv['m'] - 1 - c
        if inv['s'] == 3 and c <= 3:
            ct['c<=3_s3'] += 1
            assert 2 * inv['vm'] >= len(inv['V']), ('Theorem1 half bound', inv['m'], c)
            assert inv['margin'] >= 0, ('Theorem1 RIT', inv['m'], c, inv['margin'])
            # verify the box-complement union graph H has max degree <= c and
            # every unlooped vertex is non-isolated
            V = inv['V']; L = inv['loops']; corners = inv['corners']
            E = set()
            for w in corners:
                for u in V:
                    if u != w and all(u[i] <= w[i] for i in range(3)):
                        v = (w[0]-u[0], w[1]-u[1], w[2]-u[2])
                        if v != u:
                            assert v in V
                            a, b = (u, v) if u < v else (v, u)
                            E.add((a, b))
            deg = Counter()
            for a, b in E:
                deg[a] += 1; deg[b] += 1
            assert all(d <= c for d in deg.values()), ('degree','c',c,deg)
            for u in V:
                if u not in L:
                    assert deg[u] >= 1, ('unlooped isolated in H', u)
    assert n_shapes == 2497, n_shapes
    print('    passed;', dict(ct), 'shapes checked:', n_shapes)

    print('[2] Book family B_r, r=2..8 (exact injection, corners, vm, margin)')
    rows = book_check.check(8)
    assert len(rows) == 7
    for r, m, cnum, nV, vm, marg in rows:
        assert m == r*r and cnum == 2*r-1
        assert marg == (0 if r % 2 == 0 else 2)
    print('    passed;', rows)

    print('[3] Stored exact enumeration data: wild files')
    wild_specs = [('wild_d4_canon.txt', 2235, True),
                  ('wild_box444.txt', 195, False),
                  ('wild_box533.txt', 8, False),
                  ('wild_box543.txt', 106, False)]
    total_wild = 0
    for fname, expected, has_D in wild_specs:
        rows = parse_wild_file(HERE / fname, has_D=has_D)
        assert len(rows) == expected, (fname, len(rows), expected)
        for m, Ddecl, nc, nV, vm, X, _ in rows:
            assert is_downset(X) and len(X) == m
            inv = graph_invariants(X)
            assert inv['m'] == m and inv['s'] == 3
            assert inv['margin'] < 0
            assert tuple(sorted(inv['corners'])) == tuple(sorted(inv['corners']))
            assert len(inv['corners']) == nc
            assert len(inv['V']) == nV
            assert inv['vm'] == vm, (fname, m, inv['vm'], vm)
            if Ddecl is not None:
                assert inv['D'] == Ddecl
        total_wild += len(rows)
        print(f'    {fname}: {len(rows)} canonical wild shapes verified (margin<0)')
    assert total_wild == 2235 + 195 + 8 + 106

    print('[4] C residue-injection checker: controls and all stored wild files')
    exe = HERE / 'resinj'
    if not exe.exists():
        subprocess.run(['gcc', '-O2', '-o', str(exe), str(HERE / 'resinj.c')], check=True)
    # positive control: box {0,1}^3, injection (1,2,4) mod 8
    box = frozenset(itertools.product((0,1), repeat=3))
    invb = graph_invariants(box)
    assert invb['m'] == 8 and invb['s'] == 3 and invb['D'] == 4 and invb['vm'] == 6
    assert (1*1 + 2*0 + 4*0) % 8 == 1
    residues = {(i + 2*j + 4*k) % 8 for (i,j,k) in box}
    assert len(residues) == 8
    with open(HERE / 'pos_control.txt', 'w') as f:
        f.write('8 4 1 6 6 8 ' + ' '.join(f'{a},{b},{c}' for a,b,c in sorted(box)) + '\n')
    out = subprocess.run([str(exe), str(HERE / 'pos_control.txt')], capture_output=True, text=True, check=True)
    assert 'INJECTIVE m=8' in out.stdout and 'abc=(1,2,4)' in out.stdout, out.stdout
    # negative control: wild m=13 shape with two-corner projection
    Xw = frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),
                    (0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,1,0)])
    with open(HERE / 'neg_control.txt', 'w') as f:
        f.write('13 9 6 6 4 13 ' + ' '.join(f'{a},{b},{c}' for a,b,c in sorted(Xw)) + '\n')
    out = subprocess.run([str(exe), str(HERE / 'neg_control.txt')], capture_output=True, text=True, check=True)
    assert 'INJECTIVE' not in out.stdout, out.stdout
    assert has_injection_py(Xw, 13) is None
    for fname, expected, _ in wild_specs:
        out = subprocess.run([str(exe), str(HERE / fname)], capture_output=True, text=True, check=True)
        assert 'INJECTIVE' not in out.stdout, (fname, out.stdout[:200])
        assert f'checked {expected} shapes, found 0 injective' in out.stderr, out.stderr
    # independent Python cross-check of C on all wild shapes with m<=18 (36 shapes)
    checked_py = 0
    for fname, _, has_D in wild_specs:
        for m, _, nc, nV, vm, X, _ in parse_wild_file(HERE / fname, has_D=has_D):
            if m <= 18:
                assert has_injection_py(X, m) is None
                checked_py += 1
    assert checked_py >= 36
    print(f'    passed; all wild files reject injection; Python cross-checked {checked_py} shapes (m<=18)')

    print('[5] Stored injective D<=4 canonical shapes: every injection triple valid, margins >= 0')
    rows = []
    for line in open(HERE / 'inj_d4_canon.txt'):
        parts = line.split('X=')
        hdr = parts[0].split()
        m = int(hdr[1].split('=')[1])
        abc = hdr[6].split('=')[1].strip('()')
        a, b, c = map(int, abc.split(','))
        coords = parts[1].replace(')', ' ').replace('(', ' ').split()
        X = frozenset(tuple(map(int, s.split(','))) for s in coords)
        assert len(X) == m
        assert is_downset(X)
        vals = {(i*a + j*b + k*c) % m for (i,j,k) in X}
        assert len(vals) == m, ('bad injection triple', m, a,b,c)
        inv = graph_invariants(X)
        assert inv['s'] == 3 and inv['margin'] >= 0
        rows.append((m, len(inv['corners']), inv['margin'], inv['vm'], inv['D'], len(inv['V'])))
    assert len(rows) == 830
    by_m = Counter(r[0] for r in rows)
    by_c = Counter(r[1] for r in rows)
    by_marg = Counter(r[2] for r in rows)
    assert by_c == {1: 2, 2: 56, 3: 261, 4: 250, 5: 130, 6: 93, 7: 25, 8: 12, 9: 1}, by_c
    assert by_marg[0] == 4 and min(by_marg) == 0
    assert max(by_m) == 27
    print('    830 injective canonical shapes verified; corners=', dict(sorted(by_c.items())))
    print('    margins=', dict(sorted(by_marg.items())))

    print('[6] Explicit counterexamples / structural statements')
    # (a) unbounded corners: book B_6 has 11 corners and is injective
    B6 = book_check.book(6); inv6 = graph_invariants(B6)
    assert len(inv6['corners']) == 11 and inv6['margin'] == 0
    # (b) injective but genuinely 3D (all three squarefree degree-2 monomials), equality m=16 c=3
    X16 = frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),
                     (0,2,0),(0,2,1),(0,3,0),(0,3,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)])
    inv16 = graph_invariants(X16)
    assert inv16['m'] == 16 and inv16['s'] == 3 and inv16['D'] == 12
    assert len(inv16['corners']) == 3 and len(inv16['V']) == 12 and inv16['vm'] == 6
    assert inv16['margin'] == 0
    assert all(t in X16 for t in [(1,1,0),(1,0,1),(0,1,1)])
    assert len({(2*i + 4*j + 5*k) % 16 for (i,j,k) in X16}) == 16
    # (c) wild (margin<0) shape whose (i,k)-projection has two-corner row widths {1,2}
    invw = graph_invariants(Xw)
    assert invw['m'] == 13 and invw['s'] == 3 and invw['D'] == 9
    assert len(invw['corners']) == 6 and len(invw['V']) == 6 and invw['vm'] == 4
    assert invw['margin'] == -2
    Y = {(u[0], u[2]) for u in Xw}
    widths = {k: sum(1 for y in Y if y[1] == k) for k in range(4)}
    assert widths == {0: 2, 1: 2, 2: 1, 3: 1}
    assert len(set(widths.values())) <= 2
    assert has_injection_py(Xw, 13) is None
    print('    passed: B_6 11 corners; genuine-3D equality m=16; two-corner-support wild m=13')

    print('[7] SHA-256 of key data files')
    import hashlib
    expected_hashes = {}
    hf = HERE / 'hashes.txt'
    if hf.exists():
        for line in open(hf):
            if line.strip():
                h, name = line.split()
                expected_hashes[name] = h
    for name in ['wild_d4_canon.txt','wild_box444.txt','wild_box533.txt','wild_box543.txt',
                 'inj_d4_canon.txt','all_d4_canon.txt']:
        data = open(HERE / name, 'rb').read()
        h = hashlib.sha256(data).hexdigest()
        if name in expected_hashes:
            assert h == expected_hashes[name], ('hash mismatch', name, h, expected_hashes[name])
        print(f'    {h}  {name}')
    print('ALL M3 PACKAGE CHECKS PASSED in %.1fs' % (time.time()-t0))

if __name__ == '__main__':
    main()

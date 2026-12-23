#!/usr/bin/env python3
"""Independent exact structural and completeness audit of cell (q,|L|)=(5,38).

Direction D5-reduce (m6): exact integer / SHA-256 arithmetic only; no floats
in any assertion.  This verifier reads the canonical prior package
research/topheavy-beyond-9/D5_q5_L38 (never writes into it) and checks:

  1. canonical width-feasible row file SHA / row count / exact identities;
  2. all 929 search chunk input files against chunks_manifest.txt and exact
     concatenation to width_feasible_q5_L38.txt;
  3. 30,425 pairwise distinct search_v7 keys (so search_v7's internal per-chunk
     key dedupe drops zero rows; no row is skipped anywhere);
  4. every chunk_XXX.out complete: ROW indices 0..nr-1 in order, DONE line
     exactly equal to the sums, leaves=valid=found=0;
  5. independent reconstruction of canonical per-row lines and of the merged
     log; byte-equality with the packaged search_v7_canonical.txt and with the
     ROW prefix and final DONE line of search_v7_all.out;
  6. exact aggregate totals (rows=30425, nodes=4,296,202,453, zeros);
  7. positive control: live rerun of scripts/search_v7 on chunk_000.txt must
     reproduce the saved per-row nodes/leaves/valid/found exactly;
  8. negative controls (in a temporary directory): tampered node total and
     nonzero found are rejected by the same checking routine.

Usage: python3 verify_d5_structural.py [--controls]
Exit 0 prints D5_STRUCTURAL_AUDIT_PASSED.
"""
import hashlib, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
PKG = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38')
CELL = os.path.join(PKG, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')

EXPECT = {
    'full_rows': 30425,
    'full_sha': 'a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6',
    'chunks': 929,
    'nodes': 4296202453,
}

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
MDONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=merged$')


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def parse_row(line):
    t = tuple(map(int, line.split()))
    assert len(t) == 18, ('row width', len(t), line)
    return t


def search_key(t):
    # Exact key used by scripts/search_v7.cpp main():
    # m, rho, alpha_1..alpha_4, p_2..p_4, a_q, p_q.
    return (t[13], t[15], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[11], t[12])


def check_identities(t):
    L = t[0]
    al = t[1:5]
    ps = t[5:8]
    n, D, delta, aq, pq, m, e, rho = t[8:16]
    assert t[16] == 0 and t[17] == 0
    assert L == 38
    assert L == 5 + 4 * al[0] + 3 * al[1] + 2 * al[2] + al[3]
    assert delta == 3 * al[0] + 2 * al[1] + al[2]
    assert m == 1 + sum(al) + aq + pq
    assert e == n + pq
    assert n == (al[0] + 1) + ps[0] + ps[1] + ps[2]
    assert D == (al[1] - ps[0]) + (al[2] - ps[1]) + (al[3] - ps[2])
    assert all(0 <= ps[i] <= al[i + 1] for i in range(3))
    assert al[0] <= m - 1 - rho
    assert 0 <= rho <= m - 2


def check_all(outdir, require_packaged_match=True):
    """Audit all chunk outputs from outdir; return aggregate dictionary."""
    rows_bytes = open(os.path.join(CELL, 'width_feasible_q5_L38.txt'), 'rb').read()
    assert sha256_bytes(rows_bytes) == EXPECT['full_sha']
    lines = rows_bytes.decode().splitlines(keepends=True)
    assert len(lines) == EXPECT['full_rows']
    keys = set()
    for ln in lines:
        t = parse_row(ln)
        check_identities(t)
        k = search_key(t)
        assert k not in keys, ('duplicate search key', k)
        keys.add(k)
    assert len(keys) == EXPECT['full_rows']

    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split()
        i = int(tok[0])
        vals = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256'])
    assert sorted(manifest) == list(range(EXPECT['chunks']))
    all_chunk_lines = []
    for i in range(EXPECT['chunks']):
        st, en, nr, h = manifest[i]
        exp_nr = 125 if i < 72 else 25
        assert nr == exp_nr and st + nr == en
        if i == 0:
            assert st == 0
        p = os.path.join(CH, f'chunk_{i:03d}.txt')
        raw = open(p, 'rb').read()
        assert sha256_bytes(raw) == h, ('chunk input sha', i)
        clines = raw.decode().splitlines(keepends=True)
        assert len(clines) == nr
        # search_v7 dedupes by key inside the chunk; global key uniqueness
        # already proved above, so rows.size() == nr.
        all_chunk_lines.extend(clines)
    assert b''.join(x.encode() for x in all_chunk_lines) == rows_bytes

    canonical = []
    log_rows = []
    total_nodes = total_leaves = total_valid = total_found = 0
    for i in range(EXPECT['chunks']):
        st, en, nr, h = manifest[i]
        out = os.path.join(outdir, f'chunk_{i:03d}.out')
        seen = 0
        cn = cl = cv = cf = 0
        done = None
        for raw_line in open(out):
            line = raw_line.strip()
            if not line:
                continue
            mm = ROW_RE.match(line)
            if mm:
                local = int(mm.group(1))
                nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
                assert local == seen, ('ROW index', i, local, seen)
                seen += 1
                cn += nn; cl += ll; cv += vv; cf += ff
                gidx = st + local
                canonical.append(f'{gidx} {nn} {ll} {vv} {ff}\n')
                log_rows.append(
                    f'ROW {gidx} nodes={nn} leaves={ll} valid={vv} found={ff} t={mm.group(6)}\n')
                continue
            md = DONE_RE.match(line)
            if md:
                assert done is None, ('duplicate DONE', i)
                done = tuple(int(md.group(j)) for j in range(1, 6))
                continue
            raise AssertionError(('unparsed output line', i, line))
        assert seen == nr, ('row count', i, seen, nr)
        assert done == (nr, cn, cl, cv, cf), ('DONE mismatch', i, done, (nr, cn, cl, cv, cf))
        assert cl == 0 and cv == 0 and cf == 0, ('nonzero result', i, cl, cv, cf)
        total_nodes += cn; total_leaves += cl; total_valid += cv; total_found += cf

    assert len(canonical) == EXPECT['full_rows']
    assert total_nodes == EXPECT['nodes'], total_nodes
    assert total_leaves == total_valid == total_found == 0
    canonical_bytes = ''.join(canonical).encode()
    log_row_bytes = ''.join(log_rows).encode()
    out = {
        'rows': len(canonical),
        'nodes': total_nodes,
        'leaves': total_leaves,
        'valid': total_valid,
        'found': total_found,
        'canonical_sha': sha256_bytes(canonical_bytes),
        'log_row_sha': sha256_bytes(log_row_bytes),
        'canonical_bytes': canonical_bytes,
        'log_row_bytes': log_row_bytes,
    }
    if require_packaged_match:
        cpath = os.path.join(CELL, 'search_v7_canonical.txt')
        if os.path.exists(cpath):
            assert open(cpath, 'rb').read() == canonical_bytes, 'packaged canonical mismatch'
            out['packaged_canonical_sha'] = sha256_file(cpath)
        lpath = os.path.join(CELL, 'search_v7_all.out')
        if os.path.exists(lpath):
            full_log = open(lpath, 'rb').read()
            assert full_log.startswith(log_row_bytes), 'packaged log row prefix mismatch'
            tail = full_log[len(log_row_bytes):].decode()
            md = MDONE_RE.match(tail.strip())
            assert md, ('packaged merged DONE line', tail)
            assert tuple(int(md.group(j)) for j in range(1, 6)) == (
                EXPECT['full_rows'], total_nodes, 0, 0, 0)
            out['packaged_log_sha'] = sha256_file(lpath)
    return out


def positive_control():
    # Live rerun of the saved exact engine on chunk_000 (125 rows, tiny).
    chunk = os.path.join(CH, 'chunk_000.txt')
    exe = os.path.join(PKG, 'scripts', 'search_v7')
    env = os.environ.copy()
    env['OMP_NUM_THREADS'] = '1'
    p = subprocess.run([exe, '5', chunk], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, check=True, cwd=PKG, env=env)
    saved = open(os.path.join(CH, 'chunk_000.out')).read()
    a = {}
    for line in p.stdout.splitlines():
        m = ROW_RE.match(line.strip())
        if m:
            a[int(m.group(1))] = tuple(int(m.group(j)) for j in range(2, 6))
    b = {}
    for line in saved.splitlines():
        m = ROW_RE.match(line.strip())
        if m:
            b[int(m.group(1))] = tuple(int(m.group(j)) for j in range(2, 6))
    assert a == b and len(a) == 125, 'positive control chunk_000 mismatch'
    done = [DONE_RE.match(l.strip()) for l in p.stdout.splitlines()]
    done = [m for m in done if m]
    assert len(done) == 1
    assert tuple(int(done[0].group(j)) for j in range(1, 6)) == (
        125, sum(v[0] for v in b.values()), 0, 0, 0)
    return sum(v[0] for v in b.values())


def negative_controls(tmp_root):
    # Tamper with two distinct chunk outputs and require rejection.
    base = check_all(os.path.join(CH), require_packaged_match=False)
    assert base is not None
    for mode in ('node', 'found'):
        d = tempfile.mkdtemp(dir=tmp_root)
        try:
            for i in range(EXPECT['chunks']):
                src = os.path.join(CH, f'chunk_{i:03d}.out')
                os.symlink(src, os.path.join(d, f'chunk_{i:03d}.out'))
            victim = os.path.join(CH, 'chunk_000.out')
            text = open(victim).read().splitlines()
            out = []
            changed = False
            for line in text:
                m = ROW_RE.match(line.strip())
                if m and not changed:
                    nn = int(m.group(2)); ll = int(m.group(3)); vv = int(m.group(4)); ff = int(m.group(5))
                    if mode == 'node':
                        nn += 1
                    else:
                        ff = 1
                    out.append(f'ROW {m.group(1)} nodes={nn} leaves={ll} valid={vv} found={ff} t={m.group(6)}')
                    changed = True
                else:
                    out.append(line)
            # remove symlink then write tampered file
            os.unlink(os.path.join(d, 'chunk_000.out'))
            with open(os.path.join(d, 'chunk_000.out'), 'w') as f:
                f.write('\n'.join(out) + '\n')
            try:
                check_all(d, require_packaged_match=False)
            except AssertionError:
                pass
            else:
                raise AssertionError(f'negative control {mode} was not rejected')
        finally:
            shutil.rmtree(d, ignore_errors=True)


def main():
    controls = '--controls' in sys.argv
    # Additional structural facts for the report.
    rows = [parse_row(l) for l in open(os.path.join(CELL, 'width_feasible_q5_L38.txt'))]
    from collections import Counter
    by_al1 = Counter(t[1] for t in rows)
    res = check_all(CH, require_packaged_match=True)
    print('AUDIT canonical rows=%d sha256=%s' % (EXPECT['full_rows'], EXPECT['full_sha']))
    print('AUDIT search chunks=%d unique_search_keys=%d dedupe_drops=0' % (EXPECT['chunks'], len(set(search_key(t) for t in rows))))
    print('AUDIT al1 distribution ' + ' '.join(f'al1={k}:{by_al1[k]}' for k in sorted(by_al1)))
    print('AUDIT all chunks complete rows=%d nodes=%d leaves=%d valid=%d found=%d' % (
        res['rows'], res['nodes'], res['leaves'], res['valid'], res['found']))
    print('AUDIT canonical_per_row_sha256=%s' % res['canonical_sha'])
    print('AUDIT merged_log_row_prefix_sha256=%s' % res['log_row_sha'])
    if 'packaged_canonical_sha' in res:
        print('AUDIT packaged canonical/log SHA match: canonical=%s log=%s' % (
            res['packaged_canonical_sha'], res['packaged_log_sha']))
    # Cross-check packaged search_chunk_stats.txt if present.
    spath = os.path.join(CELL, 'search_chunk_stats.txt')
    if os.path.exists(spath):
        rows_in = [parse_row(l) for l in open(os.path.join(CELL, 'width_feasible_q5_L38.txt'))]
        # rebuild chunk totals from canonical per-row outputs
        canon_nodes = []
        for l in open(os.path.join(CELL, 'search_v7_canonical.txt')):
            a = list(map(int, l.split()))
            canon_nodes.append(a[1])
        exp_lines = []
        idx = 0
        for i in range(929):
            nr = 125 if i < 72 else 25
            cn = sum(canon_nodes[idx:idx + nr]); idx += nr
            exp_lines.append(f'chunk={i:03d} rows={nr} nodes={cn} leaves=0 valid=0 found=0\n')
        exp_lines.append(f'TOTAL rows=30425 nodes={EXPECT["nodes"]} leaves=0 valid=0 found=0\n')
        assert open(spath).read() == ''.join(exp_lines), 'search_chunk_stats mismatch'
        print('AUDIT packaged search_chunk_stats.txt exact match')
    if controls:
        n0 = positive_control()
        print('CONTROL positive live search_v7 chunk_000 exact nodes=%d' % n0)
        tmp_root = tempfile.mkdtemp(dir=HERE)
        try:
            negative_controls(tmp_root)
        finally:
            shutil.rmtree(tmp_root, ignore_errors=True)
        print('CONTROL negative tampered-node and tampered-found rejected')
    print('D5_STRUCTURAL_AUDIT_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

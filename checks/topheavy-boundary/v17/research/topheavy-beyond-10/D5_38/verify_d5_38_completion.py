#!/usr/bin/env python3
"""Exact integer-only completion verifier for cell (q,|L|)=(5,38).

Checks, from saved artifacts only:
  1. every one of the 929 chunk input files matches chunks_manifest.txt and the
     concatenation equals width_feasible_q5_L38.txt (SHA a72ee2b5...);
  2. every one of the 929 chunk_XXX.out files exists, has sequential ROW lines
     and one DONE line whose rows/nodes/leaves/valid/found equal exact sums;
  3. global exact totals: 929/929 chunks, 30,425 rows, 4,296,202,453 nodes,
     leaves=valid=found=0; no CAPPED/trailing/duplicate lines;
  4. exact SHA-256 hashes of merge outputs and updated stats/residual files;
  5. the package saved-only verifier log contains the exact completion markers
     and the package SHA256SUMS manifest verifies for every file.
All assertions use Python integers/strings/regex and SHA-256 only.
"""
import hashlib, os, re, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(ROOT, '..', '..', '..'))
PKG = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38')
CELL = os.path.join(PKG, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')

EXP = {
    'chunks_total': 929,
    'rows_total': 30425,
    'nodes_total': 4296202453,
    'leaves_total': 0,
    'valid_total': 0,
    'found_total': 0,
    'input_rows': 30425,
    'input_sha': 'a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6',
    'canonical_sha': '8797543cd4f419c8c099444a4f7ca21a9a3bd4e6b341d46f4dd0565c1b1eddaf',
    'log_sha': '681e42777ebbaa073a5af50a9040ed636d258d753ca57949152e04dbd9bae7fe',
    'chunk_stats_sha': 'b9a5f5e1327e63057b69564289fef7eab414581cc171df3e2b1d445aa40a9b99',
    'partial_stats_sha': 'fcf16fe69512b2ebfaa7110ef1084b1ca01bec9ed1f35db546aee0d21ba51b76',
    'residual_sha': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    'verify_log_sha': '18f18260ab43b733341c54028a0a6f6c8b06dfa2587b30567737f2f74fc6c48e',
    'package_manifest_entries': 2188,
    'range_lo': 544,
    'range_hi': 928,
    'range_chunks_done': 385,
    'range_rows_done': 9625,
    'range_nodes_done': 882693088,
}

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split(); i = int(tok[0]); v = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(v['start']), int(v['end']), int(v['rows']), v['sha256'])
    nch = len(manifest)
    assert nch == EXP['chunks_total'], nch
    assert sorted(manifest) == list(range(nch))
    # 1. Verify every chunk input against manifest and concatenation identity.
    rows_all = []
    for i in range(nch):
        p = os.path.join(CH, f'chunk_{i:03d}.txt')
        assert os.path.exists(p), ('missing input', i)
        assert sha256_file(p) == manifest[i][3], ('input sha mismatch', i)
        lines = open(p).readlines()
        st, en, nr, h = manifest[i]
        assert len(lines) == nr and st + nr == en, (i, len(lines), nr, st, en)
        if i == 0:
            assert st == 0
        rows_all.extend(lines)
    assert len(rows_all) == EXP['input_rows']
    assert sha256_file(os.path.join(CELL, 'width_feasible_q5_L38.txt')) == EXP['input_sha']
    assert rows_all == open(os.path.join(CELL, 'width_feasible_q5_L38.txt')).readlines()

    # 2-3. Verify every chunk output exactly and accumulate.
    total_rows = total_nodes = total_leaves = total_valid = total_found = 0
    range_chunks = range_rows = range_nodes = 0
    for i in range(nch):
        st, en, nr, h = manifest[i]
        p = os.path.join(CH, f'chunk_{i:03d}.out')
        assert os.path.exists(p), ('missing output', i)
        seen = 0; cn = cl = cv = cf = 0; done_rec = None
        for raw in open(p):
            line = raw.strip()
            if not line:
                continue
            m = ROW_RE.match(line)
            if m:
                assert int(m.group(1)) == seen, ('row index', i, m.group(1), seen)
                seen += 1
                nn, ll, vv, ff = (int(m.group(j)) for j in range(2, 6))
                cn += nn; cl += ll; cv += vv; cf += ff
                continue
            d = DONE_RE.match(line)
            if d:
                assert done_rec is None, ('duplicate DONE', i)
                done_rec = tuple(int(d.group(j)) for j in range(1, 6))
                continue
            raise AssertionError(('unexpected line', i, line))
        assert done_rec is not None, ('no DONE', i)
        assert seen == nr, (i, seen, nr)
        assert done_rec == (nr, cn, cl, cv, cf), (i, done_rec, nr, cn, cl, cv, cf)
        assert cl == 0 and cv == 0 and cf == 0, ('nonzero leaf/valid/found', i, cl, cv, cf)
        total_rows += nr; total_nodes += cn; total_leaves += cl; total_valid += cv; total_found += cf
        if EXP['range_lo'] <= i <= EXP['range_hi']:
            range_chunks += 1; range_rows += nr; range_nodes += cn
    assert (total_rows, total_nodes, total_leaves, total_valid, total_found) == (
        EXP['rows_total'], EXP['nodes_total'], EXP['leaves_total'], EXP['valid_total'], EXP['found_total']), (
        total_rows, total_nodes, total_leaves, total_valid, total_found)
    assert (range_chunks, range_rows, range_nodes) == (
        EXP['range_chunks_done'], EXP['range_rows_done'], EXP['range_nodes_done'])
    # No stale temporary chunk outputs.
    tmps = [f for f in os.listdir(CH) if '.tmp.' in f]
    assert not tmps, tmps

    # 4. Exact merge/stats/residual hashes.
    for rel, expkey in (
        (os.path.join(CELL, 'search_v7_canonical.txt'), 'canonical_sha'),
        (os.path.join(CELL, 'search_v7_all.out'), 'log_sha'),
        (os.path.join(CELL, 'search_chunk_stats.txt'), 'chunk_stats_sha'),
        (os.path.join(CELL, 'search_partial_stats.txt'), 'partial_stats_sha'),
        (os.path.join(CELL, 'search_residual_chunks.txt'), 'residual_sha'),
    ):
        got = sha256_file(rel)
        assert got == EXP[expkey], (rel, got, EXP[expkey])
    assert os.path.getsize(os.path.join(CELL, 'search_residual_chunks.txt')) == 0

    # 5. Package verifier saved log markers + manifest verification.
    vlog = os.path.join(PKG, 'logs', 'VERIFY_saved_only.out')
    assert sha256_file(vlog) == EXP['verify_log_sha'], sha256_file(vlog)
    txt = open(vlog).read()
    for needle in (
        'AUDIT search completed_chunks=929/929 rows=30425 nodes=4296202453 leaves=0 valid=0 found=0 residual_chunks=0 residual_rows=0',
        'AUDIT search COMPLETE canonical_sha256=' + EXP['canonical_sha'] + ' log_sha256=' + EXP['log_sha'],
        'Q5_L38_AUDIT_PASSED SEARCH_COMPLETE',
        'D5_Q5_L38_VERIFY_PASSED',
    ):
        assert needle in txt, needle
    smpath = os.path.join(PKG, 'SHA256SUMS')
    nent = 0
    for line in open(smpath):
        if not line.strip():
            continue
        h, rel = line.rstrip('\n').split('  ', 1)
        p = os.path.join(PKG, rel)
        assert os.path.isfile(p), ('manifest missing', rel)
        assert sha256_file(p) == h, ('manifest mismatch', rel)
        nent += 1
    assert nent == EXP['package_manifest_entries'], nent

    print('D5_38_COMPLETION_VERIFIED chunks=929/929 rows=30425 nodes=4296202453 leaves=0 valid=0 found=0')
    print('D5_38_OUR_RANGE chunks=385 rows=9625 nodes=882693088')
    print('D5_38_HASHES width_feasible=' + EXP['input_sha'])
    print('D5_38_HASHES canonical=' + EXP['canonical_sha'])
    print('D5_38_HASHES log=' + EXP['log_sha'])
    print('D5_38_HASHES chunk_stats=' + EXP['chunk_stats_sha'])
    print('D5_38_HASHES partial_stats=' + EXP['partial_stats_sha'])
    print('D5_38_HASHES residual=' + EXP['residual_sha'])
    print('D5_38_HASHES verify_log=' + EXP['verify_log_sha'])
    print('D5_38_HASHES package_manifest_entries=%d manifest_current_sha256=%s' % (EXP['package_manifest_entries'], sha256_file(smpath)))
    print('D5_38_COMPLETION_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())

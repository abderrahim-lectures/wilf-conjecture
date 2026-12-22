#!/usr/bin/env python3
"""Independent audit of the D1 (q=4, |L|=30) exclusion package
research/topheavy-beyond-6/d1_q4_L30.

Checks:
  * the 341-row width-feasible input equals the independently audited m2 list
    byte-for-byte (SHA-256 4509ae7b...);
  * all copied certificate/list data equal their m2 originals;
  * SHA256SUMS manifest;
  * fresh compilation of src/search_q4.cpp and exact rerun over the 341 rows
    reproduces the canonical search log SHA-256 8780a95e... with
    9,768,260 nodes and leaves=valid=found=0;
  * shard logs concatenate to the canonical log and sum to the same totals;
  * positive controls (6,948 exhaustive m=5..10, 500 random m=11..40) rerun
    in modes 0 and 1: all rows have valid>0, valid/found agree row-by-row,
    totals match the saved logs exactly.
Exact Python integer/C++ integer arithmetic only.
"""
import hashlib, json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
PKG = os.path.dirname(HERE)
BUILD = os.path.join(PKG, 'build'); LOGS = os.path.join(PKG, 'logs')
D1 = os.path.join(ROOT, 'research/topheavy-beyond-6/d1_q4_L30')
M2 = os.path.join(ROOT, '.ultramath/smxy17cya/m2')

def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def decomp_sha_gz(p):
    import gzip
    h = hashlib.sha256()
    with gzip.open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def run(cmd, timeout=240):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f'command failed {cmd}: {r.stderr[-800:]}')
    return r.stdout

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')
DONE_RE = re.compile(r'DONE q=(\d+) mode=(\d+) rows=(\d+) (?:start=(\d+) end=(\d+) )?nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

def parse_search(txt):
    rows = []; done = None
    for ln in txt.splitlines():
        m = ROW_RE.match(ln.strip())
        if m:
            i, nodes, leaves, valid, found = map(int, m.groups())
            rows.append((i, nodes, leaves, valid, found))
        m = DONE_RE.match(ln.strip())
        if m:
            g = m.groups()
            done = dict(q=int(g[0]), mode=int(g[1]), rows=int(g[2]),
                        nodes=int(g[5]), leaves=int(g[6]), valid=int(g[7]), found=int(g[8]))
    return rows, done

def main():
    t0 = time.time()
    print('=== D8 audit: D1 (q=4 |L|=30) exclusion package ===', flush=True)
    # manifest
    r = subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'], cwd=D1, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    print('[1] D1 SHA256SUMS manifest OK', flush=True)
    # copied data equality with m2 originals
    pairs = [
        ('data/q4_L30_lp_surv.txt', 'data/q4_L30_lp_surv.txt', False),
        ('data/q4_L30_sharp_feasible.txt', 'data/q4_L30_sharp_feasible.txt', False),
        ('data/q4_L30_width_feasible.txt', 'data/q4_L30_width_feasible.txt', False),
    ]
    # Note: d1 stores q4_L30_lp_surv.txt etc copied from m2/cells or data; identify source paths
    d1_map = {
        'data/q4_L30_lp_surv.txt': os.path.join(M2, 'cells/q4_L30/sigs_q4_L30_lp_surv.txt'),
        'data/q4_L30_sharp_feasible.txt': os.path.join(M2, 'data/q4_L30_sharp_feasible.txt'),
        'data/q4_L30_width_feasible.txt': os.path.join(M2, 'data/q4_L30_width_feasible.txt'),
    }
    for rel, orig in d1_map.items():
        assert sha_file(os.path.join(D1, rel)) == sha_file(orig), rel
    assert decomp_sha_gz(os.path.join(D1, 'data/q4_L30_sigs.txt.gz')) == 'db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1'
    print('[2] D1 341-row width list and copied lists equal m2 originals', flush=True)

    # compile fresh search_q4
    src = os.path.join(D1, 'src/search_q4.cpp')
    binp = os.path.join(BUILD, 'search_q4_d1')
    r = subprocess.run(['g++','-O3','-std=c++17','-o',binp,src], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    # rerun 341-row search
    wf = os.path.join(D1, 'data/q4_L30_width_feasible.txt')
    out = run([binp, '4', '1', '0', '341', wf], timeout=120)
    rows, done = parse_search(out)
    assert len(rows) == 341 and done['rows'] == 341
    assert done['nodes'] == 9768260 and done['leaves'] == 0 and done['valid'] == 0 and done['found'] == 0
    # canonical log: ROW lines + normalized DONE
    rowlines = []
    for ln in out.splitlines():
        if ln.startswith('ROW '):
            rowlines.append(ln)
    canon = ''.join(l + '\n' for l in rowlines) + \
        f"DONE q=4 mode=1 rows=341 nodes={done['nodes']} leaves={done['leaves']} valid={done['valid']} found={done['found']}\n"
    saved = open(os.path.join(D1, 'results/search_canonical.log')).read()
    assert canon == saved, 'canonical search log differs'
    assert sha_file(os.path.join(D1, 'results/search_canonical.log')) == '8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f'
    # shard logs
    summary = json.load(open(os.path.join(D1, 'results/search_summary.json')))
    tot_nodes = 0
    shard_rows = []
    for sh in summary['shards']:
        sp = os.path.join(D1, 'results/search_shards', sh['file'])
        txt = open(sp).read()
        assert sha_file(sp) == sh['sha256']
        srows, sdone = parse_search(txt)
        assert len(srows) == sh['end'] - sh['start']
        assert sdone['nodes'] == sh['nodes'] and sdone['leaves'] == 0 and sdone['valid'] == 0 and sdone['found'] == 0
        tot_nodes += sdone['nodes']
        for i, nodes, leaves, valid, found in srows:
            assert sh['start'] <= i < sh['end']
            shard_rows.append((i, nodes, leaves, valid, found))
    assert tot_nodes == 9768260
    assert shard_rows == rows, 'shard rows do not concatenate to canonical rows'
    print('[3] fresh search_q4 reproduces 341 rows / 9,768,260 nodes / canonical SHA; '
          '9 shards sum exactly', flush=True)

    # positive controls rerun
    ctrl_sets = [
        ('data/q4_controls_exhaustive_m5_m10.txt', 6948, 1665616, 737921, 1443341, 435707, 69649),
        ('data/q4_controls_random_m11_40.txt', 500, 6258344, 132028, 6209839, 40638, 7981),
    ]
    for rel, nrows, m0n, m0l, m1n, m1l, m0valid in ctrl_sets:
        fp = os.path.join(D1, rel)
        out0 = run([binp, '4', '0', '0', str(nrows), fp], timeout=180)
        out1 = run([binp, '4', '1', '0', str(nrows), fp], timeout=180)
        r0, d0 = parse_search(out0); r1, d1 = parse_search(out1)
        assert len(r0) == len(r1) == nrows
        assert d0['nodes'] == m0n and d0['leaves'] == m0l and d0['valid'] == m0valid and d0['found'] == 0
        assert d1['nodes'] == m1n and d1['leaves'] == m1l and d1['valid'] == m0valid and d1['found'] == 0
        # every row valid>0 and valid/found equal row-by-row
        npos = 0
        for a, b in zip(r0, r1):
            assert a[0] == b[0]
            assert a[3] > 0
            assert a[3] == b[3] and a[4] == b[4] == 0
            npos += 1
        assert npos == nrows
        print(f'[4] control {os.path.basename(rel)}: rows={nrows} all valid>0; '
              f'mode0 nodes={d0["nodes"]} valid={d0["valid"]}; '
              f'mode1 nodes={d1["nodes"]} valid={d1["valid"]} row_equal', flush=True)
    print(f'D8_D1_RESULT_AUDIT_PASSED time={time.time()-t0:.1f}s', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())

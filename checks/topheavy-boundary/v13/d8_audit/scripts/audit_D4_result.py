#!/usr/bin/env python3
"""Independent audit of the D4 (q=7, |L|=40) exclusion package
research/topheavy-beyond-6/D4.

Checks:
  * D4 SHA256SUMS manifest and source-copy hashes against accepted m7/m1 sources;
  * fresh compilation of enum_m7/indep_enum_fast/verify_rows/search_pruned;
  * both fresh enumerators reproduce list/sigs_q7_L40.txt byte-for-byte
    (4,646,097 rows, SHA-256 2362bd02...);
  * verify_rows accepts every row (VERIFY_ROWS PASS q=7 rows=4646097);
  * independent aggregation of all 93 shard logs (rows/nodes totals,
    leaves=valid=found=0) matches search_shards_summary.json;
  * fresh rerun of shard s000 (first 50,000 rows) reproduces its exact
    27,638,931 node count;
  * live pruned-vs-unpruned control on the first 200 rows of the q=7
    m<=15 control set.
Exact integer arithmetic only.
"""
import hashlib, json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
BUILD = os.path.join(PKG, 'build'); LOGS = os.path.join(PKG, 'logs')
D4 = os.path.join(ROOT, 'research/topheavy-beyond-6/D4')

def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def run(cmd, env=None, timeout=180):
    e = os.environ.copy()
    if env: e.update(env)
    r = subprocess.run(cmd, capture_output=True, text=True, env=e, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f'command failed {cmd}: {r.stderr[-800:]}')
    return r.stdout

def compile_cpp(src, out, flags):
    r = subprocess.run(['g++', *flags, '-o', out, src], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr

DONE_RE = re.compile(r'DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)')
ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)')
ROW_UNPRUNED_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)')

def parse_done(txt):
    ms = DONE_RE.findall(txt)
    assert len(ms) == 1, txt[-300:]
    q, rows, nodes, leaves, valid, found = map(int, ms[0])
    return dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found)

def main():
    t0 = time.time()
    print('=== D8 audit: D4 (q=7 |L|=40) exclusion package ===', flush=True)
    r = subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'], cwd=D4,
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    print('[1] D4 SHA256SUMS manifest OK', flush=True)

    # source hashes against accepted m7/m1 files
    src_hashes = {
        'enum_m7.cpp': sha_file(os.path.join(ROOT, '.ultramath/smxy17cya/m7/enum_m7.cpp')),
        'indep_enum_m7.cpp': sha_file(os.path.join(ROOT, '.ultramath/smxy17cya/m7/indep_enum_m7.cpp')),
        'indep_enum_fast.cpp': sha_file(os.path.join(ROOT, '.ultramath/smxy17cya/m7/indep_enum_fast.cpp')),
        'verify_rows.cpp': sha_file(os.path.join(ROOT, '.ultramath/smxy17cya/m7/verify_rows.cpp')),
        'indep_search_unpruned.cpp': sha_file(os.path.join(ROOT, '.ultramath/smxy17cya/m7/indep_search.cpp')),
        'search_v7_m1_original.cpp': sha_file(os.path.join(ROOT, '.ultramath/smxy17cya/m1/scripts/search_v7.cpp')),
    }
    for fn, h in src_hashes.items():
        assert sha_file(os.path.join(D4, 'src', fn)) == h, fn
    print('[2] D4 copies of enum/verify/search sources equal accepted m7/m1 sources', flush=True)

    # fresh compiles
    bdir = BUILD
    compile_cpp(os.path.join(D4, 'src/enum_m7.cpp'), os.path.join(bdir, 'd4_enum_m7'),
                ['-O3','-march=native','-std=c++17'])
    compile_cpp(os.path.join(D4, 'src/indep_enum_fast.cpp'), os.path.join(bdir, 'd4_indep_enum_fast'),
                ['-O3','-march=native','-std=c++17'])
    compile_cpp(os.path.join(D4, 'src/verify_rows.cpp'), os.path.join(bdir, 'd4_verify_rows'),
                ['-O3','-march=native','-std=c++17'])
    compile_cpp(os.path.join(D4, 'src/search_pruned.cpp'), os.path.join(bdir, 'd4_search_pruned'),
                ['-O3','-march=native','-fopenmp','-std=c++17'])
    compile_cpp(os.path.join(D4, 'src/indep_search_unpruned.cpp'), os.path.join(bdir, 'd4_unpruned'),
                ['-O3','-march=native','-fopenmp','-std=c++17'])

    canon = os.path.join(D4, 'list/sigs_q7_L40.txt')
    exp_sha = '2362bd02d8c8d763c0776e3bee3b0161cad3b36c3a42564fb28b92e8f783b27a'
    assert sha_file(canon) == exp_sha
    tmp1 = os.path.join(bdir, 'tmp_d4_enum.txt')
    tmp2 = os.path.join(bdir, 'tmp_d4_indep.txt')
    run([os.path.join(bdir, 'd4_enum_m7'), '7', '40', tmp1], timeout=180)
    assert sha_file(tmp1) == exp_sha
    run([os.path.join(bdir, 'd4_indep_enum_fast'), '7', '40', tmp2], timeout=180)
    assert sha_file(tmp2) == exp_sha
    print('[3] fresh enum_m7 and indep_enum_fast reproduce 4,646,097-row list '
          'byte-identically (SHA 2362bd02...)', flush=True)
    vout = run([os.path.join(bdir, 'd4_verify_rows'), '7', canon], timeout=180).strip()
    assert vout == 'VERIFY_ROWS PASS q=7 rows=4646097', vout
    print('[4] fresh verify_rows accepts all 4,646,097 rows', flush=True)

    # aggregate shard logs independently
    summ = json.load(open(os.path.join(D4, 'logs/search_shards_summary.json')))
    per = {x['shard']: x for x in summ['per_shard']}
    assert len(per) == 93
    rows_tot = nodes_tot = 0
    for i in range(93):
        name = f's{i:03d}'
        exp_rows = 50000 if i < 92 else 46097
        txt = open(os.path.join(D4, 'logs/shards', f'search_s{i:03d}.out')).read()
        d = parse_done(txt)
        assert d['q'] == 7 and d['rows'] == exp_rows
        assert d['leaves'] == 0 and d['valid'] == 0 and d['found'] == 0
        ps = per[name]
        assert ps['rows'] == exp_rows and ps['nodes'] == d['nodes']
        assert ps['leaves'] == ps['valid'] == ps['found'] == 0
        rows_tot += d['rows']; nodes_tot += d['nodes']
    assert rows_tot == 4646097 and nodes_tot == 1826743748
    print('[5] 93 shard logs aggregate exactly: rows=4,646,097 nodes=1,826,743,748 '
          'leaves=valid=found=0', flush=True)

    # fresh rerun of shard s000 (first 50,000 canonical rows)
    shard = os.path.join(bdir, 'd4_shard_s000.txt')
    with open(canon) as fi, open(shard, 'w') as fo:
        for i, ln in enumerate(fi):
            if i >= 50000: break
            fo.write(ln)
    out = run([os.path.join(bdir, 'd4_search_pruned'), '7', shard],
              env={'OMP_NUM_THREADS':'2'}, timeout=180)
    d = parse_done(out)
    assert d['rows'] == 50000 and d['nodes'] == 27638931 and d['leaves'] == 0 and d['valid'] == 0 and d['found'] == 0, d
    print(f'[6] fresh rerun of shard s000: rows=50000 nodes={d["nodes"]} '
          f'(saved 27,638,931) leaves=0 valid=0 found=0 MATCH', flush=True)

    # live control subset: first 200 rows of q7 m<=15 controls, pruned vs unpruned
    ctrl = os.path.join(D4, 'controls/controls_q7_mle15.txt')
    sub = os.path.join(bdir, 'd4_ctrl200.txt')
    with open(ctrl) as fi, open(sub, 'w') as fo:
        for i, ln in enumerate(fi):
            if i >= 200: break
            fo.write(ln)
    outu = run([os.path.join(bdir, 'd4_unpruned'), '7', sub], env={'OMP_NUM_THREADS':'1'}, timeout=180)
    outp = run([os.path.join(bdir, 'd4_search_pruned'), '7', sub], env={'OMP_NUM_THREADS':'1'}, timeout=180)
    du = parse_done(outu); dp = parse_done(outp)
    assert du['rows'] == dp['rows'] == 200
    assert du['valid'] == dp['valid'] and du['found'] == dp['found'] == 0
    # row-by-row valid/found for pruned rows (unpruned prints only valid rows)
    ru = {}
    for ln in outu.splitlines():
        m = ROW_UNPRUNED_RE.match(ln.strip())
        if m:
            i, mm, rho, nodes, leaves, valid, found = map(int, m.groups())
            ru[i] = (valid, found)
    for ln in outp.splitlines():
        m = ROW_RE.match(ln.strip())
        if m:
            i, nodes, leaves, valid, found = map(int, m.groups())
            if valid or found:
                assert i in ru and ru[i] == (valid, found)
    print(f'[7] live 200-row q7 control: unpruned valid={du["valid"]} '
          f'pruned valid={dp["valid"]} found=0 row-equal', flush=True)
    print(f'D8_D4_RESULT_AUDIT_PASSED time={time.time()-t0:.1f}s', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())

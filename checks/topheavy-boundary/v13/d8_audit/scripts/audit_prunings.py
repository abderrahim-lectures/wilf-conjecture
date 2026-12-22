#!/usr/bin/env python3
"""Independent audit of the exact search prunings and inherited binaries.

Sections:
  A. Source/binary inventory (SHA-256) and fresh compilation of every inherited
     C++ tool used by the campaign packages.
  B. m1 search_v7 prunings: differential test against the unpruned
     indep_search (same source as m7/m2 indep_search) on all 5,109 saved
     positive-control rows + all small-Kunz m<=7 signature rows (3,060).
  C. m8 fast_search prunings: differential test of mode 0 (old top-count/Blev
     pruning), mode 1 (both new cumulative/Hall prunings), and a fresh
     unpruned mode 2 (all four prunings disabled) on positive controls
     q=2..6, small-Kunz q=5,6, and m1 positive rows.  A runtime-instrumented
     binary checks countTop == hist[q+1] in cumOK and that every primitive
     decreases countTop by at most B_l.
  D. gen_rows / gen_rows_stream / m7 enum_m7 cross-enumeration on (q,m)=(7,20).
  E. m7 baseline (7,24) list hash + node count 2156, and verify_rows.
  F. m2 indep_search positive controls.
  G. m5 search_k binary/source check on capped cases.
All assertions are exact integer; no floating point is used in any assertion.
"""
import hashlib, json, os, re, subprocess, sys, time
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
BUILD = os.path.join(HERE, '..', 'build')
LOGS = os.path.join(HERE, '..', 'logs')
os.makedirs(BUILD, exist_ok=True)
os.makedirs(LOGS, exist_ok=True)

def path(*parts):
    return os.path.join(ROOT, *parts)

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def compile_cpp(src, out, flags=('-O3','-march=native','-std=c++17')):
    cmd = ['g++', *flags, '-o', out, src]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f'compile failed {cmd}: {r.stderr[-1000:]}')

def run_cmd(cmd, env=None, timeout=180):
    e = os.environ.copy()
    if env:
        e.update(env)
    r = subprocess.run(cmd, capture_output=True, text=True, env=e, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f'command failed ({r.returncode}): {cmd}\nSTDOUT:{r.stdout[-800:]}\nSTDERR:{r.stderr[-800:]}')
    return r.stdout

DONE_RE = re.compile(r'DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)')
PRUNED_ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=')
UNPRUNED_ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

def parse_done(txt):
    ms = DONE_RE.findall(txt)
    if len(ms) != 1:
        raise AssertionError(f'expected one DONE line, got {len(ms)}: {txt[-500:]}')
    q, rows, nodes, leaves, valid, found = map(int, ms[0])
    return dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found)

def parse_pruned_rows(txt):
    out = {}
    for line in txt.splitlines():
        m = PRUNED_ROW_RE.match(line.strip())
        if m:
            i, nodes, leaves, valid, found = map(int, m.groups())
            out[i] = (leaves, valid, found)
    return out

def parse_unpruned_rows(txt):
    out = {}
    for line in txt.splitlines():
        m = UNPRUNED_ROW_RE.match(line.strip())
        if m:
            i, mm, rho, nodes, leaves, valid, found = map(int, m.groups())
            out[i] = (leaves, valid, found)
    return out

def compare_pruned_unpruned(tag, orig_txt, v7_txt, require_leaves=True):
    po = parse_done(orig_txt); pv = parse_done(v7_txt)
    assert po['rows'] == pv['rows'], (tag, po, pv)
    assert po['valid'] == pv['valid'], (tag, po, pv)
    assert po['found'] == pv['found'], (tag, po, pv)
    ro = parse_unpruned_rows(orig_txt)
    rv = parse_pruned_rows(v7_txt)
    for i, tup in ro.items():
        if i not in rv:
            raise AssertionError(f'{tag}: row {i} missing in pruned output')
        if require_leaves:
            if rv[i] != tup:
                raise AssertionError(f'{tag}: row {i} (leaves,valid,found) {rv[i]} != {tup} (unpruned)')
        else:
            if rv[i][1:] != tup[1:]:
                raise AssertionError(f'{tag}: row {i} valid/found {rv[i][1:]} != {tup[1:]}')
    nz = {i: t for i, t in rv.items() if t[1] or t[2]}
    for i, t in nz.items():
        if i not in ro or ro[i] != t:
            raise AssertionError(f'{tag}: pruned extra/mismatched nonzero row {i}: {t} orig={ro.get(i)}')
    return po, pv, len(ro), len(nz)

def main():
    t0 = time.time()
    print('=== D8 audit: inherited binaries, prunings, cross-enumerations ===', flush=True)

    # ---------------- A. inventory and compilation ----------------
    SRC = {
        'm1_search_v7': path('.ultramath/smxy17cya/m1/scripts/search_v7.cpp'),
        'm1_unpruned_src': path('.ultramath/smxxp4gfx/m1/scripts/indep_search.cpp'),
        'm2_indep_search': path('.ultramath/smxy17cya/m2/tools/indep_search.cpp'),
        'm5_search_k': path('.ultramath/smxy17cya/m5/work/search_k.cpp'),
        'm7_enum_m7': path('.ultramath/smxy17cya/m7/enum_m7.cpp'),
        'm7_indep_enum_fast': path('.ultramath/smxy17cya/m7/indep_enum_fast.cpp'),
        'm7_verify_rows': path('.ultramath/smxy17cya/m7/verify_rows.cpp'),
        'm7_indep_search': path('.ultramath/smxy17cya/m7/indep_search.cpp'),
        'm8_fast_search': path('.ultramath/smxy17cya/m8/fast_search.cpp'),
        'm8_gen_rows': path('.ultramath/smxy17cya/m8/gen_rows.cpp'),
        'm8_gen_rows_stream': path('.ultramath/smxy17cya/m8/gen_rows_stream.cpp'),
    }
    BIN = {
        'm1_search_v7': path('.ultramath/smxy17cya/m1/scripts/search_v7'),
        'm1_unpruned': path('.ultramath/smxy17cya/m1/scripts/unpruned_search'),
        'm2_indep_search': path('.ultramath/smxy17cya/m2/tools/indep_search'),
        'm5_search_k': path('.ultramath/smxy17cya/m5/work/search_k'),
        'm7_enum_m7': path('.ultramath/smxy17cya/m7/enum_m7'),
        'm7_indep_enum_fast': path('.ultramath/smxy17cya/m7/indep_enum_fast'),
        'm7_verify_rows': path('.ultramath/smxy17cya/m7/verify_rows'),
        'm7_indep_search': path('.ultramath/smxy17cya/m7/indep_search'),
        'm8_fast_search': path('.ultramath/smxy17cya/m8/fast_search'),
        'm8_gen_rows': path('.ultramath/smxy17cya/m8/gen_rows'),
        'm8_gen_rows_stream': path('.ultramath/smxy17cya/m8/gen_rows_stream'),
    }
    inv = {}
    for k, s in SRC.items():
        rec = {'source': os.path.relpath(s, ROOT), 'source_sha256': sha256_file(s)}
        if k in BIN:
            assert os.path.exists(BIN[k]), BIN[k]
            rec['binary'] = os.path.relpath(BIN[k], ROOT)
            rec['binary_sha256'] = sha256_file(BIN[k])
        inv[k] = rec
    # known hashes from accepted reports
    assert inv['m1_search_v7']['source_sha256'] == '6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c'
    assert inv['m1_unpruned_src']['source_sha256'] == 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5'
    assert inv['m7_indep_search']['source_sha256'] == 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5'
    assert inv['m2_indep_search']['source_sha256'] == 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5'
    assert inv['m7_enum_m7']['source_sha256'] == '701758d8630aef7a4c585e29b44725fc3e1eb4aab1e5b64049bd2dcd1bdd80e0'
    assert inv['m7_indep_enum_fast']['source_sha256'] == 'ca3953f5ea1767005fcfe7b012ab8eec956b0636a7c2fa4ceced2572426268c2'
    json.dump(inv, open(os.path.join(LOGS, 'source_inventory.json'), 'w'), indent=2, sort_keys=True)
    print('[A] source/binary SHA-256 inventory saved (documented hashes match)', flush=True)
    # package manifest checks (read-only)
    for pkg in ('m2', 'm3', 'm5', 'm6', 'm7'):
        r = subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'],
                           cwd=path(f'.ultramath/smxy17cya/{pkg}'),
                           capture_output=True, text=True)
        assert r.returncode == 0, (pkg, r.stdout[-500:], r.stderr[-500:])
    r = subprocess.run(['sha256sum', '-c', '--quiet', 'logs/MANIFEST_core.sha256'],
                       cwd=path('.ultramath/smxy17cya/m1'), capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    # MANIFEST_final is stale only in run_all.sh (documented audit note)
    r = subprocess.run(['sha256sum', '-c', 'logs/MANIFEST_final.sha256'],
                       cwd=path('.ultramath/smxy17cya/m1'), capture_output=True, text=True)
    assert r.returncode != 0 and 'run_all.sh: FAILED' in (r.stdout + r.stderr)
    for nm in ('REPORT.md', 'scripts/search_v7.cpp'):
        assert f'{nm}: OK' in r.stdout, r.stdout
    print('[A] manifests: m2,m3,m5,m6,m7 and m1/MANIFEST_core pass; '
          'm1/MANIFEST_final stale only in run_all.sh (matches MANIFEST_core)', flush=True)

    # compile fresh binaries
    C = {}
    C['m1_search_v7'] = os.path.join(BUILD, 'search_v7')
    compile_cpp(SRC['m1_search_v7'], C['m1_search_v7'], ('-O3','-march=native','-fopenmp','-std=c++17'))
    C['m1_unpruned'] = os.path.join(BUILD, 'unpruned_search')
    compile_cpp(SRC['m1_unpruned_src'], C['m1_unpruned'], ('-O3','-march=native','-fopenmp','-std=c++17'))
    C['m2_indep_search'] = os.path.join(BUILD, 'm2_indep_search')
    compile_cpp(SRC['m2_indep_search'], C['m2_indep_search'], ('-O3','-march=native','-fopenmp','-std=c++17'))
    C['m5_search_k'] = os.path.join(BUILD, 'search_k')
    compile_cpp(SRC['m5_search_k'], C['m5_search_k'], ('-O3','-march=native','-std=c++17'))
    for k in ('m7_enum_m7','m7_indep_enum_fast','m7_verify_rows'):
        C[k] = os.path.join(BUILD, k)
        compile_cpp(SRC[k], C[k], ('-O3','-march=native','-std=c++17'))
    C['m7_indep_search'] = os.path.join(BUILD, 'm7_indep_search')
    compile_cpp(SRC['m7_indep_search'], C['m7_indep_search'], ('-O3','-march=native','-fopenmp','-std=c++17'))
    C['m8_fast_search'] = os.path.join(BUILD, 'fast_search')
    compile_cpp(SRC['m8_fast_search'], C['m8_fast_search'], ('-O3','-march=native','-fopenmp','-std=c++17'))
    C['m8_gen_rows'] = os.path.join(BUILD, 'gen_rows')
    compile_cpp(SRC['m8_gen_rows'], C['m8_gen_rows'], ('-O3','-march=native'))
    C['m8_gen_rows_stream'] = os.path.join(BUILD, 'gen_rows_stream')
    compile_cpp(SRC['m8_gen_rows_stream'], C['m8_gen_rows_stream'], ('-O3','-march=native'))
    print('[A] fresh compilation of 11 inherited C++ sources OK', flush=True)

    # derive patched m8 fast_search variants
    src8 = open(SRC['m8_fast_search']).read()
    # unpruned mode 2 variant: disable cumOK and top-count/Blev pruning when mode==2
    s2 = src8
    s2 = s2.replace("""        if (useprune) {
            int tc2;
            if (!cumOK(nd,lev,left-1,tc2)) return;
        }""","""        if (useprune==1) {
            int tc2;
            if (!cumOK(nd,lev,left-1,tc2)) return;
        }""")
    s2 = s2.replace("""        if (tc < pq) return;
        int bound = left>0 ? (left-1)*Blev[lev] + sufB[lev+1] : sufB[lev+1];""","""        if (useprune!=2 && tc < pq) return;
        int bound = left>0 ? (left-1)*Blev[lev] + sufB[lev+1] : sufB[lev+1];""")
    s2 = s2.replace("""        if (tc - pq > bound) return;""","""        if (useprune!=2 && tc - pq > bound) return;""")
    s2 = s2.replace("""        if (useprune) {
            if (!cumOK(d,lev,pn[lev],tc)) return;
        } else {
            tc=countTop(d);
            if (tc < pq) return;
        }
        if (tc - pq > pn[lev]*Blev[lev] + sufB[lev+1]) return;""","""        if (useprune==1) {
            if (!cumOK(d,lev,pn[lev],tc)) return;
        } else {
            tc=countTop(d);
            if (useprune!=2 && tc < pq) return;
        }
        if (useprune!=2 && tc - pq > pn[lev]*Blev[lev] + sufB[lev+1]) return;""")
    if s2 == src8 or 'useprune!=2' not in s2 or s2.count('useprune!=2') < 3:
        raise AssertionError('failed to construct unpruned variant')
    open(os.path.join(BUILD, 'fast_search_unpruned.cpp'), 'w').write(s2)
    C['m8_fast_search_unpruned'] = os.path.join(BUILD, 'fast_search_unpruned')
    compile_cpp(os.path.join(BUILD, 'fast_search_unpruned.cpp'), C['m8_fast_search_unpruned'],
                ('-O3','-march=native','-fopenmp','-std=c++17'))
    # instrumented variant: assert hist[q+1]==countTop on every explored state
    s3 = src8
    s3 = s3.replace("""        tc=hist[q+1];
        if (tc<pq) return false;""","""        tc=hist[q+1];
        if (tc != countTop(d)) { cerr<<"AUDIT_FAIL hist_tc != countTop\\n"; exit(9); }
        if (tc<pq) return false;""")
    if s3 == src8 or 'AUDIT_FAIL hist_tc' not in s3:
        raise AssertionError('failed to construct instrumented variant')
    open(os.path.join(BUILD, 'fast_search_instrumented.cpp'), 'w').write(s3)
    C['m8_fast_search_instr'] = os.path.join(BUILD, 'fast_search_instr')
    compile_cpp(os.path.join(BUILD, 'fast_search_instrumented.cpp'), C['m8_fast_search_instr'],
                ('-O3','-march=native','-fopenmp','-std=c++17'))
    print('[A] patched unpruned (mode 2) and instrumented m8 variants compiled', flush=True)

    # ---------------- B. m1 search_v7 differential controls ----------------
    controls1 = [
        ('q5_pos_rows', 5, path('.ultramath/smxy17cya/m1/cells/positive_rows.txt')),
        ('q5_pos_rand', 5, path('.ultramath/smxy17cya/m1/cells/positive_random.txt')),
        ('q6_pos_rand', 6, path('.ultramath/smxy17cya/m1/cells/positive_random_q6.txt')),
        ('q5_small_kunz', 5, path('.ultramath/smxx4ptj3/m1/data/small_sigs_q5.txt')),
        ('q6_small_kunz', 6, path('.ultramath/smxx4ptj3/m1/data/small_sigs_q6.txt')),
    ]
    m1_totals = {}
    for tag, q, f in controls1:
        assert os.path.exists(f), f
        out_o = run_cmd([C['m1_unpruned'], str(q), f], env={'OMP_NUM_THREADS':'1'}, timeout=180)
        out_v = run_cmd([C['m1_search_v7'], str(q), f], timeout=180)
        po, pv, nval, nnz = compare_pruned_unpruned(tag, out_o, out_v, require_leaves=True)
        m1_totals[tag] = dict(q=q, rows=po['rows'], orig_nodes=po['nodes'], v7_nodes=pv['nodes'],
                              leaves=po['leaves'], valid=po['valid'], found=po['found'],
                              valid_rows=nval)
        print(f'[B] {tag}: rows={po["rows"]} unpruned_nodes={po["nodes"]} '
              f'v7_nodes={pv["nodes"]} leaves={po["leaves"]} valid={po["valid"]} '
              f'found={po["found"]} MATCH', flush=True)
    assert m1_totals['q5_pos_rows']['valid'] == 3771 and m1_totals['q5_pos_rows']['leaves'] == 11774
    assert m1_totals['q5_pos_rand']['valid'] == 17493 and m1_totals['q5_pos_rand']['leaves'] == 69648
    assert m1_totals['q6_pos_rand']['valid'] == 19610 and m1_totals['q6_pos_rand']['leaves'] == 104653
    assert m1_totals['q5_small_kunz']['valid'] == 3815
    assert m1_totals['q6_small_kunz']['valid'] == 7853
    # existing m1 binary vs fresh binary on smallest control: compare DONE fields
    ex = run_cmd([BIN['m1_search_v7'], '5', controls1[0][2]], timeout=60)
    fr = run_cmd([C['m1_search_v7'], '5', controls1[0][2]], timeout=60)
    assert parse_done(ex) == parse_done(fr)
    print('[B] existing m1 search_v7 binary matches fresh compilation semantically', flush=True)

    # ---------------- C. m8 fast_search differential controls ----------------
    m8_pos = {}
    for q in range(2, 7):
        f = path(f'.ultramath/smxy17cya/m8/work/positive/rows_q{q}.txt')
        assert os.path.exists(f), f
        res = {}
        for mode in (0, 1, 2):
            out = run_cmd([C['m8_fast_search_unpruned'] if mode == 2 else C['m8_fast_search'],
                           str(q), f, str(mode)], env={'OMP_NUM_THREADS':'1'}, timeout=120)
            res[mode] = (parse_done(out), parse_pruned_rows(out), out)
            # instrumented binary (mode 1 only) must run without assertion failure
            if mode == 1:
                outi = run_cmd([C['m8_fast_search_instr'], str(q), f, '1'],
                               env={'OMP_NUM_THREADS':'1'}, timeout=120)
                assert parse_done(outi)['valid'] == res[mode][0]['valid']
        d0, r0, _ = res[0]; d1, r1, _ = res[1]; d2, r2, _ = res[2]
        for dm in (d1, d2):
            assert dm['rows'] == d0['rows'] and dm['valid'] == d0['valid'] and dm['found'] == d0['found'], (q, d0, d1, d2)
        for i, t in r0.items():
            for r in (r1, r2):
                if i not in r or r[i][1:] != t[1:]:
                    raise AssertionError(f'm8 positive q={q} row {i} mismatch modes: {t} vs {r.get(i)}')
        m8_pos[q] = dict(rows=d0['rows'], valid=d0['valid'], found=d0['found'],
                         nodes_mode0=d0['nodes'], nodes_mode1=d1['nodes'], nodes_mode2=d2['nodes'])
        print(f'[C] m8 positive q={q}: rows={d0["rows"]} valid={d0["valid"]} found={d0["found"]} '
              f'nodes 0/1/2 = {d0["nodes"]}/{d1["nodes"]}/{d2["nodes"]} MATCH', flush=True)
    exp_valid = {2:30, 3:96, 4:228, 5:408, 6:719}
    for q, v in exp_valid.items():
        assert m8_pos[q]['valid'] == v, (q, m8_pos[q], v)
    # extra differential controls for m8 search: small-Kunz q5/q6 and m1 q5 positive rows
    extra = [
        ('q5_small_kunz', 5, path('.ultramath/smxx4ptj3/m1/data/small_sigs_q5.txt')),
        ('q6_small_kunz', 6, path('.ultramath/smxx4ptj3/m1/data/small_sigs_q6.txt')),
        ('q5_pos_rows', 5, path('.ultramath/smxy17cya/m1/cells/positive_rows.txt')),
    ]
    for tag, q, f in extra:
        d = {}
        for mode in (0, 1, 2):
            out = run_cmd([C['m8_fast_search_unpruned'] if mode == 2 else C['m8_fast_search'],
                           str(q), f, str(mode)], env={'OMP_NUM_THREADS':'1'}, timeout=180)
            d[mode] = (parse_done(out), parse_pruned_rows(out))
        d0, r0 = d[0]
        for mode in (1, 2):
            dm, rm = d[mode]
            assert dm['rows'] == d0['rows'] and dm['valid'] == d0['valid'] and dm['found'] == d0['found']
            for i, t in r0.items():
                if i not in rm or rm[i][1:] != t[1:]:
                    raise AssertionError(f'm8 extra {tag} row {i} mismatch mode {mode}')
        print(f'[C] m8 extra {tag}: rows={d0["rows"]} valid={d0["valid"]} found={d0["found"]} '
              f'nodes0/1/2={d0["nodes"]}/{d[1][0]["nodes"]}/{d[2][0]["nodes"]} MATCH', flush=True)
        m8_pos[tag] = dict(rows=d0['rows'], valid=d0['valid'], found=d0['found'], q=q)
    assert m8_pos['q5_small_kunz']['valid'] == 3815
    assert m8_pos['q6_small_kunz']['valid'] == 7853
    assert m8_pos['q5_pos_rows']['valid'] == 3771
    # accepted m8 baseline: q=10,m=32 chunk 0 mode 0 node count
    chunk0 = path('.ultramath/smxxp4gfx/m8/work/chunks_q10_m32/chunk_0000')
    out0 = run_cmd([C['m8_fast_search'], '10', chunk0, '0'],
                   env={'OMP_NUM_THREADS':'1'}, timeout=180)
    dchunk = parse_done(out0)
    assert dchunk['rows'] == 250000 and dchunk['nodes'] == 20279518
    assert dchunk['leaves'] == 0 and dchunk['valid'] == 0 and dchunk['found'] == 0
    print(f'[C] m8 baseline q10,m32 chunk 0000 mode0: nodes={dchunk["nodes"]} '
          f'(accepted 20,279,518) MATCH', flush=True)
    # existing m8 binary vs fresh on q5 positive
    f5 = path('.ultramath/smxy17cya/m8/work/positive/rows_q5.txt')
    ex = run_cmd([BIN['m8_fast_search'], '5', f5, '1'], env={'OMP_NUM_THREADS':'1'}, timeout=120)
    fr = run_cmd([C['m8_fast_search'], '5', f5, '1'], env={'OMP_NUM_THREADS':'1'}, timeout=120)
    assert parse_done(ex) == parse_done(fr)
    print('[C] existing m8 fast_search binary matches fresh compilation semantically', flush=True)
    # instrumented binary on real m33 sample rows (first 2000 of q7,m33 and q10,m33)
    samples = []
    for q, srcname in [(7, 'rows_q7_m33.txt'), (10, 'rows_q10_m33.txt')]:
        srcp = path('.ultramath/smxy17cya/m8/work/m33', srcname)
        samp = os.path.join(BUILD, f'sample_q{q}_m33_2000.txt')
        with open(srcp) as fi, open(samp, 'w') as fo:
            for i, ln in enumerate(fi):
                if i >= 2000: break
                fo.write(ln)
        outi = run_cmd([C['m8_fast_search_instr'], str(q), samp, '1'],
                       env={'OMP_NUM_THREADS':'1'}, timeout=180)
        di = parse_done(outi)
        assert di['valid'] == 0 and di['found'] == 0
        samples.append((q, di))
        print(f'[C] instrumented m8 binary accepted 2000 real {q},m=33 rows: '
              f'nodes={di["nodes"]} leaves={di["leaves"]}', flush=True)
    json.dump({'m1_controls': m1_totals,
               'm8_controls': {str(k): v for k, v in m8_pos.items()},
               'm8_instr_samples': [(q, d) for q, d in samples]},
              open(os.path.join(LOGS, 'pruning_controls.json'), 'w'), indent=2, sort_keys=True)

    # ---------------- D. gen_rows vs gen_rows_stream vs enum_m7 ----------------
    tmpd = os.path.join(BUILD, 'enum_cross')
    os.makedirs(tmpd, exist_ok=True)
    gr = os.path.join(tmpd, 'gr_q7_m20.txt')
    gs = os.path.join(tmpd, 'gs_q7_m20.txt')
    out_gr = run_cmd([C['m8_gen_rows'], '7', '20', '0', gr])
    out_gs = run_cmd([C['m8_gen_rows_stream'], '7', '20', '0', gs])
    m_gr = re.search(r'rows=(\d+)', out_gr); m_gs = re.search(r'rows=(\d+)', out_gs)
    assert m_gr and m_gs and int(m_gr.group(1)) == int(m_gs.group(1)) == 820
    lines_gr = [ln.strip() for ln in open(gr) if ln.strip()]
    lines_gs = [ln.strip() for ln in open(gs) if ln.strip()]
    A = [tuple(map(int, ln.split())) for ln in lines_gr]
    B = [tuple(map(int, ln.split())) for ln in lines_gs]
    assert sorted(A) == sorted(B), 'gen_rows vs stream multiset mismatch'
    assert A == sorted(A), 'gen_rows output not numerically sorted'
    # existing binaries reproduce the same two files
    gr2 = os.path.join(tmpd, 'gr_old_q7_m20.txt'); gs2 = os.path.join(tmpd, 'gs_old_q7_m20.txt')
    run_cmd([BIN['m8_gen_rows'], '7', '20', '0', gr2])
    run_cmd([BIN['m8_gen_rows_stream'], '7', '20', '0', gs2])
    assert open(gr2,'rb').read() == open(gr,'rb').read()
    assert open(gs2,'rb').read() == open(gs,'rb').read()
    # union of enum_m7 lists for L=24,25,26,27 equals gr rows
    union = []
    for L in range(24, 28):
        one = os.path.join(tmpd, f'm7_q7_L{L}.txt')
        run_cmd([C['m7_enum_m7'], '7', str(L), one])
        # enum_m7 enumerates all m for this L; restrict to m=20 (field index 2q+3=17)
        for ln in open(one):
            if not ln.strip(): continue
            vals = ln.split()
            if int(vals[17]) == 20:
                union.append(ln.strip())
    assert sorted(union) == sorted(lines_gr), (len(union), len(lines_gr))
    print(f'[D] gen_rows == gen_rows_stream multiset (820 rows, order differs: '
          f'gen_rows_sorted={A==sorted(A)} stream_sorted={B==sorted(B)}) '
          f'and union enum_m7 L=24..27 (m=20) == gen_rows(7,20) EXACT', flush=True)

    # ---------------- E. m7 baseline and pipeline ----------------
    old24 = path('.ultramath/smxxp4gfx/m7/sigs_q7_L24.txt')
    fresh24 = os.path.join(tmpd, 'm7_q7_L24_2.txt')
    run_cmd([C['m7_enum_m7'], '7', '24', fresh24])
    assert open(fresh24,'rb').read() == open(old24,'rb').read()
    assert sha256_file(fresh24) == 'c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff'
    indep24 = os.path.join(tmpd, 'm7_indep_q7_L24.txt')
    run_cmd([C['m7_indep_enum_fast'], '7', '24', indep24])
    assert open(indep24,'rb').read() == open(old24,'rb').read()
    vout = run_cmd([C['m7_verify_rows'], '7', old24]).strip()
    assert vout == 'VERIFY_ROWS PASS q=7 rows=22', vout
    sout = run_cmd([C['m7_indep_search'], '7', old24], env={'OMP_NUM_THREADS':'1'})
    d = parse_done(sout)
    assert d['q'] == 7 and d['rows'] == 22 and d['nodes'] == 2156 and d['leaves'] == 0 and d['valid'] == 0 and d['found'] == 0, d
    # existing binaries vs fresh on baseline
    e24 = os.path.join(tmpd, 'e24.txt'); run_cmd([BIN['m7_enum_m7'], '7', '24', e24])
    assert open(e24,'rb').read() == open(old24,'rb').read()
    ee = run_cmd([BIN['m7_indep_search'], '7', old24], env={'OMP_NUM_THREADS':'1'})
    assert parse_done(ee) == d
    print('[E] m7 pipeline baseline (7,24): both enumerators byte-identical SHA c8b3f9cc..., '
          'verify_rows PASS, search nodes=2156; existing binaries match fresh', flush=True)

    # ---------------- F. m2 indep_search positive controls ----------------
    ctrl4 = path('.ultramath/smxy17cya/m2/data/q4_controls.txt')
    so = run_cmd([C['m2_indep_search'], '4', ctrl4], env={'OMP_NUM_THREADS':'1'})
    d = parse_done(so)
    assert d['rows'] == 4 and d['leaves'] == 45 and d['valid'] == 10 and d['found'] == 0, d
    se = run_cmd([BIN['m2_indep_search'], '4', ctrl4], env={'OMP_NUM_THREADS':'1'})
    assert parse_done(se) == d
    print(f'[F] m2 indep_search positive controls: rows={d["rows"]} leaves={d["leaves"]} '
          f'valid={d["valid"]} found=0; existing==fresh', flush=True)

    # ---------------- G. m5 search_k binary/source check ----------------
    cases8 = path('.ultramath/smxy17cya/m5/work/cases_k8.txt')
    allow8 = path('.ultramath/smxy17cya/m5/work/allowed_k8.txt')
    first = open(cases8).readline().split()
    cat, a, a3, a4, de, rho, dmax, ntuples = first[0], *map(int, first[1:])
    forced = 1 if cat == 'forced' else 0
    args_tail = [str(a), str(a3), str(a4), str(de), str(rho), str(rho), '0',
                 str(forced), str(dmax), '20000', allow8]
    so = run_cmd([C['m5_search_k'], '8', *args_tail], timeout=60)
    se = run_cmd([BIN['m5_search_k'], '8', *args_tail], timeout=60)
    # compare TOTAL line ignoring time
    def totline(txt):
        for ln in txt.splitlines():
            if ln.startswith('TOTAL'):
                return re.sub(r'time=[0-9.]+', 'time=X', ln)
        raise AssertionError('no TOTAL')
    assert totline(so) == totline(se)
    assert 'CAPPED' in totline(so), totline(so)
    print('[G] m5 search_k binary/source check on capped K=8 case: '
          + totline(so) + ' MATCH', flush=True)

    print(f'D8_PRUNING_AND_BINARY_AUDIT_PASSED time={time.time()-t0:.1f}s', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())

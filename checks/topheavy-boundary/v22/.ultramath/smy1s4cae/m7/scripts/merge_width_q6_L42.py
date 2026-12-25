#!/usr/bin/env python3
"""Deterministic merge of sharded width-bounded LP outputs for (q,L)=(6,42).

Concatenates chunk feasible files and chunk certificate files in chunk order,
verifies every chunk partition against the sharp-feasible input slice, checks
the exact global partition against all sharp-feasible rows, and writes the
canonical files width_feasible_q6_L42.txt, width_farkas_q6_L42.jsonl.gz,
width_fail_q6_L42.txt (empty), width_lp_summary.json.  Exact integer / set /
SHA-256 operations only; no floating point.
"""
import gzip, hashlib, io, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(ROOT, 'cells', 'q6_L42')
WC = os.path.join(CELL, 'width_chunks')
Q = 6
L = 42


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def key_of_t(t):
    assert len(t) == 2 * Q + 8, len(t)
    a = tuple(t[1:Q]); ps = tuple(t[Q:2 * Q - 2])
    p = (a[0] + 1,) + ps
    return (a, p, t[2 * Q + 1], t[2 * Q + 3], t[2 * Q + 5])


def key_of_line(ln):
    return key_of_t(tuple(map(int, ln.split())))


def cert_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def main():
    inp = [ln.rstrip('\n') for ln in open(os.path.join(CELL, f'sharp_feasible_q{Q}_L{L}.txt'))
           if ln.strip()]
    n = len(inp)
    keys = [key_of_line(ln) for ln in inp]
    assert len(set(keys)) == len(keys)
    manifest = json.load(open(os.path.join(WC, 'chunks_manifest.json')))
    chunks = manifest['chunks']
    assert manifest['source_rows'] == n
    for c, mc in enumerate(chunks):
        if not os.path.exists(os.path.join(WC, f'chunk_{c:02d}', f'chunk_{c:02d}.done')):
            raise SystemExit(f'missing done marker for chunk {c}')
    feas_out = os.path.join(CELL, f'width_feasible_q{Q}_L{L}.txt')
    cert_out = os.path.join(CELL, f'width_farkas_q{Q}_L{L}.jsonl.gz')
    all_feas = []
    chunk_summary = []
    total_cert = 0
    with open(feas_out, 'w') as ff, open(cert_out, 'wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz:
            with io.TextIOWrapper(gz, encoding='utf-8') as fc:
                for c, mc in enumerate(chunks):
                    lo, hi, nrows = mc['lo'], mc['hi'], mc['rows']
                    d = os.path.join(WC, f'chunk_{c:02d}')
                    summ = json.load(open(os.path.join(d, 'width_lp_summary.json')))
                    got = summ[f'q{Q}_L{L}']
                    assert got['rows'] == nrows and got['failed'] == 0, (c, got)
                    assert os.path.getsize(os.path.join(d, f'width_fail_q{Q}_L{L}.txt')) == 0
                    expected_set = set(keys[lo:hi])
                    pos = {k: i for i, k in enumerate(keys[lo:hi])}
                    fkeys = []
                    nf = 0
                    with open(os.path.join(d, f'width_feasible_q{Q}_L{L}.txt')) as f:
                        for ln in f:
                            if not ln.strip():
                                continue
                            t = tuple(map(int, ln.split()))
                            assert ' '.join(map(str, t)) == ln.strip()
                            k = key_of_t(t)
                            fkeys.append(k)
                            assert k in expected_set, (c, k)
                            ff.write(ln if ln.endswith('\n') else ln + '\n')
                            all_feas.append(k)
                            nf += 1
                    assert len(fkeys) == len(set(fkeys)) == nf == got['feasible'], c
                    ckeys = []
                    nc = 0
                    with gzip.open(os.path.join(d, f'width_farkas_q{Q}_L{L}.jsonl.gz'), 'rt') as f:
                        for ln in f:
                            if not ln.strip():
                                continue
                            rec = json.loads(ln)
                            k = cert_key(rec)
                            ckeys.append(k)
                            fc.write(ln if ln.endswith('\n') else ln + '\n')
                            nc += 1
                    assert len(ckeys) == len(set(ckeys)) == nc == got['certified'], c
                    cpos = [pos[k] for k in ckeys]
                    fpos = [pos[k] for k in fkeys]
                    assert fpos == sorted(fpos), f'chunk {c} feasible order'
                    assert cpos == sorted(cpos), f'chunk {c} cert order'
                    assert set(ckeys).isdisjoint(set(fkeys)), c
                    assert set(ckeys) | set(fkeys) == expected_set, c
                    total_cert += nc
                    chunk_summary.append((c, nf, nc))
                    print(f'chunk {c:02d} rows={nrows} feas={nf} cert={nc}', flush=True)
    assert len(all_feas) == len(set(all_feas))
    fset = set(all_feas)
    assert len(fset) == len(all_feas)
    assert all_feas == [k for k in keys if k in fset], 'global feasible filter order'
    assert len(all_feas) + total_cert == len(keys) == n, (len(all_feas), total_cert, n)
    open(os.path.join(CELL, f'width_fail_q{Q}_L{L}.txt'), 'w').close()
    summ_out = {f'q{Q}_L{L}': {'rows': n, 'feasible': len(all_feas),
                               'certified': total_cert, 'failed': 0}}
    with open(os.path.join(CELL, 'width_lp_summary.json'), 'w') as f:
        json.dump(summ_out, f, indent=2, sort_keys=True)
    print(f'MERGE_WIDTH_OK rows={n} feasible={len(all_feas)} certified={total_cert}', flush=True)
    for p in [feas_out, cert_out, os.path.join(CELL, f'width_fail_q{Q}_L{L}.txt'),
              os.path.join(CELL, 'width_lp_summary.json')]:
        print(os.path.basename(p), os.path.getsize(p), sha256(p), flush=True)
    with open(os.path.join(WC, 'width_chunk_summary.json'), 'w') as f:
        json.dump({'chunks': chunk_summary, 'rows': n,
                   'feasible': len(all_feas), 'certs': total_cert}, f, indent=2)
    return 0


if __name__ == '__main__':
    sys.exit(main())

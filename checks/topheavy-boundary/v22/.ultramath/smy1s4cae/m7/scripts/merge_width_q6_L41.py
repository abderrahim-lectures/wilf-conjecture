#!/usr/bin/env python3
"""Deterministic merge of sharded width-bounded LP outputs for (q,L)=(6,41).

Concatenates chunk feasible files and chunk certificate files in chunk order,
verifies every chunk partition against the sharp-feasible input slice, checks
the exact global partition against the 78,224 sharp-feasible rows, and writes
the canonical files width_feasible_q6_L41.txt, width_farkas_q6_L41.jsonl.gz,
width_fail_q6_L41.txt (empty), width_lp_summary.json.  Exact integer / set /
SHA-256 operations only; no floating point.
"""
import gzip, hashlib, io, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(ROOT, 'cells', 'q6_L41')
WC = os.path.join(CELL, 'width_chunks')


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def key_of_t(t):
    assert len(t) == 20, len(t)
    a = tuple(t[1:6]); ps = tuple(t[6:10])
    p = (a[0] + 1,) + ps
    return (a, p, t[13], t[15], t[17])


def key_of_line(ln):
    return key_of_t(tuple(map(int, ln.split())))


def cert_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def main():
    inp = [ln.rstrip('\n') for ln in open(os.path.join(CELL, 'sharp_feasible_q6_L41.txt'))
           if ln.strip()]
    assert len(inp) == 78224, len(inp)
    keys = [key_of_line(ln) for ln in inp]
    assert len(set(keys)) == len(keys)
    manifest = json.load(open(os.path.join(WC, 'chunks_manifest.json')))
    chunks = manifest['chunks']
    for c, mc in enumerate(chunks):
        if not os.path.exists(os.path.join(WC, f'chunk_{c:02d}', f'chunk_{c:02d}.done')):
            raise SystemExit(f'missing done marker for chunk {c}')
    feas_out = os.path.join(CELL, 'width_feasible_q6_L41.txt')
    cert_out = os.path.join(CELL, 'width_farkas_q6_L41.jsonl.gz')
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
                    got = summ['q6_L41']
                    assert got['rows'] == nrows and got['failed'] == 0, (c, got)
                    assert os.path.getsize(os.path.join(d, 'width_fail_q6_L41.txt')) == 0
                    expected_set = set(keys[lo:hi])
                    pos = {k: i for i, k in enumerate(keys[lo:hi])}
                    # feasible lines
                    fkeys = []
                    nf = 0
                    with open(os.path.join(d, 'width_feasible_q6_L41.txt')) as f:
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
                    # certs: verify exact order equals input order within chunk
                    ckeys = []
                    nc = 0
                    with gzip.open(os.path.join(d, 'width_farkas_q6_L41.jsonl.gz'), 'rt') as f:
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
    # global partition / order
    assert len(all_feas) == len(set(all_feas))
    # feasible lines must be the order-preserving filter of the input rows
    fset = set(all_feas)
    assert len(fset) == len(all_feas)
    assert all_feas == [k for k in keys if k in fset], 'global feasible filter order'
    assert len(all_feas) + total_cert == len(keys) == 78224, (len(all_feas), total_cert)
    open(os.path.join(CELL, 'width_fail_q6_L41.txt'), 'w').close()
    summ_out = {'q6_L41': {'rows': 78224, 'feasible': len(all_feas),
                           'certified': total_cert, 'failed': 0}}
    with open(os.path.join(CELL, 'width_lp_summary.json'), 'w') as f:
        json.dump(summ_out, f, indent=2, sort_keys=True)
    print(f'MERGE_WIDTH_OK rows=78224 feasible={len(all_feas)} certified={total_cert}', flush=True)
    for p in [feas_out, cert_out, os.path.join(CELL, 'width_fail_q6_L41.txt'),
              os.path.join(CELL, 'width_lp_summary.json')]:
        print(os.path.basename(p), os.path.getsize(p), sha256(p), flush=True)
    with open(os.path.join(WC, 'width_chunk_summary.json'), 'w') as f:
        json.dump({'chunks': chunk_summary, 'rows': 78224,
                   'feasible': len(all_feas), 'certs': total_cert}, f, indent=2)
    return 0


if __name__ == '__main__':
    sys.exit(main())

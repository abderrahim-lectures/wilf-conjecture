#!/usr/bin/env python3
"""Deterministic merge of sharded sharpened-window outputs for (q,L)=(6,41).

Concatenates chunk feasible files and chunk certificate files in chunk order,
checks the exact row partition against the LP-survivor row list, writes the
canonical files, and prints counts and SHA-256 values.  Exact integer/set/
SHA-256 operations only (no floating point).
"""
import gzip, hashlib, io, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(ROOT, 'cells', 'q6_L41')
WORK = os.path.join(CELL, 'sharp_chunks')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def parse_row(line):
    t = tuple(map(int, line.split()))
    assert len(t) == 20, len(t)
    return t

def row_key5(t):
    # alpha tuple, p tuple, aq, m, rho
    a = t[1:6]; ps = t[6:10]
    p = (a[0] + 1,) + ps
    return (a, p, t[13], t[15], t[17])

def main():
    manifest = [ln.strip() for ln in open(os.path.join(WORK, 'chunks_manifest.txt')) if ln.startswith('chunk ')]
    nch = len(manifest)
    for c in range(nch):
        if not os.path.exists(os.path.join(WORK, f'chunk_{c:02d}.done')):
            raise SystemExit(f'missing done marker for chunk {c}')
    lp_path = os.path.join(CELL, 'sigs_q6_L41_lp_surv.txt')
    lp_rows = []
    with open(lp_path) as f:
        for ln in f:
            if ln.strip():
                lp_rows.append(parse_row(ln))
    assert len(lp_rows) == len(set(lp_rows)), 'duplicate LP-survivor rows'
    feas_out = os.path.join(CELL, 'sharp_feasible_q6_L41.txt')
    cert_out = os.path.join(CELL, 'sharp_farkas_q6_L41.jsonl.gz')
    feas_rows = []
    ncert = 0
    cert_keys = set()
    chunk_summary = []
    with open(feas_out, 'w') as ff, open(cert_out, 'wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz:
            with io.TextIOWrapper(gz, encoding='utf-8') as fc:
                for c in range(nch):
                    fp = os.path.join(WORK, f'chunk_{c:02d}_sharp_feasible.txt')
                    cf = os.path.join(WORK, f'chunk_{c:02d}_sharp_farkas.jsonl.gz')
                    nf = nc = 0
                    with open(fp) as f:
                        for ln in f:
                            if ln.strip():
                                ff.write(ln if ln.endswith('\n') else ln + '\n')
                                feas_rows.append(parse_row(ln))
                                nf += 1
                    with gzip.open(cf, 'rt') as f:
                        for ln in f:
                            if not ln.strip():
                                continue
                            rec = json.loads(ln)
                            key = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
                            if key in cert_keys:
                                raise SystemExit(f'duplicate cert key {key}')
                            cert_keys.add(key)
                            fc.write(ln if ln.endswith('\n') else ln + '\n')
                            nc += 1
                    chunk_summary.append((c, nf, nc))
                    print(f'chunk {c:02d} feas={nf} cert={nc}', flush=True)
    ncert = len(cert_keys)
    # Order check: feasible rows must be exactly the LP-survivor rows whose
    # key5 is in the feasible key set, in the same order.
    feas_k5 = [row_key5(t) for t in feas_rows]
    assert len(feas_k5) == len(set(feas_k5)) == len(feas_rows), 'duplicate feasible keys'
    fset = set(feas_k5)
    filtered = [t for t in lp_rows if row_key5(t) in fset]
    assert filtered == feas_rows, 'sharp feasible rows not an order-preserving filter of LP survivors'
    all_k5 = set(row_key5(t) for t in lp_rows)
    assert fset.isdisjoint(cert_keys), 'overlap feasible/cert keys'
    assert (fset | cert_keys) == all_k5, 'partition mismatch'
    assert len(feas_rows) + ncert == len(lp_rows), (len(feas_rows), ncert, len(lp_rows))
    print(f'merge OK lp_rows={len(lp_rows)} sharp_feasible={len(feas_rows)} sharp_certs={ncert}', flush=True)
    for p in [feas_out, cert_out]:
        print(os.path.basename(p), os.path.getsize(p), sha256(p), flush=True)
    with open(os.path.join(WORK, 'sharp_chunk_summary.json'), 'w') as f:
        json.dump({'chunks': chunk_summary, 'lp_rows': len(lp_rows),
                   'feasible': len(feas_rows), 'certs': ncert}, f, indent=2)
    return 0

if __name__ == '__main__':
    sys.exit(main())

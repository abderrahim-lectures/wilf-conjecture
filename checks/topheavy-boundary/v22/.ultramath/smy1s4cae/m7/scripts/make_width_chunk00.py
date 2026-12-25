#!/usr/bin/env python3
"""Reconstruct canonical width chunk 00 (rows 0..42359) from the partial
outputs of an interrupted direct width_lp_ours.py run plus the exact fill
chunk (the 1,214 certified rows in [33801,42359] whose gzip buffer was lost).

All steps are exact integer / JSON / SHA-256 checks; no floating point.
"""
import gzip, hashlib, io, json, os, sys, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(ROOT, 'cells', 'q6_L41')
WC = os.path.join(CELL, 'width_chunks')
RAW = os.path.join(WC, 'raw_interrupted')
FILL = os.path.join(WC, 'fill')
OUT = os.path.join(WC, 'chunk_00')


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


def read_rows(path):
    rows = []
    with open(path) as f:
        for ln in f:
            if ln.strip():
                t = tuple(map(int, ln.split()))
                rows.append(t)
    return rows


def recover_gzip_jsonl(path):
    """Recover complete JSON lines from a possibly truncated gzip stream."""
    raw = open(path, 'rb').read()
    d = zlib.decompressobj(16 + zlib.MAX_WBITS)
    data = d.decompress(raw)
    recs = []; nbad = 0
    for ln in data.split(b'\n'):
        if not ln:
            continue
        try:
            recs.append(json.loads(ln))
        except Exception:
            nbad += 1
    return recs, nbad


def cert_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def main():
    inp = read_rows(os.path.join(CELL, 'sharp_feasible_q6_L41.txt'))
    keys = [key_of_t(t) for t in inp]
    assert len(set(keys)) == len(keys)
    idx = {k: i for i, k in enumerate(keys)}
    assert len(inp) == 78224, len(inp)

    # raw interrupted feasible lines (complete lines only)
    raw_feas_idx = []
    with open(os.path.join(RAW, 'width_feasible_q6_L41.txt')) as f:
        for ln in f:
            if not ln.strip():
                continue
            try:
                t = tuple(map(int, ln.split()))
            except ValueError:
                continue
            if len(t) != 20:
                continue
            i = idx[key_of_t(t)]
            assert ' '.join(map(str, t)) == ' '.join(map(str, inp[i]))
            raw_feas_idx.append(i)
    assert raw_feas_idx == sorted(raw_feas_idx)
    assert len(raw_feas_idx) == len(set(raw_feas_idx)) == 34242
    last = max(raw_feas_idx)
    assert last == 42359, last
    assert min(raw_feas_idx) == 2

    # raw interrupted cert records
    raw_certs, nbad = recover_gzip_jsonl(os.path.join(RAW, 'width_farkas_q6_L41.jsonl.gz'))
    assert nbad <= 1, nbad
    raw_cert_idx = [idx[cert_key(r)] for r in raw_certs]
    assert raw_cert_idx == sorted(raw_cert_idx)
    assert len(raw_cert_idx) == len(set(raw_cert_idx)) == 6904
    assert max(raw_cert_idx) == 33800
    assert min(raw_cert_idx) == 0
    prefix = 33801
    known = set(raw_cert_idx) | set(raw_feas_idx)
    assert all(i in known for i in range(prefix))

    # fill chunk: rows in [33801,42359] that were neither raw-feasible nor raw-certified
    unknown = [i for i in range(prefix, last + 1) if i not in known]
    assert len(unknown) == 1214
    fill_in = read_rows(os.path.join(FILL, 'sharp_feasible_q6_L41.txt'))
    assert [key_of_t(t) for t in fill_in] == [keys[i] for i in unknown]
    fill_feas = read_rows(os.path.join(FILL, 'width_feasible_q6_L41.txt'))
    assert fill_feas == []
    fill_certs, fnbad = recover_gzip_jsonl(os.path.join(FILL, 'width_farkas_q6_L41.jsonl.gz'))
    assert fnbad == 0
    fill_idx = [idx[cert_key(r)] for r in fill_certs]
    assert fill_idx == unknown
    fill_summ = json.load(open(os.path.join(FILL, 'width_lp_summary.json')))
    assert fill_summ == {'q6_L41': {'rows': 1214, 'feasible': 0,
                                    'certified': 1214, 'failed': 0}}, fill_summ

    # Exact partition of prefix [0,42360)
    all_cert_idx = sorted(raw_cert_idx + fill_idx)
    assert len(all_cert_idx) == len(set(all_cert_idx)) == 8118
    feas_set = set(raw_feas_idx)
    cert_set = set(all_cert_idx)
    assert feas_set.isdisjoint(cert_set)
    assert (feas_set | cert_set) == set(range(last + 1)), 'prefix partition mismatch'
    assert len(feas_set) + len(cert_set) == last + 1 == 42360

    os.makedirs(OUT, exist_ok=True)
    # feasible lines in input order
    fp = os.path.join(OUT, 'width_feasible_q6_L41.txt')
    with open(fp, 'w') as f:
        for i in raw_feas_idx:
            f.write(' '.join(map(str, inp[i])) + '\n')
    # certificate records in input order (sorted by row index)
    by_idx = {}
    for r in raw_certs:
        by_idx[idx[cert_key(r)]] = r
    for r in fill_certs:
        by_idx[idx[cert_key(r)]] = r
    cp = os.path.join(OUT, 'width_farkas_q6_L41.jsonl.gz')
    with open(cp, 'wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz:
            with io.TextIOWrapper(gz, encoding='utf-8') as fc:
                for i in all_cert_idx:
                    fc.write(json.dumps(by_idx[i], separators=(',', ':')) + '\n')
    summ = {'q6_L41': {'rows': 42360, 'feasible': len(raw_feas_idx),
                       'certified': len(all_cert_idx), 'failed': 0}}
    sp = os.path.join(OUT, 'width_lp_summary.json')
    with open(sp, 'w') as f:
        json.dump(summ, f, indent=2, sort_keys=True)
    with open(os.path.join(OUT, 'meta.json'), 'w') as f:
        json.dump({'source': 'raw_interrupted + fill',
                   'rows': 42360, 'feasible': len(raw_feas_idx),
                   'certified': len(all_cert_idx),
                   'raw_feas_sha256': sha256(os.path.join(RAW, 'width_feasible_q6_L41.txt')),
                   'raw_gz_sha256': sha256(os.path.join(RAW, 'width_farkas_q6_L41.jsonl.gz')),
                   'fill_gz_sha256': sha256(os.path.join(FILL, 'width_farkas_q6_L41.jsonl.gz')),
                   'feas_sha256': sha256(fp), 'cert_sha256': sha256(cp),
                   'truncated_gzip_records_dropped': nbad}, f, indent=2)
    with open(os.path.join(OUT, 'run.log'), 'w') as f:
        f.write('salvaged chunk_00 rows=42360 feasible=34242 certified=8118 failed=0\n')
    with open(os.path.join(OUT, 'chunk_00.done'), 'w') as f:
        f.write('DONE\n')
    print('CHUNK00_OK rows=42360 feasible=34242 certified=8118')
    print('feas', os.path.getsize(fp), sha256(fp))
    print('cert', os.path.getsize(cp), sha256(cp))
    return 0


if __name__ == '__main__':
    sys.exit(main())

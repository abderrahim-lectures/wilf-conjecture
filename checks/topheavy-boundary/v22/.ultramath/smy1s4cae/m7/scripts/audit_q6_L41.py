#!/usr/bin/env python3
"""Exact streaming audit of the (q=6, |L|=41) exclusion chain.

Checks all counts, SHA-256 values, key partitions, survivor-row filters,
sharp/width certificate partitions, width chunk manifest/partitions, and the
exact search log totals/canonical file.  Integer/set/sha256 operations only;
no floating point.
"""
import gzip, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q6_L41')
WC = os.path.join(CELL, 'width_chunks')

EXP_FULL_SHA = '2cf0611527a1607510c317f1fd6ec7f8c141552bd2b170c39f25d272f6ea7408'
EXP_FULL_ROWS = 14658266
EXP_FULL_KEYS = 266860
EXP_FARKAS = 258926
EXP_SURV = 7934
EXP_LP_SURV_ROWS = 136837
EXP_LP_SURV_SHA = 'fe620709f5b168b76f6a97cdf07dd432c7289a3ae561e4baf17e80d47a13fada'
EXP_FARKAS_SHA = '1a88dd6fa9ed8b61d5f268fce966436814c1a444d5d2ea14a46e3659c813c737'
EXP_SURVKEYS_SHA = 'b030a9efad2c5eae79f2e699ffbd0f5f47ba5bfe1484fc62d7bd998ce1ca6c2e'
EXP_SHARP_CERTS = 58613
EXP_SHARP_FEAS = 78224
EXP_SHARP_FEAS_SHA = '0ffbacc35cf1eee02a53487ec5926cfade2e3436c687cf54ffafb145c1f4d6a0'
EXP_SHARP_CERTS_SHA = 'd3d256ac04b1d9011af9b8f88d15bea3b931cc8b0f724a4957f03ad38b007d05'
EXP_WIDTH_CERTS = 11556
EXP_WIDTH_FEAS = 66668
EXP_WIDTH_FEAS_SHA = '98bcc5b5cf2bd3e129e2ec4bb4e7b2f198718adc101d2d409f446de510e00a37'
EXP_WIDTH_CERTS_SHA = 'fa50d650d58edf11f2d8690f99e91e63da664b5ed848869e590e0e7dbf4bef01'
EXP_WIDTH_SUMMARY_SHA = '87756ced54b591b19a07b844b70a3f715c2184b6607aa3b9cf36d83f873f6026'
EXP_SEARCH_NODES = 473382318
EXP_SEARCH_SHA = '4d9074978f6ee5f26c9cd89e3509854978c0d772e6ccc74a70cffa3acf472d89'
EXP_CANON_SHA = '9365ad945563f671e549a00b3fe4d31bdfb9724bc9687ea033a76aebaa5891b0'


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def parse_line(line, q=6):
    t = tuple(map(int, line.split()))
    assert len(t) == 2 * q + 8, (len(t), line[:100])
    a = t[1:q]
    ps = t[q:2 * q - 2]
    p = (a[0] + 1,) + ps
    idx = 2 * q - 2
    aq = t[idx + 3]
    m = t[idx + 5]
    rho = t[idx + 7]
    return t, (a, p, aq), (a, p, aq, m, rho)


def read_rows(path, q=6):
    rows = []
    with open(path) as f:
        for line in f:
            if line.strip():
                rows.append(parse_line(line, q))
    return rows


def read_jsonl(path):
    op = gzip.open if path.endswith('.gz') else open
    out = []
    with op(path, 'rt') as f:
        for line in f:
            if line.strip():
                out.append(json.loads(line))
    return out


def cert_key_lp(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])


def cert_key_row(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def main():
    checks = []
    # 1. full enumeration
    full_path = os.path.join(CELL, 'sigs_q6_L41.txt')
    full_keys = set()
    nfull = 0
    with open(full_path) as f:
        for line in f:
            if not line.strip():
                continue
            _, lk, _ = parse_line(line)
            full_keys.add(lk)
            nfull += 1
    full_sha = sha256(full_path)
    assert nfull == EXP_FULL_ROWS, nfull
    assert full_sha == EXP_FULL_SHA, full_sha
    assert len(full_keys) == EXP_FULL_KEYS, len(full_keys)
    checks.append(f'full rows={nfull} keys={len(full_keys)} sha256={full_sha}')

    # 2. LP Farkas partition
    farkas_path = os.path.join(CELL, 'farkas_q6_L41.jsonl.gz')
    assert sha256(farkas_path) == EXP_FARKAS_SHA
    farkas = read_jsonl(farkas_path)
    cert_keys = set(cert_key_lp(r) for r in farkas)
    assert len(farkas) == len(cert_keys) == EXP_FARKAS, (len(farkas), len(cert_keys))
    surv_path = os.path.join(CELL, 'survkeys_q6_L41.jsonl')
    assert sha256(surv_path) == EXP_SURVKEYS_SHA
    surv = read_jsonl(surv_path)
    surv_keys = set(cert_key_lp(r) for r in surv)
    assert len(surv) == len(surv_keys) == EXP_SURV, (len(surv), len(surv_keys))
    assert surv_keys.isdisjoint(cert_keys)
    assert (surv_keys | cert_keys) == full_keys
    checks.append(f'LP partition cert_keys={len(cert_keys)} surv_keys={len(surv_keys)} total={len(full_keys)}')

    # 3. LP survivor rows are exactly the full rows with survivor key, same order
    lp_path = os.path.join(CELL, 'sigs_q6_L41_lp_surv.txt')
    lp_rows = read_rows(lp_path)
    assert len(lp_rows) == EXP_LP_SURV_ROWS, len(lp_rows)
    assert sha256(lp_path) == EXP_LP_SURV_SHA
    filtered = []
    with open(full_path) as f:
        for line in f:
            if not line.strip():
                continue
            t, lk, rk = parse_line(line)
            if lk in surv_keys:
                filtered.append((t, lk, rk))
    assert filtered == lp_rows
    checks.append(f'LP survivor rows={len(lp_rows)} sha256={sha256(lp_path)}')

    # 4. sharpened-window partition
    sharp_feas_path = os.path.join(CELL, 'sharp_feasible_q6_L41.txt')
    sharp_feas = read_rows(sharp_feas_path)
    sharp_cert_path = os.path.join(CELL, 'sharp_farkas_q6_L41.jsonl.gz')
    assert sha256(sharp_cert_path) == EXP_SHARP_CERTS_SHA
    sharp_certs = read_jsonl(sharp_cert_path)
    sharp_cert_keys = set(cert_key_row(r) for r in sharp_certs)
    assert len(sharp_certs) == len(sharp_cert_keys) == EXP_SHARP_CERTS
    sharp_feas_keys = set(rk for _, _, rk in sharp_feas)
    assert len(sharp_feas) == len(sharp_feas_keys) == EXP_SHARP_FEAS
    assert sha256(sharp_feas_path) == EXP_SHARP_FEAS_SHA
    assert sharp_cert_keys.isdisjoint(sharp_feas_keys)
    lp_rk = set(rk for _, _, rk in lp_rows)
    assert (sharp_cert_keys | sharp_feas_keys) == lp_rk
    # order-preserving filter check
    assert [r for r in lp_rows if r[2] in sharp_feas_keys] == sharp_feas
    checks.append(f'sharp partition certs={len(sharp_cert_keys)} feas={len(sharp_feas)} sha256={sha256(sharp_feas_path)}')

    # 5. width partition
    width_feas_path = os.path.join(CELL, 'width_feasible_q6_L41.txt')
    width_feas = read_rows(width_feas_path)
    width_cert_path = os.path.join(CELL, 'width_farkas_q6_L41.jsonl.gz')
    assert sha256(width_cert_path) == EXP_WIDTH_CERTS_SHA
    width_certs = read_jsonl(width_cert_path)
    width_cert_keys = set(cert_key_row(r) for r in width_certs)
    assert len(width_certs) == len(width_cert_keys) == EXP_WIDTH_CERTS
    width_feas_keys = set(rk for _, _, rk in width_feas)
    assert len(width_feas) == len(width_feas_keys) == EXP_WIDTH_FEAS
    assert sha256(width_feas_path) == EXP_WIDTH_FEAS_SHA
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (width_cert_keys | width_feas_keys) == sharp_feas_keys
    assert [r for r in sharp_feas if r[2] in width_feas_keys] == width_feas
    wf = os.path.join(CELL, 'width_fail_q6_L41.txt')
    assert os.path.getsize(wf) == 0
    assert sha256(wf) == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
    summ_path = os.path.join(CELL, 'width_lp_summary.json')
    assert sha256(summ_path) == EXP_WIDTH_SUMMARY_SHA
    summ = json.load(open(summ_path))
    assert summ == {'q6_L41': {'rows': 78224, 'feasible': 66668,
                               'certified': 11556, 'failed': 0}}, summ
    checks.append(f'width partition certs={len(width_cert_keys)} feas={len(width_feas)} sha256={sha256(width_feas_path)}')

    # 5b. width chunk manifest / per-chunk partition
    manifest = json.load(open(os.path.join(WC, 'chunks_manifest.json')))
    assert manifest['source_rows'] == 78224
    chunks = manifest['chunks']
    assert len(chunks) == 6
    for c, mc in enumerate(chunks):
        assert (mc['chunk'], mc['lo'], mc['hi'], mc['rows']) == (c, mc['lo'], mc['hi'], mc['hi'] - mc['lo'])
        d = os.path.join(WC, f'chunk_{c:02d}')
        assert sha256(os.path.join(d, 'sharp_feasible_q6_L41.txt')) == mc['input_sha256']
        assert os.path.exists(os.path.join(d, f'chunk_{c:02d}.done'))
        s = json.load(open(os.path.join(d, 'width_lp_summary.json')))['q6_L41']
        assert s == {'rows': mc['rows'], 'feasible': s['feasible'],
                     'certified': s['certified'], 'failed': 0}, s
        assert s['feasible'] + s['certified'] == mc['rows']
        assert os.path.getsize(os.path.join(d, 'width_fail_q6_L41.txt')) == 0
        # exact per-chunk key partition
        chunk_keys = []
        for line in open(os.path.join(d, 'sharp_feasible_q6_L41.txt')):
            if line.strip():
                chunk_keys.append(parse_line(line)[2])
        assert len(chunk_keys) == mc['rows'] == mc['hi'] - mc['lo']
        fk = set(); nf = 0
        for line in open(os.path.join(d, 'width_feasible_q6_L41.txt')):
            if line.strip():
                fk.add(parse_line(line)[2]); nf += 1
        ck = set(); nc = 0
        with gzip.open(os.path.join(d, 'width_farkas_q6_L41.jsonl.gz'), 'rt') as f:
            for line in f:
                if line.strip():
                    ck.add(cert_key_row(json.loads(line))); nc += 1
        assert len(fk) == nf == s['feasible'] and len(ck) == nc == s['certified']
        assert fk.isdisjoint(ck) and (fk | ck) == set(chunk_keys), c
    assert chunks[0]['lo'] == 0 and chunks[0]['hi'] == 42360
    for c in range(1, 6):
        assert chunks[c]['lo'] == chunks[c - 1]['hi']
    assert chunks[-1]['hi'] == 78224
    checks.append(f'width chunks={len(chunks)} ranges_ok')

    # 6. exact search log
    log_path = os.path.join(CELL, 'search_v7_all.out')
    assert sha256(log_path) == EXP_SEARCH_SHA
    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=6 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    seen = set()
    nodes = leaves = valid = found = 0
    totals = None
    canon_lines = []
    with open(log_path) as f:
        for line in f:
            line = line.strip()
            m = row_re.match(line)
            if m:
                idx = int(m.group(1)); nn = int(m.group(2))
                ll = int(m.group(3)); vv = int(m.group(4)); ff = int(m.group(5))
                assert 0 <= idx < EXP_WIDTH_FEAS and idx not in seen
                seen.add(idx)
                assert ll == vv == ff == 0
                nodes += nn; leaves += ll; valid += vv; found += ff
                canon_lines.append(f'{idx} {nn} {ll} {vv} {ff}\n')
                continue
            m = done_re.match(line)
            if m:
                totals = tuple(int(m.group(i)) for i in range(1, 6))
    assert len(seen) == EXP_WIDTH_FEAS
    assert totals == (EXP_WIDTH_FEAS, nodes, 0, 0, 0), (totals, nodes)
    assert nodes == EXP_SEARCH_NODES, nodes
    canon_sha = hashlib.sha256(''.join(canon_lines).encode()).hexdigest()
    assert canon_sha == EXP_CANON_SHA, canon_sha
    canon_path = os.path.join(CELL, 'search_v7_canonical.txt')
    assert sha256(canon_path) == EXP_CANON_SHA
    checks.append(f'search v7 rows={len(seen)} nodes={nodes} leaves={leaves} valid={valid} found={found} sha256={sha256(log_path)}')
    checks.append(f'canonical rows={len(canon_lines)} sha256={canon_sha}')

    for c in checks:
        print('AUDIT', c)
    print('Q6_L41_AUDIT_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

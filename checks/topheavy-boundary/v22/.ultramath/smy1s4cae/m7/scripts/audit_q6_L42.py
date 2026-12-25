#!/usr/bin/env python3
"""Exact streaming audit of the (q=6, |L|=42) exclusion chain.

Memory-lean streaming version: checks all counts, SHA-256 values, key
partitions, survivor-row filters, sharp/width certificate partitions, width
chunk manifest/partitions, search part slices/log totals/canonical file.
Integer/set/sha256 operations only; no floating point.
"""
import gzip, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q6_L42')
WC = os.path.join(CELL, 'width_chunks')

EXP_FULL_SHA = '63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031'
EXP_FULL_ROWS = 20073441
EXP_FULL_KEYS = 339768
EXP_FARKAS = 329917
EXP_SURV = 9851
EXP_LP_SURV_ROWS = 178846
EXP_LP_SURV_SHA = '07919513f300bd7efe693816f94012e7bced048a18f92067cb7abfd204b8b61c'
EXP_FARKAS_SHA = '252a6a4e423ff0c37c3667319d13ab4f50137eff909e5ea21b442a6d9b9e10a1'
EXP_SURVKEYS_SHA = '7c577d7aa9d4c20c94ae269259051b71ab688f565269c376ff999866d65b13d6'
EXP_SHARP_CERTS = 75117
EXP_SHARP_FEAS = 103729
EXP_SHARP_FEAS_SHA = '388d0db6819797185f36a7bb817214e335d327d62dec2449798830a0f90ef3f1'
EXP_SHARP_CERTS_SHA = '4b5a8f8dd75226ad24c253ffe9757ba25d8b3064758f20994ebe9c7c64e9e6f3'
EXP_WIDTH_CERTS = 15065
EXP_WIDTH_FEAS = 88664
EXP_WIDTH_FEAS_SHA = 'eeff2d9e75d42ee6962fbc19b2c6f7bde4b5ffae0b4cc8ad055e9c7f2b3c7774'
EXP_WIDTH_CERTS_SHA = '79241699299b5172a63bcf64ec49241a355899f44fe13c45959e94749149aae3'
EXP_WIDTH_SUMMARY_SHA = '77cb28121e368be571afbd541e2c19d0aa40e1152600082288b99e03a2b4a932'
EXP_SEARCH_NODES = 926330914
EXP_SEARCH_SHA = '9a3f34daf0975d3a70f2cd4250e22084caece956cc5ea42a306af9bfff85c109'
EXP_CANON_SHA = '26274477a0c21541c677c8c4c322f0eb536d851ab3a685fada17d690abf2569c'
EXP_PART_SHA = {
    'search_parts/part1.txt': 'b2901dbc04e5f01c003364680fc2c2740a53fa4483f46a3fcc05bc61e134ba43',
    'search_parts/part2.txt': '833dfcfaf058eff7747e996e454a0291d42b61aac470ab019a9325578fd02862',
    'search_parts/part2a.txt': 'be4233c42cde1b4b78b6ec492171a283a74fee61d04a3b3913c7945f10cbfe44',
    'search_parts/part2b.txt': 'b9455c5e943813b18f94a82b8731f41c3c99d42132961dc42d5b81fcc7234443',
}
EXP_PART_LOG_SHA = {
    'search_part1.out': '93d2d7139a0868d79c8c3c8218a1f5597afea6ebe57cf43e9d1c5b85db8303b9',
    'search_part2a.out': '056911a5c5275bbf5954a49c74cff2733b300391218c632f513ce9afee2286ee',
    'search_part2b.out': '1dd6edfa61cd5e2d73c419999154b1c1539f90e03cfd65ed1f5a7c81e97dc48f',
}
WCHUNK = [(5696, 2304), (6006, 1994), (6472, 1528), (7168, 832),
          (6386, 1614), (6909, 1091), (6780, 1220), (7285, 715),
          (7222, 778), (7708, 292), (7657, 343), (7158, 842),
          (6217, 1512)]


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def keys_of_line(line):
    t = tuple(map(int, line.split()))
    assert len(t) == 20, (len(t), line[:80])
    a = t[1:6]
    p = (a[0] + 1,) + t[6:10]
    aq = t[13]
    return (a, p, aq), (a, p, aq, t[15], t[17])


def rec_key_lp(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])


def rec_key_row(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def stream_keys(path, keyfn, want_set=True):
    s = set() if want_set else None
    n = 0
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as f:
        for line in f:
            if not line.strip():
                continue
            rec = json.loads(line)
            k = keyfn(rec)
            if want_set:
                s.add(k)
            n += 1
    return s, n


def main():
    checks = []
    # 1. full enumeration
    full_path = os.path.join(CELL, 'sigs_q6_L42.txt')
    full_keys = set()
    nfull = 0
    with open(full_path) as f:
        for line in f:
            if not line.strip():
                continue
            lk, _ = keys_of_line(line)
            full_keys.add(lk)
            nfull += 1
    full_sha = sha256(full_path)
    assert nfull == EXP_FULL_ROWS, nfull
    assert full_sha == EXP_FULL_SHA, full_sha
    assert len(full_keys) == EXP_FULL_KEYS, len(full_keys)
    checks.append(f'full rows={nfull} keys={len(full_keys)} sha256={full_sha}')

    # 2. LP Farkas partition
    farkas_path = os.path.join(CELL, 'farkas_q6_L42.jsonl.gz')
    assert sha256(farkas_path) == EXP_FARKAS_SHA
    cert_keys, ncert = stream_keys(farkas_path, rec_key_lp)
    assert ncert == len(cert_keys) == EXP_FARKAS, (ncert, len(cert_keys))
    surv_path = os.path.join(CELL, 'survkeys_q6_L42.jsonl')
    assert sha256(surv_path) == EXP_SURVKEYS_SHA
    surv_keys, nsurv = stream_keys(surv_path, rec_key_lp)
    assert nsurv == len(surv_keys) == EXP_SURV, (nsurv, len(surv_keys))
    assert surv_keys.isdisjoint(cert_keys)
    assert (surv_keys | cert_keys) == full_keys
    del full_keys, cert_keys
    checks.append(f'LP partition cert_keys={ncert} surv_keys={nsurv} total={EXP_FULL_KEYS}')

    # 3. LP survivor rows = order-preserving filter of full rows by surv_keys
    lp_path = os.path.join(CELL, 'sigs_q6_L42_lp_surv.txt')
    assert sha256(lp_path) == EXP_LP_SURV_SHA
    lp_rk = []
    with open(lp_path) as f:
        for line in f:
            if line.strip():
                lp_rk.append(keys_of_line(line)[1])
    assert len(lp_rk) == EXP_LP_SURV_ROWS == len(set(lp_rk)), len(lp_rk)
    filtered = []
    with open(full_path) as f:
        for line in f:
            if not line.strip():
                continue
            lk, rk = keys_of_line(line)
            if lk in surv_keys:
                filtered.append(rk)
    assert filtered == lp_rk
    del filtered, surv_keys
    checks.append(f'LP survivor rows={len(lp_rk)} sha256={EXP_LP_SURV_SHA}')

    # 4. sharpened-window partition
    sharp_feas_path = os.path.join(CELL, 'sharp_feasible_q6_L42.txt')
    assert sha256(sharp_feas_path) == EXP_SHARP_FEAS_SHA
    sharp_rk = []
    with open(sharp_feas_path) as f:
        for line in f:
            if line.strip():
                sharp_rk.append(keys_of_line(line)[1])
    assert len(sharp_rk) == EXP_SHARP_FEAS == len(set(sharp_rk)), len(sharp_rk)
    sharp_cert_path = os.path.join(CELL, 'sharp_farkas_q6_L42.jsonl.gz')
    assert sha256(sharp_cert_path) == EXP_SHARP_CERTS_SHA
    sharp_ck, nsc = stream_keys(sharp_cert_path, rec_key_row)
    assert nsc == len(sharp_ck) == EXP_SHARP_CERTS, (nsc, len(sharp_ck))
    sharp_rkset = set(sharp_rk)
    assert sharp_ck.isdisjoint(sharp_rkset)
    assert (sharp_ck | sharp_rkset) == set(lp_rk)
    assert [rk for rk in lp_rk if rk in sharp_rkset] == sharp_rk
    del sharp_ck, lp_rk
    checks.append(f'sharp partition certs={nsc} feas={len(sharp_rk)} sha256={EXP_SHARP_FEAS_SHA}')

    # 5. width partition
    width_feas_path = os.path.join(CELL, 'width_feasible_q6_L42.txt')
    assert sha256(width_feas_path) == EXP_WIDTH_FEAS_SHA
    width_rk = []
    with open(width_feas_path) as f:
        for line in f:
            if line.strip():
                width_rk.append(keys_of_line(line)[1])
    assert len(width_rk) == EXP_WIDTH_FEAS == len(set(width_rk)), len(width_rk)
    width_cert_path = os.path.join(CELL, 'width_farkas_q6_L42.jsonl.gz')
    assert sha256(width_cert_path) == EXP_WIDTH_CERTS_SHA
    width_ck, nwc = stream_keys(width_cert_path, rec_key_row)
    assert nwc == len(width_ck) == EXP_WIDTH_CERTS, (nwc, len(width_ck))
    width_rkset = set(width_rk)
    assert width_ck.isdisjoint(width_rkset)
    assert (width_ck | width_rkset) == sharp_rkset
    assert [rk for rk in sharp_rk if rk in width_rkset] == width_rk
    del width_ck, sharp_rk, sharp_rkset
    wf = os.path.join(CELL, 'width_fail_q6_L42.txt')
    assert os.path.getsize(wf) == 0
    assert sha256(wf) == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
    summ_path = os.path.join(CELL, 'width_lp_summary.json')
    assert sha256(summ_path) == EXP_WIDTH_SUMMARY_SHA
    summ = json.load(open(summ_path))
    assert summ == {'q6_L42': {'rows': 103729, 'feasible': 88664,
                               'certified': 15065, 'failed': 0}}, summ
    checks.append(f'width partition certs={nwc} feas={len(width_rk)} sha256={EXP_WIDTH_FEAS_SHA}')

    # 5b. width chunk manifest / per-chunk partition
    manifest = json.load(open(os.path.join(WC, 'chunks_manifest.json')))
    assert manifest['source_rows'] == 103729
    chunks = manifest['chunks']
    assert len(chunks) == len(WCHUNK) == 13
    for c, mc in enumerate(chunks):
        assert mc['chunk'] == c
        assert mc['lo'] == 8000 * c and mc['hi'] == min(103729, 8000 * (c + 1))
        assert mc['rows'] == mc['hi'] - mc['lo']
        d = os.path.join(WC, f'chunk_{c:02d}')
        assert sha256(os.path.join(d, 'sharp_feasible_q6_L42.txt')) == mc['input_sha256']
        assert os.path.exists(os.path.join(d, f'chunk_{c:02d}.done'))
        s = json.load(open(os.path.join(d, 'width_lp_summary.json')))['q6_L42']
        expf, expc = WCHUNK[c]
        assert s == {'rows': mc['rows'], 'feasible': expf,
                     'certified': expc, 'failed': 0}, (c, s)
        assert s['feasible'] + s['certified'] == mc['rows']
        assert os.path.getsize(os.path.join(d, 'width_fail_q6_L42.txt')) == 0
        ck_in = set()
        nin = 0
        with open(os.path.join(d, 'sharp_feasible_q6_L42.txt')) as f:
            for line in f:
                if line.strip():
                    ck_in.add(keys_of_line(line)[1]); nin += 1
        assert nin == mc['rows'] == len(ck_in)
        fk = set(); nf = 0
        with open(os.path.join(d, 'width_feasible_q6_L42.txt')) as f:
            for line in f:
                if line.strip():
                    fk.add(keys_of_line(line)[1]); nf += 1
        ck = set(); nc = 0
        with gzip.open(os.path.join(d, 'width_farkas_q6_L42.jsonl.gz'), 'rt') as f:
            for line in f:
                if line.strip():
                    ck.add(rec_key_row(json.loads(line))); nc += 1
        assert len(fk) == nf == expf and len(ck) == nc == expc
        assert fk.isdisjoint(ck) and (fk | ck) == ck_in, c
    assert chunks[0]['lo'] == 0
    for c in range(1, len(chunks)):
        assert chunks[c]['lo'] == chunks[c - 1]['hi']
    assert chunks[-1]['hi'] == 103729
    checks.append(f'width chunks={len(chunks)} ranges_ok')

    # 6. search part slices and part logs
    for rel, exp in sorted(EXP_PART_SHA.items()):
        assert sha256(os.path.join(CELL, rel)) == exp, rel
    for name, exp in sorted(EXP_PART_LOG_SHA.items()):
        assert sha256(os.path.join(MY, 'logs', name)) == exp, name
    wlines = [ln.rstrip('\n') for ln in open(width_feas_path) if ln.strip()]
    assert len(wlines) == 88664
    def linesha(lo, hi):
        h = hashlib.sha256()
        for ln in wlines[lo:hi]:
            h.update((ln + '\n').encode())
        return h.hexdigest()
    assert linesha(0, 44332) == EXP_PART_SHA['search_parts/part1.txt']
    assert linesha(44332, 88664) == EXP_PART_SHA['search_parts/part2.txt']
    assert linesha(44332, 66498) == EXP_PART_SHA['search_parts/part2a.txt']
    assert linesha(66498, 88664) == EXP_PART_SHA['search_parts/part2b.txt']
    del wlines
    checks.append('search part slices exact')

    # 7. exact merged search log + canonical projection
    log_path = os.path.join(CELL, 'search_v7_all.out')
    assert sha256(log_path) == EXP_SEARCH_SHA
    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=6 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    nodes = leaves = valid = found = 0
    nrows_log = 0
    totals = None
    canon_hash = hashlib.sha256()
    with open(log_path) as f:
        for line in f:
            line = line.strip()
            m = row_re.match(line)
            if m:
                idx = int(m.group(1)); nn = int(m.group(2))
                ll = int(m.group(3)); vv = int(m.group(4)); ff = int(m.group(5))
                assert idx == nrows_log, (idx, nrows_log)
                nrows_log += 1
                assert ll == vv == ff == 0
                nodes += nn; leaves += ll; valid += vv; found += ff
                canon_hash.update(f'{idx} {nn} {ll} {vv} {ff}\n'.encode())
                continue
            m = done_re.match(line)
            if m:
                totals = tuple(int(m.group(i)) for i in range(1, 6))
    assert nrows_log == EXP_WIDTH_FEAS, nrows_log
    assert totals == (EXP_WIDTH_FEAS, nodes, 0, 0, 0), (totals, nodes)
    assert nodes == EXP_SEARCH_NODES, nodes
    canon_sha = canon_hash.hexdigest()
    assert canon_sha == EXP_CANON_SHA, canon_sha
    canon_path = os.path.join(CELL, 'search_v7_canonical.txt')
    assert sha256(canon_path) == EXP_CANON_SHA
    checks.append(f'search v7 rows={nrows_log} nodes={nodes} leaves={leaves} valid={valid} found={found} sha256={EXP_SEARCH_SHA}')
    checks.append(f'canonical rows={nrows_log} sha256={canon_sha}')

    for c in checks:
        print('AUDIT', c)
    print('Q6_L42_AUDIT_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

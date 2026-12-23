#!/usr/bin/env python3
"""Exact partition, SHA-256 and search audit for cell (q,|L|)=(5,38).
All checks use exact Python integers, sets and SHA-256; no floating point.

The fixed stages are:
  full 13,310,588 necessary-condition rows
    -> coarse Hilbert/Macaulay LP: 164,475 exact Farkas certificates + 3,464
       surviving keys -> 56,258 LP-survivor rows
    -> sharpened-window stage on chunks c00..c05 (16,400 exact certificates,
       25,794 sharp-feasible rows); rows of c06,c07 (14,064) bypass the
       incomplete sharp stage and go directly to the stronger width LP
    -> width LP on all 39,858 rows: 9,433 exact certificates, 30,425
       width-feasible search rows, 0 failures.
The search stage is checked on every completed chunk; if some chunks are
absent the audit prints SEARCH_PARTIAL with exact residual counts.
"""
import gzip, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')
SCH = os.path.join(CELL, 'sharp_chunks')

EXP = {
 'full_sha': '47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce',
 'full_rows': 13310588,
 'full_keys': 167939,
 'lp_certs': 164475,
 'lp_surv_keys': 3464,
 'lp_rows': 56258,
 'lp_sha': '17078eb1b78a1fa4d0895e8c28024bdeeed23f060e81ba7c825cb952c25e7e5e',
 'farkas_gz_sha': '28e60f9068fd8a60d6957491d170d91cd61b9d2e01ce757b7f230bf5f63fc6a6',
 'survkeys_sha': '8fb1dc6159d2ebaa9fb0535542b9b3e59c448a84b30424fe9a28688dbe750e55',
 'sharp_certs_all8': 18951,
 'sharp_feas_all8': 37307,
 'sharp_certs_c00_c05': 16400,
 'sharp_feas_c00_c05': 25794,
 'sharp_rows_c00_c05': 42194,
 'sharp_chunk_certs': [2955, 4053, 1872, 2306, 3595, 1619, 1552, 999],
 'sharp_chunk_feas': [4078, 2980, 5160, 4726, 3437, 5413, 5480, 6033],
 'bypass_rows': 14064,
 'bypass_sha': '6a5e001851ae807ab8c76a6ff4530d18e7f820df278819ff5dcd3151fb4ca106',
 'width_input_rows': 39858,
 'width_input_sha': 'cee89b6da8dae4928db2dd8534b42787614ff748a81bcf0874e5c2828c69fe83',
 'width_certs': 9433,
 'width_feas': 30425,
 'width_feas_sha': 'a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6',
 'width_certs_gz_sha': '894f20e889ab24209fe32185eff8f0dff51d6a4ad1e63ba14db616b516347707',
 'width_fail_sha': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
}

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def parse_line(line):
    t = tuple(map(int, line.split()))
    assert len(t) == 18, (len(t), line)
    a = t[1:5]
    ps = t[5:8]
    p = (a[0] + 1,) + ps
    aq, m, rho = t[11], t[13], t[15]
    return t, (a, p, aq), (a, p, aq, m, rho)

def rowkey(line):
    return parse_line(line)[2]

def read_rows(path):
    out = []
    with open(path) as f:
        for line in f:
            if line.strip():
                t, lk, rk = parse_line(line)
                out.append((t, lk, rk))
    return out

def read_certs(path):
    out = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line.strip():
                out.append(json.loads(line))
    return out

def cert_key_row(rec):
    a = tuple(rec['alpha']); p = tuple(rec['p'])
    return (a, p, rec['aq'], rec['m'], rec['rho'])

def cert_key_lp(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])

def main():
    checks = []
    # 1-3. Full enumeration, LP partition and LP survivor filter.
    # The heavy 13,310,588-row pass is done by the exact integer C++ helper
    # audit_keys; Python checks the 164,475 + 3,464 keys and exact SHAs.
    import subprocess, tempfile, shutil
    full_path = os.path.join(CELL, 'sigs_q5_L38.txt')
    lp_path = os.path.join(CELL, 'sigs_q5_L38_lp_surv.txt')
    scratch = os.path.join(MY, '.scratch')
    os.makedirs(scratch, exist_ok=True)
    tmpd = tempfile.mkdtemp(dir=scratch)
    try:
        # full file size/count/SHA
        full_sha = sha256(full_path)
        assert full_sha == EXP['full_sha'], full_sha
        with open(full_path, 'rb') as f:
            nfull = sum(1 for _ in f)  # newline-terminated rows
        assert nfull == EXP['full_rows'], nfull
        # survkeys and farkas
        assert sha256(os.path.join(CELL, 'farkas_q5_L38.jsonl.gz')) == EXP['farkas_gz_sha']
        assert sha256(os.path.join(CELL, 'survkeys_q5_L38.jsonl')) == EXP['survkeys_sha']
        surv = [json.loads(l) for l in open(os.path.join(CELL, 'survkeys_q5_L38.jsonl')) if l.strip()]
        assert all('fail' not in r for r in surv), 'LP generator reported failed key'
        surv_keys = set(cert_key_lp(r) for r in surv)
        assert len(surv) == len(surv_keys) == EXP['lp_surv_keys'], (len(surv), len(surv_keys))
        farkas = read_certs(os.path.join(CELL, 'farkas_q5_L38.jsonl.gz'))
        cert_keys = set(cert_key_lp(r) for r in farkas)
        assert len(farkas) == len(cert_keys) == EXP['lp_certs'], (len(farkas), len(cert_keys))
        assert surv_keys.isdisjoint(cert_keys)
        def pack(a, p, aq):
            vals = [a[0], a[1], a[2], a[3], p[1], p[2], p[3], aq]
            assert all(0 <= v < 256 for v in vals), vals
            k = 0
            for i, v in enumerate(vals):
                k |= v << (8 * i)
            return k
        surv_packed = os.path.join(tmpd, 'survkeys_packed.txt')
        with open(surv_packed, 'w') as f:
            for a, pp, aq in sorted(surv_keys):
                f.write(str(pack(a, pp, aq)) + '\n')
        unique_out = os.path.join(tmpd, 'unique_keys.txt')
        out = subprocess.run([os.path.join(HERE, 'audit_keys'), full_path, lp_path,
                              surv_packed, unique_out],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, check=True).stdout
        kv = {}
        for line in out.strip().splitlines():
            k, v = line.split()
            kv[k] = int(v)
        assert kv['FULL_ROWS'] == EXP['full_rows'], kv
        assert kv['FULL_DISTINCT_KEYS'] == EXP['full_keys'], kv
        assert kv['SURV_KEYS'] == EXP['lp_surv_keys'], kv
        assert kv['LP_KEPT'] == EXP['lp_rows'], kv
        assert kv['LP_FILTER_EXACT'] == 1, kv
        full_keys_packed = set(int(l) for l in open(unique_out) if l.strip())
        assert len(full_keys_packed) == EXP['full_keys']
        cert_packed = set(pack(a, pp, aq) for a, pp, aq in cert_keys)
        surv_packed_set = set(pack(a, pp, aq) for a, pp, aq in surv_keys)
        assert cert_packed.isdisjoint(surv_packed_set)
        assert (cert_packed | surv_packed_set) == full_keys_packed
        assert len(farkas) == len(cert_keys) == EXP['lp_certs']
        assert len(surv) == len(surv_keys) == EXP['lp_surv_keys']
        checks.append(f"full rows={nfull} keys={EXP['full_keys']} sha256={full_sha}")
        checks.append(f"LP partition cert_keys={len(cert_keys)} surv_keys={len(surv_keys)} total={EXP['full_keys']}")
        lp_rows = read_rows(lp_path)
        assert len(lp_rows) == EXP['lp_rows'], len(lp_rows)
        lp_sha = sha256(lp_path)
        assert lp_sha == EXP['lp_sha'], lp_sha
        checks.append(f"LP survivor rows={len(lp_rows)} filter_exact=True sha256={lp_sha}")
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)

    # 4. Sharp stage c00..c07 partition (all 8 chunks complete)
    sharp_cert_keys = set()      # c00..c05 only (used in global partition)
    sharp_feas_keys = set()      # c00..c05 only
    sharp67_cert_keys = set()    # c06..c07 (cross-checked against width)
    sharp_feas_rows = []
    c_total_certs = c_total_feas = 0
    all_chunks_rows = []
    for c in range(8):
        tag = f'{c:02d}'
        cpath = os.path.join(SCH, f'chunk_{tag}.txt')
        chunk_rows = [rowkey(l) for l in open(cpath) if l.strip()]
        all_chunks_rows.extend(open(cpath).readlines())
        assert len(set(chunk_rows)) == len(chunk_rows)
        feas_path = os.path.join(SCH, f'q5_L38_c{tag}_sharp_feasible.txt')
        cert_path = os.path.join(SCH, f'q5_L38_c{tag}_sharp_farkas.jsonl.gz')
        feas = [rowkey(l) for l in open(feas_path) if l.strip()]
        certs = [cert_key_row(r) for r in read_certs(cert_path)]
        assert len(feas) == len(set(feas)) == EXP['sharp_chunk_feas'][c]
        assert len(certs) == len(set(certs)) == EXP['sharp_chunk_certs'][c]
        assert set(feas).isdisjoint(set(certs))
        assert set(feas) | set(certs) == set(chunk_rows)
        if c <= 5:
            sharp_cert_keys |= set(certs)
            sharp_feas_keys |= set(feas)
            sharp_feas_rows.extend([l for l in open(feas_path) if l.strip()])
        else:
            sharp67_cert_keys |= set(certs)
        c_total_certs += len(certs); c_total_feas += len(feas)
    assert all_chunks_rows == open(lp_path).readlines()
    assert len(sharp_cert_keys) == EXP['sharp_certs_c00_c05'], len(sharp_cert_keys)
    assert len(sharp_feas_keys) == EXP['sharp_feas_c00_c05'], len(sharp_feas_keys)
    assert c_total_certs == EXP['sharp_certs_all8'] and c_total_feas == EXP['sharp_feas_all8']
    assert len(sharp67_cert_keys) == 2551 and len(sharp_cert_keys) + 2551 == EXP['sharp_certs_all8']
    checks.append(f"sharp all8 certs={c_total_certs} feas={c_total_feas} chunks_rows={len(all_chunks_rows)}")
    checks.append(f"sharp c00..c05 certs={len(sharp_cert_keys)} feas={len(sharp_feas_keys)}")

    # 5. Width input composition (sharp feasible c00..c05 + chunk06 + chunk07)
    width_in_path = os.path.join(CELL, 'sharp_feasible_q5_L38.txt')
    width_in = open(width_in_path).readlines()
    expected_in = sharp_feas_rows + open(os.path.join(SCH, 'chunk_06.txt')).readlines() + open(os.path.join(SCH, 'chunk_07.txt')).readlines()
    assert width_in == expected_in
    assert len(width_in) == EXP['width_input_rows']
    assert sha256(width_in_path) == EXP['width_input_sha']
    bypass_path = os.path.join(CELL, 'sharp_bypass_c06_c07_q5_L38.txt')
    assert open(bypass_path).readlines() == open(os.path.join(SCH, 'chunk_06.txt')).readlines() + open(os.path.join(SCH, 'chunk_07.txt')).readlines()
    assert sum(1 for l in open(bypass_path) if l.strip()) == EXP['bypass_rows']
    assert sha256(bypass_path) == EXP['bypass_sha']
    width_in_keys = set(rowkey(l) for l in width_in)
    assert len(width_in_keys) == len(width_in)

    # 6. Width partition
    assert sha256(os.path.join(CELL, 'width_feasible_q5_L38.txt')) == EXP['width_feas_sha']
    assert sha256(os.path.join(CELL, 'width_farkas_q5_L38.jsonl.gz')) == EXP['width_certs_gz_sha']
    assert sha256(os.path.join(CELL, 'width_fail_q5_L38.txt')) == EXP['width_fail_sha']
    width_feas = read_rows(os.path.join(CELL, 'width_feasible_q5_L38.txt'))
    width_feas_keys = set(rk for _, _, rk in width_feas)
    assert len(width_feas) == len(width_feas_keys) == EXP['width_feas']
    width_certs = read_certs(os.path.join(CELL, 'width_farkas_q5_L38.jsonl.gz'))
    width_cert_keys = set(cert_key_row(r) for r in width_certs)
    assert len(width_certs) == len(width_cert_keys) == EXP['width_certs']
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (width_cert_keys | width_feas_keys) == width_in_keys
    # Sharp c06/c07 certificates must be a subset of the stronger width
    # certificates, and none may be width-feasible.
    assert sharp67_cert_keys <= width_cert_keys
    assert sharp67_cert_keys.isdisjoint(width_feas_keys)
    checks.append(f"width partition certs={len(width_cert_keys)} feas={len(width_feas)} sha256={EXP['width_feas_sha']}")
    checks.append(f"sharp c06/c07 certs={len(sharp67_cert_keys)} subset of width certs (0 overlap with feasible)")

    # 7. Global partition of all 56,258 LP survivor rows
    lp_row_keys = set(rk for _, _, rk in lp_rows)
    assert len(lp_row_keys) == EXP['lp_rows']
    assert sharp_cert_keys.isdisjoint(width_cert_keys)
    assert sharp_cert_keys.isdisjoint(width_feas_keys)
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (sharp_cert_keys | width_cert_keys | width_feas_keys) == lp_row_keys
    assert len(sharp_cert_keys) + len(width_cert_keys) + len(width_feas_keys) == EXP['lp_rows']
    checks.append(f"global partition sharp_certs={len(sharp_cert_keys)} + width_certs={len(width_cert_keys)} + width_feas={len(width_feas_keys)} = {EXP['lp_rows']}")

    # 8. Exact identity checks on every search row
    for t, lk, rk in width_feas:
        L, a, p = t[0], t[1:5], lk[1]
        ps = t[5:8]
        n, D, delta, aq, pq, m, e, rho = t[8], t[9], t[10], t[11], t[12], t[13], t[14], t[15]
        H = 1 + sum(a)
        assert L == 38
        assert L == 5 + 4 * a[0] + 3 * a[1] + 2 * a[2] + a[3]
        assert delta == 3 * a[0] + 2 * a[1] + a[2]
        assert m == H + aq + pq
        assert e == n + pq
        assert n == sum(p)
        assert D == (a[1] - ps[0]) + (a[2] - ps[1]) + (a[3] - ps[2])
        rstar = m - 1 - rho
        assert a[0] <= rstar
        assert 0 <= rho <= m - 2
    checks.append("exact identities checked on all width-feasible rows")

    # 9. Search chunks (complete or partial)
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split()
        i = int(tok[0])
        vals = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256'])
    nch = len(manifest)
    assert sorted(manifest) == list(range(nch))
    all_rows = []
    for i in range(nch):
        p = os.path.join(CH, f'chunk_{i:03d}.txt')
        assert sha256(p) == manifest[i][3], ('chunk sha', i)
        chunk_lines = open(p).readlines()
        st, en, nr, h = manifest[i]
        assert len(chunk_lines) == nr and st + nr == en
        if i == 0: assert st == 0
        all_rows.extend(chunk_lines)
    assert all_rows == open(os.path.join(CELL, 'width_feasible_q5_L38.txt')).readlines()
    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    canonical = []
    log_lines = []
    nodes = leaves = valid = found = 0
    residual_chunks = []
    residual_rows = 0
    completed = 0
    for i in range(nch):
        st, en, nr, h = manifest[i]
        out = os.path.join(CH, f'chunk_{i:03d}.out')
        if not (os.path.exists(out) and 'DONE ' in open(out).read()):
            residual_chunks.append(i); residual_rows += nr; continue
        completed += 1
        seen = 0; cn = cl = cv = cf = 0; done = None
        for line in open(out):
            line = line.strip()
            mm = row_re.match(line)
            if mm:
                assert int(mm.group(1)) == seen
                nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
                gidx = st + seen
                canonical.append(f'{gidx} {nn} {ll} {vv} {ff}\n')
                log_lines.append(f'ROW {gidx} nodes={nn} leaves={ll} valid={vv} found={ff} t={mm.group(6)}\n')
                seen += 1; cn += nn; cl += ll; cv += vv; cf += ff
                continue
            md = done_re.match(line)
            if md:
                done = tuple(int(md.group(j)) for j in range(1, 6))
        assert seen == nr, (i, seen, nr)
        assert done == (nr, cn, cl, cv, cf), (i, done, nr, cn, cl, cv, cf)
        nodes += cn; leaves += cl; valid += cv; found += cf
    assert valid == 0 and found == 0, (valid, found)
    checks.append(f"search completed_chunks={completed}/{nch} rows={sum(manifest[i][2] for i in range(nch))-residual_rows} nodes={nodes} leaves={leaves} valid={valid} found={found} residual_chunks={len(residual_chunks)} residual_rows={residual_rows}")
    if completed == nch:
        cpath = os.path.join(CELL, 'search_v7_canonical.txt')
        lpath = os.path.join(CELL, 'search_v7_all.out')
        assert open(cpath).readlines() == canonical
        log_txt = open(lpath).read()
        assert 'DONE q=5 rows=' + str(EXP['width_feas']) in log_txt
        checks.append(f"search COMPLETE canonical_sha256={sha256(cpath)} log_sha256={sha256(lpath)}")
    for c in checks:
        print('AUDIT', c)
    if completed == nch:
        print('Q5_L38_AUDIT_PASSED SEARCH_COMPLETE')
    else:
        print(f'Q5_L38_AUDIT_PASSED SEARCH_PARTIAL completed={completed} residual_chunks={len(residual_chunks)} residual_rows={residual_rows} residual_nodes_so_far={nodes}')
        print('RESIDUAL_CHUNKS', ','.join(map(str, residual_chunks[:50])), ('...' if len(residual_chunks) > 50 else ''))
    return 0

if __name__ == '__main__':
    sys.exit(main())

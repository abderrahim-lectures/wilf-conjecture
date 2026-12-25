#!/usr/bin/env python3
"""Exact partition, SHA-256 and search audit for cell (q,|L|)=(5,39).
All checks use exact Python integers, sets and SHA-256; no floating point.

Chain:
  full 17,931,541 necessary-condition rows
    -> coarse Hilbert/Macaulay LP: 205,271 exact Farkas certificates +
       4,251 surviving keys -> 71,262 LP-survivor rows
    -> sharpened-window stage on all 8 chunks c00..c07: 23,238 exact
       certificates + 48,024 sharp-feasible rows
    -> width LP on all 48,024 sharp-feasible rows: 8,812 exact certificates
       + 39,212 width-feasible exact-search rows, 0 failures.
The search stage is checked on every completed chunk; if some chunks are
absent the audit prints SEARCH_PARTIAL with exact residual counts and the
canonical partial SHA over the completed rows.
"""
import gzip, hashlib, json, os, re, subprocess, sys, tempfile, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q5_L39')
CH = os.path.join(CELL, 'search_chunks')
SCH = os.path.join(CELL, 'sharp_chunks')

EXP = {
 'full_sha': '7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75',
 'full_rows': 17931541,
 'full_keys': 209522,
 'lp_certs': 205271,
 'lp_surv_keys': 4251,
 'lp_rows': 71262,
 'lp_sha': '4050c7da105c06e0a65c8b66215dc6a2b9107048e84913876e3b7aba73495c88',
 'farkas_gz_sha': '15f3d0f08bf85b89d9d81343b63356fb81580507505868cbb6773fd708b7152d',
 'survkeys_sha': '2ba52f25f50fd6776f4690de3501f8ebd8a70013158e05750968ad7a67abb5fc',
 'sharp_certs_all8': 23238,
 'sharp_feas_all8': 48024,
 'sharp_chunk_certs': [3725, 4947, 2293, 3521, 4204, 1577, 1948, 1023],
 'sharp_chunk_feas': [5183, 3961, 6615, 5387, 4704, 7331, 6959, 7884],
 'sharp_feasible_sha': 'e79d09a038b6ea920a7d70927de6c50113ef7799841cd00fe92687decec07c93',
 'width_input_rows': 48024,
 'width_input_sha': 'e79d09a038b6ea920a7d70927de6c50113ef7799841cd00fe92687decec07c93',
 'width_certs': 8812,
 'width_feas': 39212,
 'width_feas_sha': 'f3092cae0a27e5785c7a23f34bcd99381bb7048b7da433c553422ae96319bcbe',
 'width_certs_gz_sha': 'a3294777178631241e9bc047553f8da3ac3d0adb10f3fbe7b0e613bd76b8d9ac',
 'width_fail_sha': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
 'search_old_chunks': 535,
 'search_old_chunk_rows': 25,
 'search_fine_chunks': 25837,
 'search_total_chunks': 26372,
}

# Pinned final search wall (updated once the wall-budgeted search stops).
SEARCH_EXP = {
 'completed_chunks': 425,
 'completed_rows': 10625,
 'nodes': 1564396032,
 'residual_chunks': 1144,
 'residual_rows': 28587,
 'canonical_partial_sha256': '08bef08e969815541ae56066973a8d84f1e3fb1d314017aeff987c226834ee55',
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


def read_rows(path):
    out = []
    with open(path) as f:
        for line in f:
            if line.strip():
                out.append(parse_line(line))
    return out


def read_certs(path):
    out = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line.strip():
                out.append(json.loads(line))
    return out


def cert_key_row(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def cert_key_lp(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])


def main():
    checks = []
    # 1-3. Full enumeration, LP partition and LP survivor filter.
    full_path = os.path.join(CELL, 'sigs_q5_L39.txt')
    lp_path = os.path.join(CELL, 'sigs_q5_L39_lp_surv.txt')
    scratch = os.path.join(MY, '.scratch')
    os.makedirs(scratch, exist_ok=True)
    tmpd = tempfile.mkdtemp(dir=scratch)
    try:
        full_sha = sha256(full_path)
        assert full_sha == EXP['full_sha'], full_sha
        with open(full_path, 'rb') as f:
            nfull = sum(1 for _ in f)
        assert nfull == EXP['full_rows'], nfull
        assert sha256(os.path.join(CELL, 'farkas_q5_L39.jsonl.gz')) == EXP['farkas_gz_sha']
        assert sha256(os.path.join(CELL, 'survkeys_q5_L39.jsonl')) == EXP['survkeys_sha']
        surv = [json.loads(l) for l in open(os.path.join(CELL, 'survkeys_q5_L39.jsonl')) if l.strip()]
        assert all('fail' not in r for r in surv), 'LP generator reported failed key'
        surv_keys = set(cert_key_lp(r) for r in surv)
        assert len(surv) == len(surv_keys) == EXP['lp_surv_keys'], (len(surv), len(surv_keys))
        farkas = read_certs(os.path.join(CELL, 'farkas_q5_L39.jsonl.gz'))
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
        lp_sha = sha256(lp_path)
        assert lp_sha == EXP['lp_sha'], lp_sha
        lp_rows = read_rows(lp_path)
        assert len(lp_rows) == EXP['lp_rows'], len(lp_rows)
        checks.append(f"LP survivor rows={len(lp_rows)} filter_exact=True sha256={lp_sha}")
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)

    # 4. Sharp stage on all 8 chunks c00..c07: exact partition of LP survivors
    sman = {}
    for ln in open(os.path.join(SCH, 'chunks_manifest.txt')):
        tok = ln.split()
        vals = dict(x.split('=') for x in tok[1:])
        sman[int(tok[0])] = (int(vals['start']), int(vals['end']),
                             int(vals['rows']), vals['sha256'])
    assert sorted(sman) == list(range(8))
    sharp_cert_keys = set()
    sharp_feas_keys = set()
    sharp_feas_rows = []
    all_chunks_rows = []
    c_total_certs = c_total_feas = 0
    for c in range(8):
        tag = f'{c:02d}'
        cpath = os.path.join(SCH, f'chunk_{tag}.txt')
        assert sha256(cpath) == sman[c][3], ('sharp chunk sha', c)
        chunk_lines = open(cpath).readlines()
        assert len(chunk_lines) == sman[c][2]
        chunk_rows = [parse_line(l)[2] for l in chunk_lines]
        all_chunks_rows.extend(chunk_lines)
        assert len(set(chunk_rows)) == len(chunk_rows)
        feas_path = os.path.join(SCH, f'q5_L39_c{tag}_sharp_feasible.txt')
        cert_path = os.path.join(SCH, f'q5_L39_c{tag}_sharp_farkas.jsonl.gz')
        feas_lines = [l for l in open(feas_path) if l.strip()]
        feas = [parse_line(l)[2] for l in feas_lines]
        certs = [cert_key_row(r) for r in read_certs(cert_path)]
        assert len(feas) == len(set(feas)) == EXP['sharp_chunk_feas'][c]
        assert len(certs) == len(set(certs)) == EXP['sharp_chunk_certs'][c]
        assert set(feas).isdisjoint(set(certs))
        assert set(feas) | set(certs) == set(chunk_rows)
        sharp_cert_keys |= set(certs)
        sharp_feas_keys |= set(feas)
        sharp_feas_rows.extend(feas_lines)
        c_total_certs += len(certs); c_total_feas += len(feas)
    assert all_chunks_rows == open(lp_path).readlines()
    assert len(sharp_cert_keys) == EXP['sharp_certs_all8'], len(sharp_cert_keys)
    assert len(sharp_feas_keys) == EXP['sharp_feas_all8'], len(sharp_feas_keys)
    assert c_total_certs == EXP['sharp_certs_all8'] and c_total_feas == EXP['sharp_feas_all8']
    checks.append(f"sharp all8 certs={c_total_certs} feas={c_total_feas} chunks_rows={len(all_chunks_rows)}")

    # 5. Width input composition (all sharp-feasible rows of c00..c07)
    width_in_path = os.path.join(CELL, 'sharp_feasible_q5_L39.txt')
    width_in = open(width_in_path).readlines()
    assert width_in == sharp_feas_rows
    assert len(width_in) == EXP['width_input_rows']
    assert sha256(width_in_path) == EXP['width_input_sha']
    assert sha256(width_in_path) == EXP['sharp_feasible_sha']
    width_in_keys = set(parse_line(l)[2] for l in width_in)
    assert len(width_in_keys) == len(width_in)

    # 6. Width partition
    assert sha256(os.path.join(CELL, 'width_feasible_q5_L39.txt')) == EXP['width_feas_sha']
    assert sha256(os.path.join(CELL, 'width_farkas_q5_L39.jsonl.gz')) == EXP['width_certs_gz_sha']
    assert sha256(os.path.join(CELL, 'width_fail_q5_L39.txt')) == EXP['width_fail_sha']
    width_feas = read_rows(os.path.join(CELL, 'width_feasible_q5_L39.txt'))
    width_feas_keys = set(rk for _, _, rk in width_feas)
    assert len(width_feas) == len(width_feas_keys) == EXP['width_feas']
    width_certs = read_certs(os.path.join(CELL, 'width_farkas_q5_L39.jsonl.gz'))
    width_cert_keys = set(cert_key_row(r) for r in width_certs)
    assert len(width_certs) == len(width_cert_keys) == EXP['width_certs']
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (width_cert_keys | width_feas_keys) == width_in_keys
    checks.append(f"width partition certs={len(width_cert_keys)} feas={len(width_feas)} sha256={EXP['width_feas_sha']}")

    # 7. Global partition of all 71,262 LP survivor rows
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
        assert L == 39
        assert L == 5 + 4 * a[0] + 3 * a[1] + 2 * a[2] + a[3]
        assert delta == 3 * a[0] + 2 * a[1] + a[2]
        assert m == H + aq + pq
        assert e == n + pq
        assert n == sum(p)
        assert D == (a[1] - ps[0]) + (a[2] - ps[1]) + (a[3] - ps[2])
        rstar = m - 1 - rho
        assert a[0] <= rstar
        assert 0 <= rho <= m - 2
        dq = m - pq
        W0 = n * L - 5 * dq + rho
        W = W0 + pq * (L - 5)
        assert W < 0, (t, W)
    checks.append("exact identities checked on all width-feasible rows")

    # 9. Search chunks (complete or partial)
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split()
        i = int(tok[0])
        vals = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256'])
    nch = len(manifest)
    assert nch == EXP['search_total_chunks'], nch
    assert sorted(manifest) == list(range(nch))
    all_rows = []
    for i in range(nch):
        p = os.path.join(CH, f'chunk_{i:04d}.txt')
        assert sha256(p) == manifest[i][3], ('chunk sha', i)
        chunk_lines = open(p).readlines()
        st, en, nr, h = manifest[i]
        assert len(chunk_lines) == nr and st + nr == en
        if i == 0:
            assert st == 0
        if i < EXP['search_old_chunks']:
            assert nr == EXP['search_old_chunk_rows'], (i, nr)
        else:
            assert nr == 1, (i, nr)
        all_rows.extend(chunk_lines)
    assert len(all_rows) == len(width_feas)
    assert all_rows == open(os.path.join(CELL, 'width_feasible_q5_L39.txt')).readlines()
    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    canonical = []
    nodes = leaves = valid = found = 0
    completed_rows = 0
    residual_chunks = []
    residual_rows = 0
    completed = 0
    for i in range(nch):
        st, en, nr, h = manifest[i]
        out = os.path.join(CH, f'chunk_{i:04d}.out')
        if not (os.path.exists(out) and any(l.strip().startswith('DONE ') for l in open(out))):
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
                seen += 1; cn += nn; cl += ll; cv += vv; cf += ff
                continue
            md = done_re.match(line)
            if md:
                done = tuple(int(md.group(j)) for j in range(1, 6))
        assert seen == nr, (i, seen, nr)
        assert done == (nr, cn, cl, cv, cf), (i, done, nr, cn, cl, cv, cf)
        assert cl == 0 and cv == 0 and cf == 0, (i, cl, cv, cf)
        nodes += cn; leaves += cl; valid += cv; found += cf
        completed_rows += nr
    assert valid == 0 and found == 0, (valid, found)
    cpath = os.path.join(CELL, 'search_partial_canonical.txt')
    assert open(cpath).readlines() == canonical
    psha = sha256(cpath)
    assert completed == SEARCH_EXP['completed_chunks'], (completed, SEARCH_EXP['completed_chunks'])
    assert completed_rows == SEARCH_EXP['completed_rows'], (completed_rows, SEARCH_EXP['completed_rows'])
    assert nodes == SEARCH_EXP['nodes'], (nodes, SEARCH_EXP['nodes'])
    assert len(residual_chunks) == SEARCH_EXP['residual_chunks'], (len(residual_chunks), SEARCH_EXP['residual_chunks'])
    assert residual_rows == SEARCH_EXP['residual_rows'], (residual_rows, SEARCH_EXP['residual_rows'])
    assert completed_rows + residual_rows == EXP['width_feas']
    assert psha == SEARCH_EXP['canonical_partial_sha256'], (psha, SEARCH_EXP['canonical_partial_sha256'])
    # residual chunk list matches saved file
    rfile = os.path.join(CELL, 'search_residual_chunks.txt')
    rtxt = open(rfile).read().strip()
    saved_res = [int(x) for x in rtxt.split(',')] if rtxt else []
    assert saved_res == residual_chunks, 'residual chunk file mismatch'
    # summary json agrees
    summ = json.load(open(os.path.join(CELL, 'search_partial_summary.json')))
    assert summ['total_chunks'] == nch
    assert summ['completed_chunks'] == completed
    assert summ['completed_rows'] == completed_rows
    assert summ['residual_chunks'] == len(residual_chunks)
    assert summ['residual_rows'] == residual_rows
    assert summ['nodes'] == nodes
    assert summ['leaves'] == 0 and summ['valid'] == 0 and summ['found'] == 0
    assert summ['canonical_partial_sha256'] == psha
    assert summ['total_width_feasible_rows'] == EXP['width_feas']
    checks.append(f"search completed_chunks={completed}/{nch} rows={completed_rows} nodes={nodes} leaves={leaves} valid={valid} found={found} residual_chunks={len(residual_chunks)} residual_rows={residual_rows} canonical_partial_sha256={psha}")
    if completed == nch:
        vp = os.path.join(CELL, 'search_v7_canonical.txt')
        lp2 = os.path.join(CELL, 'search_v7_all.out')
        assert open(vp).readlines() == canonical
        assert 'DONE q=5 rows=' + str(EXP['width_feas']) in open(lp2).read()
        checks.append(f"search COMPLETE canonical_sha256={sha256(vp)} log_sha256={sha256(lp2)}")
    for c in checks:
        print('AUDIT', c)
    if completed == nch:
        print('Q5_L39_AUDIT_PASSED SEARCH_COMPLETE')
    else:
        print(f'Q5_L39_AUDIT_PASSED SEARCH_PARTIAL completed={completed} residual_chunks={len(residual_chunks)} residual_rows={residual_rows} residual_nodes_so_far={nodes}')
    return 0


if __name__ == '__main__':
    sys.exit(main())

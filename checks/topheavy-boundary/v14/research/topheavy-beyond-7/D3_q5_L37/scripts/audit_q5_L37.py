#!/usr/bin/env python3
"""Exact partition, SHA-256 and search-total audit for cell (q,|L|)=(5,36).
All checks are integer/set/SHA-256 operations; no floating point.
Matches the structure of .ultramath/smxy17cya/m1/scripts/audit_q5_L35_fast.py.
"""
import gzip, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q5_L37')
CH = os.path.join(CELL, 'search_chunks')
NCH = 94

EXP = {
 'full_sha': '6137969dc6912c3242bef9f3c6434403714b24ebb8a8e63b2b497885da823a50',
 'full_rows': 9799395,
 'full_keys': 133827,
 'lp_certs': 130963,
 'surv_keys': 2864,
 'lp_rows': 43649,
 'lp_sha': '3314fa90aca3326961da7001c401871ca75e1d1a6f668fd639a36b76ba29d7f1',
 'sharp_certs': 14893,
 'sharp_feas': 28756,
 'sharp_sha': 'f26d6068b6c80f4f2f99edff37dcf7e63430cf3e1b708a1c9e285984f3c2595a',
 'width_certs': 5389,
 'width_feas': 23367,
 'width_sha': '31feb65895b5d1ac32e544f57a74186b7cb5b1ca41e9e23e9293185cc3f35e78',
 'search_nodes': 2032063168,
 'canonical_sha': '3323cca2c0b2e7dab2fa0c4e0c744677af68af5e75b23c700e6007d4fa7d4172',
 'log_sha': '66f1b1a35ffaad72cdcfa2d7c8517537fd71d7d476842813362aabac7d7279fe',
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
    rows = []
    with open(path) as f:
        for line in f:
            if line.strip():
                t, lk, rk = parse_line(line)
                rows.append((t, lk, rk))
    return rows


def read_jsonl(path):
    out = []
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as f:
        for line in f:
            if line.strip():
                out.append(json.loads(line))
    return out


def cert_key_lp(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])


def cert_key_row(rec):
    a = tuple(rec['alpha']); p = tuple(rec['p'])
    return (a, p, rec['aq'], rec['m'], rec['rho'])


def main():
    checks = []
    # 1. Full enumeration: count, sha, distinct LP keys
    full_path = os.path.join(CELL, 'sigs_q5_L37.txt')
    full_keys = set()
    nfull = 0
    with open(full_path) as f:
        for line in f:
            if not line.strip():
                continue
            t, lk, rk = parse_line(line)
            full_keys.add(lk)
            nfull += 1
    full_sha = sha256(full_path)
    assert nfull == EXP['full_rows'], nfull
    assert full_sha == EXP['full_sha'], full_sha
    assert len(full_keys) == EXP['full_keys'], len(full_keys)
    checks.append(f"full rows={nfull} keys={len(full_keys)} sha256={full_sha}")

    # 2. LP partition
    surv = read_jsonl(os.path.join(CELL, 'survkeys_q5_L37.jsonl'))
    surv_keys = set(cert_key_lp(r) for r in surv)
    assert len(surv) == len(surv_keys) == EXP['surv_keys'], (len(surv), len(surv_keys))
    farkas = read_jsonl(os.path.join(CELL, 'farkas_q5_L37.jsonl.gz'))
    cert_keys = set(cert_key_lp(r) for r in farkas)
    assert len(farkas) == len(cert_keys) == EXP['lp_certs'], (len(farkas), len(cert_keys))
    assert surv_keys.isdisjoint(cert_keys)
    assert (surv_keys | cert_keys) == full_keys
    checks.append(f"LP partition cert_keys={len(cert_keys)} surv_keys={len(surv_keys)} total={len(full_keys)}")

    # 3. LP survivor rows are exactly the full-file filter in original order
    lp_path = os.path.join(CELL, 'sigs_q5_L37_lp_surv.txt')
    lp_rows = read_rows(lp_path)
    assert len(lp_rows) == EXP['lp_rows'], len(lp_rows)
    filtered = []
    with open(full_path) as f:
        for line in f:
            if not line.strip():
                continue
            t, lk, rk = parse_line(line)
            if lk in surv_keys:
                filtered.append((t, lk, rk))
    assert filtered == lp_rows
    lp_sha = sha256(lp_path)
    assert lp_sha == EXP['lp_sha'], lp_sha
    checks.append(f"LP survivor rows={len(lp_rows)} sha256={lp_sha}")

    # 4. Sharpened-window partition
    sharp_feas_path = os.path.join(CELL, 'sharp_feasible_q5_L37.txt')
    sharp_feas = read_rows(sharp_feas_path)
    sharp_certs = read_jsonl(os.path.join(CELL, 'sharp_farkas_q5_L37.jsonl.gz'))
    sharp_cert_keys = set(cert_key_row(r) for r in sharp_certs)
    assert len(sharp_certs) == len(sharp_cert_keys) == EXP['sharp_certs']
    sharp_feas_keys = set(rk for _, _, rk in sharp_feas)
    assert len(sharp_feas) == len(sharp_feas_keys) == EXP['sharp_feas']
    assert sharp_cert_keys.isdisjoint(sharp_feas_keys)
    assert (sharp_cert_keys | sharp_feas_keys) == set(rk for _, _, rk in lp_rows)
    sharp_sha = sha256(sharp_feas_path)
    assert sharp_sha == EXP['sharp_sha'], sharp_sha
    checks.append(f"sharp partition certs={len(sharp_cert_keys)} feas={len(sharp_feas)} sha256={sharp_sha}")

    # 5. Width partition
    width_feas_path = os.path.join(CELL, 'width_feasible_q5_L37.txt')
    width_feas = read_rows(width_feas_path)
    width_certs = read_jsonl(os.path.join(CELL, 'width_farkas_q5_L37.jsonl.gz'))
    width_cert_keys = set(cert_key_row(r) for r in width_certs)
    assert len(width_certs) == len(width_cert_keys) == EXP['width_certs']
    width_feas_keys = set(rk for _, _, rk in width_feas)
    assert len(width_feas) == len(width_feas_keys) == EXP['width_feas']
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (width_cert_keys | width_feas_keys) == sharp_feas_keys
    width_sha = sha256(width_feas_path)
    assert width_sha == EXP['width_sha'], width_sha
    checks.append(f"width partition certs={len(width_cert_keys)} feas={len(width_feas)} sha256={width_sha}")

    # 5b. Exact identity checks on every search row
    for t, lk, rk in width_feas:
        L, a, p = t[0], t[1:5], lk[1]
        ps = t[5:8]
        n, D, delta, aq, pq, m, e, rho = t[8], t[9], t[10], t[11], t[12], t[13], t[14], t[15]
        H = 1 + sum(a)
        assert L == 5 + 4 * a[0] + 3 * a[1] + 2 * a[2] + a[3]
        assert delta == 3 * a[0] + 2 * a[1] + a[2]
        assert m == H + aq + pq
        assert e == n + pq
        assert n == sum(p)
        assert D == (a[1] - ps[0]) + (a[2] - ps[1]) + (a[3] - ps[2])
        rstar = m - 1 - rho
        assert a[0] <= rstar
        assert 0 <= rho <= m - 2

    # 6. Search chunks and totals
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split()
        i = int(tok[0]); st = int(tok[1].split('=')[1]); en = int(tok[2].split('=')[1])
        nr = int(tok[3].split('=')[1]); h = tok[4].split('=')[1]
        manifest[i] = (st, en, nr, h)
    all_rows = []
    for i in range(NCH):
        p = os.path.join(CH, f'chunk_{i:02d}.txt')
        assert sha256(p) == manifest[i][3], ('chunk sha', i)
        all_rows.extend(open(p).readlines())
    assert all_rows == open(width_feas_path).readlines()
    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    seen_global = set(); nodes = leaves = valid = found = 0
    canonical = []
    for i in range(NCH):
        st, en, nr, h = manifest[i]
        out = os.path.join(CH, f'chunk_{i:02d}.out')
        seen = 0; cn = cl = cv = cf = 0; done = None
        for line in open(out):
            line = line.strip()
            mm = row_re.match(line)
            if mm:
                assert int(mm.group(1)) == seen
                nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
                gidx = st + seen
                assert gidx not in seen_global
                seen_global.add(gidx)
                canonical.append(f'{gidx} {nn} {ll} {vv} {ff}\n')
                seen += 1; cn += nn; cl += ll; cv += vv; cf += ff
                continue
            md = done_re.match(line)
            if md:
                done = tuple(int(md.group(j)) for j in range(1, 6))
        assert seen == nr and done == (nr, cn, cl, cv, cf), (i, seen, done)
        nodes += cn; leaves += cl; valid += cv; found += cf
    assert len(seen_global) == EXP['width_feas']

    # canonical/log hash checks against saved files
    canon_path = os.path.join(CELL, 'search_v7_canonical.txt')
    log_path = os.path.join(CELL, 'search_v7_all.out')
    assert open(canon_path).readlines() == canonical
    canon_sha = sha256(canon_path)
    log_sha = sha256(log_path)
    assert canon_sha == EXP['canonical_sha'], canon_sha
    assert log_sha == EXP['log_sha'], log_sha
    assert nodes == EXP['search_nodes'], nodes
    assert leaves == 0 and valid == 0 and found == 0, (leaves, valid, found)
    checks.append(f"search rows={len(seen_global)} nodes={nodes} leaves={leaves} valid={valid} found={found} canonical_sha256={canon_sha} log_sha256={log_sha}")

    for c in checks:
        print('AUDIT', c)
    print('Q5_L37_AUDIT_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

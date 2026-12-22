#!/usr/bin/env python3
"""Exact streaming audit of the (q=6, |L|=40) exclusion chain.

Checks all counts, SHA-256 values, key partitions, survivor-row filtering,
sharp/width certificate partitions, and the exact search log totals/canonical
file.  Integer/set/sha256 operations only; no floating point.
"""
import gzip, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q6_L40')

EXP_FULL_SHA = '7bfc90fa0a00d064725112efe1bbb8abc687099c67c58b5d9be2298d65a80f55'
EXP_FULL_ROWS = 10602412
EXP_FULL_KEYS = 206673
EXP_FARKAS = 200324
EXP_SURV = 6349
EXP_LP_SURV_ROWS = 103586
EXP_LP_SURV_SHA = 'd928eae19f98150ce82146adbdf7dc540bc533fc176449dbae511d6a82af935d'
EXP_FARKAS_SHA = '2e8924620e5c47f2dff9c64731a9479f3b3e6d1419e0c7890e82e6d9ebfb3b7c'
EXP_SURVKEYS_SHA = 'ae8fdfada0fa812c33e7e21ebfe8145ee5dc137155b0f35dc07cf9a19bb405c5'
EXP_SHARP_CERTS = 45280
EXP_SHARP_FEAS = 58306
EXP_SHARP_FEAS_SHA = '34529252d640a4d97f5dd1c96273ca4db7be04752ea4ce15f16a920eecf92a1f'
EXP_SHARP_CERTS_SHA = '04846259bc4c05dbe364869afe7d098adc9c74c00a25836188dfdb9d8e96d391'
EXP_WIDTH_CERTS = 8675
EXP_WIDTH_FEAS = 49631
EXP_WIDTH_FEAS_SHA = '45f0c37f69e5866193f2f816c50766d88f5698dce95f1d03d9222ff753a147c0'
EXP_WIDTH_CERTS_SHA = 'cd140d810b7f0a39331cd30fc8219d1f0c927ff6a14bd6184ec7372ff1f0afd1'
EXP_SEARCH_NODES = 253237099
EXP_SEARCH_SHA = 'd5ceed9f1fb354ca2b0c9c03e54a04f1cd3742c75adcb2366c6be0caff404155'
EXP_CANON_SHA = '5c8b04f194abaf6ee3f6f951adbded4a5896aa1ca9adf0bbdd246f8750eb3457'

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
    full_path = os.path.join(CELL, 'sigs_q6_L40.txt')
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
    farkas_path = os.path.join(CELL, 'farkas_q6_L40.jsonl.gz')
    assert sha256(farkas_path) == EXP_FARKAS_SHA
    farkas = read_jsonl(farkas_path)
    cert_keys = set(cert_key_lp(r) for r in farkas)
    assert len(farkas) == len(cert_keys) == EXP_FARKAS, (len(farkas), len(cert_keys))
    surv_path = os.path.join(CELL, 'survkeys_q6_L40.jsonl')
    assert sha256(surv_path) == EXP_SURVKEYS_SHA
    surv = read_jsonl(surv_path)
    surv_keys = set(cert_key_lp(r) for r in surv)
    assert len(surv) == len(surv_keys) == EXP_SURV, (len(surv), len(surv_keys))
    assert surv_keys.isdisjoint(cert_keys)
    assert (surv_keys | cert_keys) == full_keys
    checks.append(f'LP partition cert_keys={len(cert_keys)} surv_keys={len(surv_keys)} total={len(full_keys)}')

    # 3. LP survivor rows are exactly the full rows with survivor key, same order
    lp_path = os.path.join(CELL, 'sigs_q6_L40_lp_surv.txt')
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
    sharp_feas_path = os.path.join(CELL, 'sharp_feasible_q6_L40.txt')
    sharp_feas = read_rows(sharp_feas_path)
    sharp_cert_path = os.path.join(CELL, 'sharp_farkas_q6_L40.jsonl.gz')
    assert sha256(sharp_cert_path) == EXP_SHARP_CERTS_SHA
    sharp_certs = read_jsonl(sharp_cert_path)
    sharp_cert_keys = set(cert_key_row(r) for r in sharp_certs)
    assert len(sharp_certs) == len(sharp_cert_keys) == EXP_SHARP_CERTS
    sharp_feas_keys = set(rk for _, _, rk in sharp_feas)
    assert len(sharp_feas) == len(sharp_feas_keys) == EXP_SHARP_FEAS
    assert sha256(sharp_feas_path) == EXP_SHARP_FEAS_SHA
    assert sharp_cert_keys.isdisjoint(sharp_feas_keys)
    assert (sharp_cert_keys | sharp_feas_keys) == set(rk for _, _, rk in lp_rows)
    checks.append(f'sharp partition certs={len(sharp_cert_keys)} feas={len(sharp_feas)} sha256={sha256(sharp_feas_path)}')

    # 5. width partition
    width_feas_path = os.path.join(CELL, 'width_feasible_q6_L40.txt')
    width_feas = read_rows(width_feas_path)
    width_cert_path = os.path.join(CELL, 'width_farkas_q6_L40.jsonl.gz')
    assert sha256(width_cert_path) == EXP_WIDTH_CERTS_SHA
    width_certs = read_jsonl(width_cert_path)
    width_cert_keys = set(cert_key_row(r) for r in width_certs)
    assert len(width_certs) == len(width_cert_keys) == EXP_WIDTH_CERTS
    width_feas_keys = set(rk for _, _, rk in width_feas)
    assert len(width_feas) == len(width_feas_keys) == EXP_WIDTH_FEAS
    assert sha256(width_feas_path) == EXP_WIDTH_FEAS_SHA
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (width_cert_keys | width_feas_keys) == sharp_feas_keys
    assert os.path.getsize(os.path.join(CELL, 'width_fail_q6_L40.txt')) == 0
    assert len(read_rows(os.path.join(CELL, 'width_fail_q6_L40.txt'))) == 0
    assert sha256(os.path.join(CELL, 'width_fail_q6_L40.txt')) == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
    summ_path = os.path.join(CELL, 'width_lp_summary.json')
    assert sha256(summ_path) == 'f4172c7e083a95f0686d0a6dc3bd21cea039ba84d4e60e39d54a5eac01c09c8f'
    summ = json.load(open(summ_path))
    assert summ == {'q6_L40': {'rows': 58306, 'feasible': 49631, 'certified': 8675, 'failed': 0}}, summ
    checks.append(f'width partition certs={len(width_cert_keys)} feas={len(width_feas)} sha256={sha256(width_feas_path)}')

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
    print('Q6_L40_AUDIT_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())

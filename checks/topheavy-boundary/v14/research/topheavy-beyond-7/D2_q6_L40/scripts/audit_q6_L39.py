#!/usr/bin/env python3
"""Exact streaming audit of the (q=6, |L|=39) exclusion chain.

Checks all counts, SHA-256 values, key partitions, survivor-row filtering,
sharp/width certificate partitions, and the exact search log totals/canonical
file.  Integer/set/sha256 operations only; no floating point.
"""
import gzip, hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(MY, 'cells', 'q6_L39')

EXP_FULL_SHA = '068a938c065ebdb4994e5308b8ee39e4f7d08e95f652623e92d5d5959e9825e4'
EXP_FULL_ROWS = 7666385
EXP_FULL_KEYS = 159900
EXP_FARKAS = 154838
EXP_SURV = 5062
EXP_LP_SURV_ROWS = 78037
EXP_LP_SURV_SHA = '4a37662dce95c43903ea6612611f268dd5caf957b6ed685649ee7a801fee118e'
EXP_SHARP_CERTS = 34604
EXP_SHARP_FEAS = 43433
EXP_SHARP_FEAS_SHA = '5acf4a6272a17bf76b14d30efea251229ac38e8566b60580d2de2a1c9840d192'
EXP_WIDTH_CERTS = 6471
EXP_WIDTH_FEAS = 36962
EXP_WIDTH_FEAS_SHA = 'e927bf1f0a0811d20e6e74c9cd19618a6e4403c656a3a4cb5fad74e4ab0712d3'
EXP_SEARCH_NODES = 133483454
EXP_SEARCH_SHA = '11c3414b398f0250eaaddbb7af5db528d02fb53c17345029153ed67a47d91eaa'
EXP_CANON_SHA = '7ceac2031f08f22a9959689dc5a514c1430e28469b09c8f2bdc7ddf535dadd28'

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
    full_path = os.path.join(CELL, 'sigs_q6_L39.txt')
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
    farkas = read_jsonl(os.path.join(CELL, 'farkas_q6_L39.jsonl.gz'))
    cert_keys = set(cert_key_lp(r) for r in farkas)
    assert len(farkas) == len(cert_keys) == EXP_FARKAS, (len(farkas), len(cert_keys))
    surv = read_jsonl(os.path.join(CELL, 'survkeys_q6_L39.jsonl'))
    surv_keys = set(cert_key_lp(r) for r in surv)
    assert len(surv) == len(surv_keys) == EXP_SURV, (len(surv), len(surv_keys))
    assert surv_keys.isdisjoint(cert_keys)
    assert (surv_keys | cert_keys) == full_keys
    checks.append(f'LP partition cert_keys={len(cert_keys)} surv_keys={len(surv_keys)} total={len(full_keys)}')

    # 3. LP survivor rows are exactly the full rows with survivor key, same order
    lp_path = os.path.join(CELL, 'sigs_q6_L39_lp_surv.txt')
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
    sharp_feas_path = os.path.join(CELL, 'sharp_feasible_q6_L39.txt')
    sharp_feas = read_rows(sharp_feas_path)
    sharp_certs = read_jsonl(os.path.join(CELL, 'sharp_farkas_q6_L39.jsonl.gz'))
    sharp_cert_keys = set(cert_key_row(r) for r in sharp_certs)
    assert len(sharp_certs) == len(sharp_cert_keys) == EXP_SHARP_CERTS
    sharp_feas_keys = set(rk for _, _, rk in sharp_feas)
    assert len(sharp_feas) == len(sharp_feas_keys) == EXP_SHARP_FEAS
    assert sha256(sharp_feas_path) == EXP_SHARP_FEAS_SHA
    assert sharp_cert_keys.isdisjoint(sharp_feas_keys)
    assert (sharp_cert_keys | sharp_feas_keys) == set(rk for _, _, rk in lp_rows)
    checks.append(f'sharp partition certs={len(sharp_cert_keys)} feas={len(sharp_feas)} sha256={sha256(sharp_feas_path)}')

    # 5. width partition
    width_feas_path = os.path.join(CELL, 'width_feasible_q6_L39.txt')
    width_feas = read_rows(width_feas_path)
    width_certs = read_jsonl(os.path.join(CELL, 'width_farkas_q6_L39.jsonl.gz'))
    width_cert_keys = set(cert_key_row(r) for r in width_certs)
    assert len(width_certs) == len(width_cert_keys) == EXP_WIDTH_CERTS
    width_feas_keys = set(rk for _, _, rk in width_feas)
    assert len(width_feas) == len(width_feas_keys) == EXP_WIDTH_FEAS
    assert sha256(width_feas_path) == EXP_WIDTH_FEAS_SHA
    assert width_cert_keys.isdisjoint(width_feas_keys)
    assert (width_cert_keys | width_feas_keys) == sharp_feas_keys
    assert os.path.getsize(os.path.join(CELL, 'width_fail_q6_L39.txt')) == 0
    assert len(read_rows(os.path.join(CELL, 'width_fail_q6_L39.txt'))) == 0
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
    print('Q6_L39_AUDIT_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())

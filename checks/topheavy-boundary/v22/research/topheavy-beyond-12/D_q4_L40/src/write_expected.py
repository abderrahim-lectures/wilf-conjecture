#!/usr/bin/env python3
"""Compute data/expected.json pins for the D_q4_L40 verifier from saved
artifacts (exact integers / SHA-256). When all search shards are present,
also builds results/search_canonical.log."""
import gzip, glob, hashlib, json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE); DATA = os.path.join(ROOT, 'data'); RES = os.path.join(ROOT, 'results')

def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()

def count_gz_lines(p):
    n = 0
    with gzip.open(p, 'rt') as f:
        for ln in f:
            if ln.strip(): n += 1
    return n

def parse_rep(p):
    txt = open(p).read()
    m = re.search(r'REP_BOUND checked=(\d+) rows=(\d+) max_entry=(\d+)', txt)
    assert m, 'rep bound line missing'
    return int(m.group(1)), int(m.group(3))

def parse_log_totals(p):
    rows = 0; nodes = leaves = valid = found = 0; done = None
    for ln in open(p):
        if ln.startswith('ROW '):
            t = ln.split(); rows += 1
            d = dict(x.split('=') for x in t[2:])
            nodes += int(d['nodes']); leaves += int(d['leaves']); valid += int(d['valid']); found += int(d['found'])
        elif ln.startswith('DONE '):
            done = dict(x.split('=') for x in ln.split()[1:])
    assert done is not None
    for k, v in (('nodes', nodes), ('leaves', leaves), ('valid', valid), ('found', found)):
        assert int(done[k]) == v, (p, k, done[k], v)
    return rows, nodes, leaves, valid, found

def main():
    exp = {}
    sig_gz = os.path.join(DATA, 'q4_L40_sigs.txt.gz')
    exp['gzip_sha'] = sha_file(sig_gz)
    # decompressed contents sha via streaming
    h = hashlib.sha256(); nrows = 0; nbytes = 0
    with gzip.open(sig_gz, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b); nbytes += len(b); nrows += b.count(b'\n')
    exp['full_sha'] = h.hexdigest(); exp['full_rows'] = nrows
    assert nrows == 13221060, nrows
    # keys from the LP survivor/keys file; distinct keys count via survkeys + certs
    exp['lp_certs'] = count_gz_lines(os.path.join(DATA, 'q4_L40_farkas.jsonl.gz'))
    exp['surv_keys'] = sum(1 for ln in open(os.path.join(DATA, 'q4_L40_survkeys.jsonl')) if ln.strip())
    exp['keys'] = exp['lp_certs'] + exp['surv_keys']
    exp['lp_surv_rows'] = sum(1 for ln in open(os.path.join(DATA, 'q4_L40_lp_surv.txt')) if ln.strip())
    exp['sharp_certs'] = count_gz_lines(os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz'))
    exp['sharp_feas'] = sum(1 for ln in open(os.path.join(DATA, 'q4_L40_sharp_feasible.txt')) if ln.strip())
    exp['width_certs'] = count_gz_lines(os.path.join(DATA, 'q4_L40_width_farkas.jsonl.gz'))
    wrows = [tuple(map(int, ln.split())) for ln in open(os.path.join(DATA, 'q4_L40_width_feasible.txt')) if ln.strip()]
    exp['width_feas'] = len(wrows); exp['search_rows'] = len(wrows)
    exp['width_pq'] = sorted(set(r[10] for r in wrows))
    exp['width_w_range'] = [min(r[12]*r[0]-(4*r[11]-r[13]) for r in wrows), max(r[12]*r[0]-(4*r[11]-r[13]) for r in wrows)]
    exp['search_shards_total'] = (len(wrows) + 39) // 40
    exp['rep_checked'], exp['rep_max'] = parse_rep(os.path.join(ROOT, 'logs', 'check_rep_bound.log'))
    # controls from saved logs
    c0 = parse_log_totals(os.path.join(RES, 'controls_mode0.log'))
    c1 = parse_log_totals(os.path.join(RES, 'controls_mode1.log'))
    r0 = parse_log_totals(os.path.join(RES, 'controls_random_mode0.log'))
    r1 = parse_log_totals(os.path.join(RES, 'controls_random_mode1.log'))
    exp['controls_rows'] = c0[0]; exp['controls_valid'] = c1[3]
    exp['controls_m0'] = list(c0[1:5]); exp['controls_m1'] = list(c1[1:5])
    exp['random_rows'] = r0[0]; exp['random_valid'] = r1[3]
    exp['random_m0'] = list(r0[1:5]); exp['random_m1'] = list(r1[1:5])
    # search shard logs
    shard_dir = os.path.join(RES, 'search_shards')
    S = 40; specs = {}
    for si, st in enumerate(range(0, len(wrows), S)):
        specs[si] = (st, min(len(wrows), st + S))
    completed = {}; nodes = 0
    for fn in sorted(os.listdir(shard_dir)) if os.path.isdir(shard_dir) else []:
        m = re.match(r'^shard_(\d+)_(\d+)_(\d+)\.log$', fn)
        if not m: continue
        si, st, en = int(m.group(1)), int(m.group(2)), int(m.group(3))
        assert specs.get(si) == (st, en), fn
        rows = {}; done = None
        for ln in open(os.path.join(shard_dir, fn)):
            ln = ln.strip()
            if not ln: continue
            if ln.startswith('ROW '):
                t = ln.split(); i = int(t[1])
                d = {k: int(v) for k, v in (x.split('=') for x in t[2:])}
                assert i not in rows; rows[i] = d
            elif ln.startswith('DONE '):
                done = dict(x.split('=') for x in ln.split()[1:])
        assert done is not None and sorted(rows.keys()) == list(range(st, en)), fn
        assert int(done['start']) == st and int(done['end']) == en and int(done['rows']) == en - st
        assert int(done['q']) == 4 and int(done['mode']) == 1
        for k in ('nodes', 'leaves', 'valid', 'found'):
            assert sum(v[k] for v in rows.values()) == int(done[k]), (fn, k)
        assert int(done['leaves']) == 0 and int(done['valid']) == 0 and int(done['found']) == 0
        for i, v in rows.items():
            assert i not in completed; completed[i] = v
        nodes += int(done['nodes'])
    for i, v in completed.items():
        assert v['leaves'] == 0 and v['valid'] == 0 and v['found'] == 0
    nh = hashlib.sha256()
    for i in sorted(completed.keys()):
        v = completed[i]
        nh.update(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n'.encode())
    exp['search_nodes'] = nodes
    exp['search_completed_rows'] = len(completed)
    exp['search_completed_shards'] = len(set(i // S for i in completed))
    exp['search_partial_sha'] = nh.hexdigest()
    if len(completed) == len(wrows) and exp['search_completed_shards'] == exp['search_shards_total']:
        exp['search_state'] = 'complete'
        canon = os.path.join(RES, 'search_canonical.log')
        with open(canon + '.tmp', 'w') as out:
            for i in range(len(wrows)):
                v = completed[i]
                out.write(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n')
            out.write(f'DONE q=4 mode=1 rows={len(wrows)} nodes={nodes} leaves=0 valid=0 found=0\n')
        os.replace(canon + '.tmp', canon)
        exp['search_sha'] = sha_file(canon)
    else:
        exp['search_state'] = 'partial'
    with open(os.path.join(DATA, 'expected.json'), 'w') as f:
        json.dump(exp, f, indent=2, sort_keys=True)
    print('WROTE_EXPECTED', json.dumps({k: exp[k] for k in ('full_rows','keys','lp_certs','surv_keys','lp_surv_rows','sharp_certs','sharp_feas','width_certs','width_feas','search_state','search_completed_rows','search_completed_shards','search_nodes','search_partial_sha')}, sort_keys=True))
    return 0
if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Parallel deterministic coarse-LP Farkas generator (same exact model and
record format as gen_farkas.py). Floating point HiGHS only proposes duals;
every dual is exact-checked before saving. Workers partition distinct keys
by global index mod nshard; parent merges in canonical first-occurrence key
order."""
import argparse, gzip, hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_farkas as gf

import numpy as np
from fractions import Fraction as F

def key_from_row(t, q):
    a = tuple(t[1:q])
    ps = tuple(t[q:2 * q - 2])
    idx = 2 * q - 2
    aq = t[idx + 3]
    p = (a[0] + 1,) + ps
    return (a, p, aq)

def label_to_json(x):
    if isinstance(x, (tuple, list)):
        return [label_to_json(y) for y in x]
    return x

def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def worker(args):
    keys = [tuple((tuple(r['alpha']), tuple(r['p']), r['aq'])) for r in map(json.loads, open(args.keys))]
    t0 = time.time()
    nfeas = ncert = 0
    fails = []
    with gzip.open(args.out_jsonl, 'wt') as fout:
        for idx in range(args.shard, len(keys), args.nshard):
            a, p, aq = keys[idx]
            alpha = a + (aq,)
            model = gf.build_model(args.q, alpha, p)
            cert = gf.farkas_cert(model, max_den=args.maxden)
            if cert is not None:
                y, z = cert
                rec = {
                    'q': args.q, 'alpha': list(a), 'p': list(p), 'aq': aq,
                    'y': [[v.numerator, v.denominator] for v in y],
                    'zlabel': [[label_to_json(model['row_labels'][ri]), v.numerator, v.denominator]
                               for ri, v in sorted(z.items())],
                }
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n')
                ncert += 1
            else:
                feas = gf.solve_feasible(model)
                if feas:
                    nfeas += 1
                else:
                    fails.append([list(a), list(p), aq])
                    print('CERT FAIL', a, p, aq, flush=True)
            if (idx // args.nshard + 1) % 1000 == 0:
                print(f'w{args.shard} progress {(idx+1)}/{len(keys)} feas={nfeas} cert={ncert} fails={len(fails)} time={time.time()-t0:.1f}s', flush=True)
    with open(args.out_surv, 'w') as f:
        # store key indices so parent can merge in global order
        for idx in range(args.shard, len(keys), args.nshard):
            a, p, aq = keys[idx]
            # determine if cert was written: we need track statuses; recompute set is cheap? store statuses
            pass
    # rewrite surv using status tracking from a side set: simpler redo loop impossible; track in memory
    # We instead track feasibility keys in a set during the loop above (patched below).

def worker_main(args):
    keys = [tuple((tuple(r['alpha']), tuple(r['p']), r['aq'])) for r in map(json.loads, open(args.keys))]
    t0 = time.time()
    nfeas = ncert = 0
    fails = []
    feas_idx = []
    with gzip.open(args.out_jsonl, 'wt') as fout:
        for idx in range(args.shard, len(keys), args.nshard):
            a, p, aq = keys[idx]
            alpha = a + (aq,)
            model = gf.build_model(args.q, alpha, p)
            cert = gf.farkas_cert(model, max_den=args.maxden)
            if cert is not None:
                y, z = cert
                rec = {
                    'q': args.q, 'alpha': list(a), 'p': list(p), 'aq': aq,
                    'y': [[v.numerator, v.denominator] for v in y],
                    'zlabel': [[label_to_json(model['row_labels'][ri]), v.numerator, v.denominator]
                               for ri, v in sorted(z.items())],
                }
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n')
                ncert += 1
            else:
                feas = gf.solve_feasible(model)
                if feas:
                    nfeas += 1
                    feas_idx.append(idx)
                else:
                    fails.append([list(a), list(p), aq])
                    print('CERT FAIL', a, p, aq, flush=True)
            if ((idx // args.nshard) + 1) % 1000 == 0:
                print(f'w{args.shard} progress idx={idx} feas={nfeas} cert={ncert} fails={len(fails)} time={time.time()-t0:.1f}s', flush=True)
    with open(args.out_surv, 'w') as f:
        for idx in feas_idx:
            a, p, aq = keys[idx]
            f.write(json.dumps({'alpha': list(a), 'p': list(p), 'aq': aq, '_idx': idx}, separators=(',', ':')) + '\n')
        for a, p, aq in fails:
            f.write(json.dumps({'alpha': a, 'p': p, 'aq': aq, 'fail': True}, separators=(',', ':')) + '\n')
    status = dict(shard=args.shard, nshard=args.nshard, nkeys=len(keys),
                  feasible=nfeas, certified=ncert, fails=len(fails), time=time.time()-t0)
    with open(args.out_jsonl + '.status.json', 'w') as f:
        json.dump(status, f)
    print(f'w{args.shard} DONE keys_slice={nfeas+ncert+len(fails)} feas={nfeas} cert={ncert} fails={len(fails)} time={time.time()-t0:.1f}s', flush=True)

def parent_main(args):
    q = args.q
    if not os.path.exists(args.keys):
        order = []
        seen = set()
        t0 = time.time()
        with open(args.sigfile) as f:
            for ln in f:
                t = list(map(int, ln.split()))
                if len(t) < 2 * q + 6:
                    continue
                k = key_from_row(t, q)
                if k not in seen:
                    seen.add(k)
                    order.append(k)
        os.makedirs(os.path.dirname(os.path.abspath(args.keys)), exist_ok=True)
        with open(args.keys, 'w') as f:
            for a, p, aq in order:
                f.write(json.dumps({'alpha': list(a), 'p': list(p), 'aq': aq}, separators=(',', ':')) + '\n')
        print(f'DISTINCT_KEYS {len(order)} time={time.time()-t0:.1f}s', flush=True)
    keys = [tuple((tuple(r['alpha']), tuple(r['p']), r['aq'])) for r in map(json.loads, open(args.keys))]
    n = len(keys)
    wd = args.workdir
    os.makedirs(wd, exist_ok=True)
    procs = []
    for sh in range(args.workers):
        oj = os.path.join(wd, f'part_{sh:02d}.jsonl.gz')
        os_ = os.path.join(wd, f'surv_{sh:02d}.jsonl')
        log = open(os.path.join(wd, f'worker_{sh:02d}.log'), 'w')
        cmd = [sys.executable, os.path.abspath(__file__), '--worker', '--keys', args.keys,
               '--q', str(q), '--shard', str(sh), '--nshard', str(args.workers),
               '--out-jsonl', oj, '--out-surv', os_, '--maxden', str(args.maxden)]
        p = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
        procs.append((p, log, oj, os_, sh))
    rc_bad = 0
    for p, log, oj, os_, sh in procs:
        rc = p.wait(); log.close()
        if rc != 0:
            rc_bad = 1
            print(f'WORKER_FAILED shard={sh} rc={rc}', flush=True)
    if rc_bad:
        raise SystemExit(1)
    # collect certs by key
    cert_by_key = {}
    surv_entries = []
    fails = []
    tot_cert = tot_feas = 0
    for _, _, oj, os_, sh in procs:
        st = json.load(open(oj + '.status.json'))
        tot_cert += st['certified']; tot_feas += st['feasible']
        with gzip.open(oj, 'rt') as f:
            for ln in f:
                rec = json.loads(ln)
                k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
                if k in cert_by_key:
                    raise SystemExit('duplicate cert key')
                cert_by_key[k] = ln.rstrip('\n')
        for ln in open(os_):
            rec = json.loads(ln)
            if rec.get('fail'):
                fails.append((tuple(rec['alpha']), tuple(rec['p']), rec['aq']))
            else:
                surv_entries.append(rec)
    surv_entries.sort(key=lambda r: r['_idx'])
    surv_keys = [(tuple(r['alpha']), tuple(r['p']), r['aq']) for r in surv_entries]
    if len(set(surv_keys)) != len(surv_keys):
        raise SystemExit('duplicate survivor key')
    if set(cert_by_key) & set(surv_keys):
        raise SystemExit('overlap cert/survivor')
    if set(cert_by_key) | set(surv_keys) | set(fails) != set(keys):
        raise SystemExit(f'key partition mismatch cert={len(cert_by_key)} surv={len(surv_keys)} fails={len(fails)} n={n}')
    if len(cert_by_key) != tot_cert or len(surv_keys) != tot_feas:
        raise SystemExit(f'status count mismatch cert {len(cert_by_key)}/{tot_cert} surv {len(surv_keys)}/{tot_feas}')
    if fails:
        print('FAILS', len(fails), fails[:5], flush=True)
    # write merged outputs in canonical global key order
    tmp = args.out_jsonl + '.tmp'; tmp2 = args.out_surv + '.tmp'
    with gzip.open(tmp, 'wt') as f:
        for k in keys:
            if k in cert_by_key:
                f.write(cert_by_key[k] + '\n')
    with open(tmp2, 'w') as f:
        for k in keys:
            if k in set(surv_keys):
                f.write(json.dumps({'alpha': list(k[0]), 'p': list(k[1]), 'aq': k[2]}, separators=(',', ':')) + '\n')
        for a, p, aq in fails:
            f.write(json.dumps({'alpha': list(a), 'p': list(p), 'aq': aq, 'fail': True}, separators=(',', ':')) + '\n')
    os.replace(tmp, args.out_jsonl); os.replace(tmp2, args.out_surv)
    print(f'DONE keys={n} feasible={len(surv_keys)} certified={len(cert_by_key)} fails={len(fails)}', flush=True)
    print('out_sha256', sha_file(args.out_jsonl), flush=True)
    print('surv_sha256', sha_file(args.out_surv), flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--worker', action='store_true')
    ap.add_argument('--keys')
    ap.add_argument('--q', type=int, default=0)
    ap.add_argument('--shard', type=int, default=0)
    ap.add_argument('--nshard', type=int, default=1)
    ap.add_argument('--out-jsonl')
    ap.add_argument('--out-surv')
    ap.add_argument('--maxden', type=int, default=10**9)
    ap.add_argument('sigfile', nargs='?')
    ap.add_argument('out_jsonl_arg', nargs='?')
    ap.add_argument('out_surv_arg', nargs='?')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--workdir', default='work/farkas_shards')
    a = ap.parse_args()
    if a.worker:
        if not (a.keys and a.q and a.out_jsonl and a.out_surv):
            print('worker needs --keys --q --out-jsonl --out-surv', file=sys.stderr); return 2
        worker_main(a)
    else:
        if not a.sigfile or not a.out_jsonl_arg or not a.out_surv_arg or not a.q:
            print('usage: gen_farkas_par.py --q Q sigfile out_jsonl out_surv [--workers N] [--keys FILE] [--workdir DIR]', file=sys.stderr)
            return 2
        a.out_jsonl = a.out_jsonl_arg
        a.out_surv = a.out_surv_arg
        parent_main(a)
    return 0

if __name__ == '__main__':
    sys.exit(main())

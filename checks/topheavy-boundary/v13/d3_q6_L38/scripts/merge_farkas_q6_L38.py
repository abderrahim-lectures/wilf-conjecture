#!/usr/bin/env python3
"""Merge the four shard Farkas certificate files and survivor-key files for
(q,L)=(6,38) into canonical files; verify disjointness/counts; filter the full
signature list to the LP-surviving rows in original order."""
import gzip, json, hashlib, os, sys
CELL = 'cells/q6_L38'
parts = [
    'farkas_q6_L38_s0_recovered.jsonl.gz',
    'farkas_q6_L38_s0_resume.jsonl.gz',
    'farkas_q6_L38_s1_recovered.jsonl.gz',
    'farkas_q6_L38_s1_resume.jsonl.gz',
    'farkas_q6_L38_s2.jsonl.gz',
    'farkas_q6_L38_s3.jsonl.gz',
]
surv_parts = [
    'survkeys_q6_L38_s0_resume.jsonl',
    'survkeys_q6_L38_s1_resume.jsonl',
    'survkeys_q6_L38_s2.jsonl',
    'survkeys_q6_L38_s3.jsonl',
]
def rec_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])

cert_keys = set()
ncert = 0
with gzip.open(os.path.join(CELL, 'farkas_q6_L38.jsonl.gz'), 'wt') as out:
    for p in parts:
        n = 0
        with gzip.open(os.path.join(CELL, p), 'rt') as f:
            for ln in f:
                if not ln.strip(): continue
                rec = json.loads(ln)
                k = rec_key(rec)
                if k in cert_keys:
                    raise SystemExit(f'duplicate cert key {k} in {p}')
                cert_keys.add(k)
                out.write(ln if ln.endswith('\n') else ln + '\n')
                n += 1; ncert += 1
        print('cert part', p, n)

surv_keys = set()
nsurv = 0
with open(os.path.join(CELL, 'survkeys_q6_L38.jsonl'), 'w') as out:
    for p in surv_parts:
        n = 0
        with open(os.path.join(CELL, p)) as f:
            for ln in f:
                if not ln.strip(): continue
                rec = json.loads(ln)
                k = rec_key(rec)
                if k in surv_keys:
                    raise SystemExit(f'duplicate surv key {k} in {p}')
                if k in cert_keys:
                    raise SystemExit(f'overlap cert/surv key {k} in {p}')
                surv_keys.add(k)
                out.write(ln if ln.endswith('\n') else ln + '\n')
                n += 1; nsurv += 1
        print('surv part', p, n)
print('cert_keys', len(cert_keys), 'surv_keys', len(surv_keys), 'total', len(cert_keys)+len(surv_keys))

# filter full sigs to lp survivors
nfull = 0; nkept = 0
with open(os.path.join(CELL, 'sigs_q6_L38.txt')) as fi, \
     open(os.path.join(CELL, 'sigs_q6_L38_lp_surv.txt'), 'w') as fo:
    for ln in fi:
        t = ln.split()
        if len(t) < 18: continue
        nfull += 1
        ti = list(map(int, t))
        a = tuple(ti[1:6]); ps = tuple(ti[6:10]); aq = ti[13]
        p = (a[0] + 1,) + ps
        if (a, p, aq) in surv_keys:
            fo.write(ln)
            nkept += 1
print('full_rows', nfull, 'lp_survivor_rows', nkept)
for fn in ['farkas_q6_L38.jsonl.gz', 'survkeys_q6_L38.jsonl', 'sigs_q6_L38_lp_surv.txt']:
    path = os.path.join(CELL, fn)
    h = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    print(fn, os.path.getsize(path), h)

#!/usr/bin/env python3
"""Identify valid UNSAT records among all existing Delta43/44 sweep outputs
(either reflection-unaffected or pre-SAT-empty), discard records built with
the buggy fixed-point reflection clauses, and build disjoint corrected shards
for every remaining survivor call. Exact integers only."""
import os, sys, json, glob, hashlib
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
CC6 = os.path.join(ROOT, 'research', 'counterexample-construction-6')
sys.path.insert(0, os.path.join(BASE, 'scripts'))
from sweep_correct import reflection_affected
sys.path.insert(0, os.path.join(CC6, 'lib'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath', 'smxym6ggh', 'm2'))
import scan_pq1_hits as sph

def clean_file(p):
    data = open(p, 'rb').read()
    if not data: return
    good = []
    for ln in data.split(b'\n'):
        if not ln.strip(): continue
        try:
            json.loads(ln); good.append(ln)
        except Exception:
            pass
    out = b''.join(x + b'\n' for x in good)
    if out != data:
        open(p, 'wb').write(out)

def main():
    for delta, src, nsh, pats in [
        (43, os.path.join(CC6, 'certs', 'surv_allocs.jsonl'), 8, [
            os.path.join(CC6, 'work', 'cert43_s[0-9].jsonl'),
            os.path.join(CC6, 'work', 'cert43_sr[0-9].jsonl'),
            os.path.join(BASE, 'certs', 'cert43_s[0-9].jsonl'),
            os.path.join(BASE, 'certs', 'cert43_sub[0-9]*.jsonl')]),
        (44, os.path.join(CC6, 'certs', 'surv_allocs_delta44.jsonl'), 36, [
            os.path.join(CC6, 'work', 'cert44_sr[0-9].jsonl'),
            os.path.join(BASE, 'certs', 'cert44_s[0-9].jsonl'),
            os.path.join(BASE, 'certs', 'cert44_sub[0-9]*.jsonl')]),
    ]:
        cnt, hits = sph.partition_hits(9, delta)
        recs = [json.loads(l) for l in open(src) if l.strip()]
        surv = {}
        for r in recs:
            k = (int(r['idx']), int(r['rho']))
            assert k not in surv
            surv[k] = r
            surv[k]['aff'] = reflection_affected(hits[int(r['idx'])], int(r['rho']), 9)
        n_aff = sum(1 for r in surv.values() if r['aff'])
        valid_done = set(); invalid_done = []
        for pat in pats:
            for p in sorted(glob.glob(pat)):
                clean_file(p)
                for line in open(p):
                    if not line.strip(): continue
                    r = json.loads(line)
                    k = (int(r['idx']), int(r['rho']))
                    if k not in surv:
                        raise AssertionError(('unknown key', delta, k, p))
                    st = r['status']
                    if st in ('U', 'E') and (st == 'E' or not surv[k]['aff']):
                        valid_done.add(k)
                    else:
                        invalid_done.append((k, st, surv[k]['aff']))
        rem = [surv[k] for k in surv if k not in valid_done]
        rem.sort(key=lambda r: (len(r['allocs']), -int(r['idx']), -int(r['rho'])))
        bins = [[] for _ in range(nsh)]; loads = [0] * nsh
        for r in rem:
            j = min(range(nsh), key=lambda x: (loads[x], x))
            bins[j].append(r); loads[j] += len(r['allocs']) + 1
        outdir = os.path.join(BASE, 'work')
        for j in range(nsh):
            p = os.path.join(outdir, f'corr{delta}_{j}.jsonl')
            with open(p, 'w') as f:
                for r in sorted(bins[j], key=lambda x: (int(x['idx']), int(x['rho']))):
                    f.write(json.dumps(r, separators=(',', ':')) + '\n')
        print(f'delta={delta}: survivors={len(surv)} affected={n_aff} unaffected={len(surv)-n_aff} '
              f'valid_done={len(valid_done)} invalid_records={len(invalid_done)} '
              f'remaining={len(rem)} shards={nsh} loads={min(loads)}..{max(loads)}')
        print('  remaining affected:', sum(1 for r in rem if r['aff']),
              'unaffected:', sum(1 for r in rem if not r['aff']))

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Build deterministic balanced shards of the unsolved Delta=43/44 survivor calls.
Reads the CC6 survivor allocation lists and CC6 partial certificates; excludes
already solved keys; balances by allocation-count weight. Exact integers only.
"""
import os, sys, json, glob, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
CC6 = os.path.join(os.path.dirname(os.path.dirname(BASE)), 'research', 'counterexample-construction-6')

def load_done(d):
    done = set()
    pats = [os.path.join(CC6, 'work', f'cert{d}_s*.jsonl'),
            os.path.join(CC6, 'work', f'cert{d}_sr*.jsonl'),
            os.path.join(CC6, 'certs', f'cert{d}_s*.jsonl')]
    for pat in pats:
        for f in sorted(glob.glob(pat)):
            for line in open(f):
                if line.strip():
                    r = json.loads(line)
                    done.add((int(r['idx']), int(r['rho'])))
    return done

def main():
    for d, allocfile in [('43', 'certs/surv_allocs.jsonl'),
                         ('44', 'certs/surv_allocs_delta44.jsonl')]:
        done = load_done(d)
        recs = []
        seen = set()
        for line in open(os.path.join(CC6, allocfile)):
            if line.strip():
                r = json.loads(line)
                recs.append(r)
                seen.add((int(r['idx']), int(r['rho'])))
        # all survivor keys must exist; if partial cert has extra keys fail
        assert done <= seen, (d, len(done - seen))
        rem = [r for r in recs if (int(r['idx']), int(r['rho'])) not in done]
        # deterministic weight-balanced bins (8)
        rem.sort(key=lambda r: (len(r['allocs']), -int(r['idx']), -int(r['rho'])))
        nsh = 8
        bins = [[] for _ in range(nsh)]
        loads = [0] * nsh
        for r in rem:
            j = min(range(nsh), key=lambda k: (loads[k], k))
            bins[j].append(r)
            loads[j] += len(r['allocs']) + 1
        outdir = os.path.join(BASE, 'work')
        os.makedirs(outdir, exist_ok=True)
        for j in range(nsh):
            p = os.path.join(outdir, f'rem{d}_{j}.jsonl')
            with open(p, 'w') as f:
                for r in sorted(bins[j], key=lambda x: (int(x['idx']), int(x['rho']))):
                    f.write(json.dumps(r, separators=(',', ':')) + '\n')
            sha = hashlib.sha256(open(p, 'rb').read()).hexdigest()
            print(f'Delta={d} shard={j} calls={len(bins[j])} weight={loads[j]} sha256={sha}')
        print(f'Delta={d} total_survivors={len(recs)} done={len(done)} remaining={len(rem)}')

if __name__ == '__main__':
    main()

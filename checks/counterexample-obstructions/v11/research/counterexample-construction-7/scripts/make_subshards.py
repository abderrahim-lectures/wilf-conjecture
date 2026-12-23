#!/usr/bin/env python3
"""Collect all completed CC6/CC7 sweep records, drop any truncated tail lines,
and build balanced disjoint subshards for the remaining Delta=43/44 calls.
"""
import os, sys, json, glob, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
CC6 = os.path.join(ROOT, 'research', 'counterexample-construction-6')

def clean_file(p):
    data = open(p, 'rb').read()
    if not data:
        return 0, 0
    lines = data.split(b'\n')
    good = []
    bad = 0
    for ln in lines:
        if not ln.strip():
            continue
        try:
            json.loads(ln)
            good.append(ln)
        except Exception:
            bad += 1
    # rewrite only if bad or trailing newline missing
    out = b''.join(x + b'\n' for x in good)
    if out != data:
        with open(p, 'wb') as f:
            f.write(out)
    return len(good), bad

def done_keys():
    done = {'43': set(), '44': set()}
    pats = {
      '43': [os.path.join(CC6,'work','cert43_s[0-9].jsonl'),
             os.path.join(CC6,'work','cert43_sr[0-9].jsonl'),
             os.path.join(BASE,'certs','cert43_s[0-9].jsonl'),
             os.path.join(BASE,'certs','cert43_sub[0-9]*.jsonl')],
      '44': [os.path.join(CC6,'work','cert44_sr[0-9].jsonl'),
             os.path.join(BASE,'certs','cert44_s[0-9].jsonl'),
             os.path.join(BASE,'certs','cert44_sub[0-9]*.jsonl')],
    }
    total_bad = 0
    for d in ('43','44'):
        for pat in pats[d]:
            for p in sorted(glob.glob(pat)):
                n, bad = clean_file(p)
                total_bad += bad
                for line in open(p):
                    if line.strip():
                        r = json.loads(line)
                        done[d].add((int(r['idx']), int(r['rho'])))
    return done, total_bad

def main():
    done, bad = done_keys()
    print('cleaned truncated bad lines:', bad)
    specs = [('43', os.path.join(CC6,'certs','surv_allocs.jsonl'), 8),
             ('44', os.path.join(CC6,'certs','surv_allocs_delta44.jsonl'), 36)]
    for d, src, nsh in specs:
        recs = [json.loads(l) for l in open(src) if l.strip()]
        seen = set()
        for r in recs:
            k = (int(r['idx']), int(r['rho']))
            assert k not in seen; seen.add(k)
        assert done[d] <= seen, (d, len(done[d]-seen))
        rem = [r for r in recs if (int(r['idx']), int(r['rho'])) not in done[d]]
        rem.sort(key=lambda r: (len(r['allocs']), -int(r['idx']), -int(r['rho'])))
        bins = [[] for _ in range(nsh)]; loads = [0]*nsh
        for r in rem:
            j = min(range(nsh), key=lambda k: (loads[k], k))
            bins[j].append(r); loads[j] += len(r['allocs']) + 1
        outdir = os.path.join(BASE, 'work')
        for j in range(nsh):
            p = os.path.join(outdir, f'sub{d}_{j}.jsonl')
            with open(p, 'w') as f:
                for r in sorted(bins[j], key=lambda x: (int(x['idx']), int(x['rho']))):
                    f.write(json.dumps(r, separators=(',',':')) + '\n')
        print(f'delta={d} total={len(recs)} done={len(done[d])} rem={len(rem)} shards={nsh} '
              f'loads min/max={min(loads)}/{max(loads)}')
    # write empty old shard files so old driver globs don't confuse? leave them
if __name__ == '__main__':
    main()

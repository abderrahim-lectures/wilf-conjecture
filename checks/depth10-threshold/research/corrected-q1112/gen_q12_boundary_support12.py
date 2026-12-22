#!/usr/bin/env python3
"""Generate our own exact cell duals for the 21 support-{1,2}, p2>=1
profiles at q=12, n in {11,12} (the only profiles not covered by the
analytic truncation-defect theorem of §4)."""
import sys, os, json, gzip, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_certs as G

def main():
    out = os.path.join(HERE, 'certs', 'q12_boundary_support12.jsonl.gz')
    t0 = time.time(); nrec = 0; badall = []
    with gzip.open(out, 'wt') as fout:
        for n in (11, 12):
            for p2 in range(1, n):
                p = tuple([n - p2, p2] + [0] * 8)
                assert len(p) == 10 and sum(p) == n
                recs, bad = G.work_profile((12, n, p))
                for r in recs:
                    fout.write(json.dumps(r, separators=(',', ':')) + '\n')
                    nrec += 1
                badall.extend(bad)
    print('DONE q12 boundary support12 records=%d bad=%d time=%.1f' % (nrec, len(badall), time.time() - t0))
    assert not badall

if __name__ == '__main__':
    main()

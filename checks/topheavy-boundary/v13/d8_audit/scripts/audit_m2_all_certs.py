#!/usr/bin/env python3
"""Independent exact re-verification of every Farkas certificate of the accepted
q=4 frontier package L=13..29 (m2, smxy17cya) with lp_core.py.
Totals expected: 44,601 LP + 3,761 sharp + 465 width = 48,827 certificates.
"""
import gzip, hashlib, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lp_core
from audit_q4_L30 import row_checks, sha256
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
M2 = os.path.join(ROOT, '.ultramath/smxy17cya/m2')

def main():
    t0 = time.time()
    print('=== D8 audit: all m2 q=4 frontier certificates L=13..29 (independent) ===', flush=True)
    tot_lp = tot_sh = tot_w = 0
    for L in range(13, 30):
        C = os.path.join(M2, 'cells', f'q4_L{L}')
        lp_path = os.path.join(C, f'farkas_q4_L{L}.jsonl.gz')
        lp_surv_path = os.path.join(C, f'sigs_q4_L{L}_lp_surv.txt')
        lp_surv = set()
        with open(lp_surv_path) as f:
            for ln in f:
                if ln.strip():
                    t = tuple(map(int, ln.split()))
                    ok, msg = row_checks(list(t), 4)
                    assert ok, (L, msg)
                    lp_surv.add(lp_core.key_of_row(list(t), 4))
        lp_by_key = {}
        with open(lp_surv_path) as f:
            for ln in f:
                if ln.strip():
                    t = list(map(int, ln.split()))
                    r = lp_core.parse_row(t, 4)
                    k = (r['alpha'], r['p'], r['aq'], r['m'], r['rho'])
                    assert k not in lp_by_key
                    lp_by_key[k] = r
        n = 0; bad = 0; seen = set()
        with gzip.open(lp_path, 'rt') as f:
            for line in f:
                rec = json.loads(line); n += 1
                k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
                assert k not in seen, (L, 'dup', k)
                seen.add(k)
                ok, msg = lp_core.verify_cert(rec, 4, False)
                if not ok:
                    bad += 1; print('BAD LP', L, k, msg)
        assert bad == 0
        tot_lp += n
        # sharp
        sf = os.path.join(M2, 'data', f'sharp_farkas_q4_L{L}.jsonl.gz')
        sf_rows = os.path.join(M2, 'data', f'q4_L{L}_sharp_feasible.txt')
        sharp_by_sig = {}
        with open(sf_rows) as f:
            for ln in f:
                if ln.strip():
                    t = list(map(int, ln.split()))
                    r = lp_core.parse_row(t, 4)
                    k = (r['alpha'], r['p'], r['aq'], r['m'], r['rho'])
                    sharp_by_sig[k] = r
        ns = 0; bad = 0; seen = set()
        with gzip.open(sf, 'rt') as f:
            for line in f:
                rec = json.loads(line); ns += 1
                k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
                assert k not in seen and k in lp_by_key, (L, 'sharp key', k)
                seen.add(k)
                ok, msg = lp_core.verify_cert(rec, 4, True, row=lp_by_key[k])
                if not ok:
                    bad += 1; print('BAD SHARP', L, k, msg)
        assert bad == 0
        tot_sh += ns
        # width only L=29
        nw = 0
        if L == 29:
            wf = os.path.join(M2, 'data', 'width_farkas_q4_L29.jsonl.gz')
            nw = 0; bad = 0; seen = set()
            with gzip.open(wf, 'rt') as f:
                for line in f:
                    rec = json.loads(line); nw += 1
                    k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
                    assert k not in seen and k in sharp_by_sig, (L, 'width key', k)
                    seen.add(k)
                    ok, msg = lp_core.verify_cert(rec, 4, True, row=sharp_by_sig[k])
                    if not ok:
                        bad += 1; print('BAD WIDTH', L, k, msg)
            assert bad == 0
            tot_w += nw
        print(f'L={L}: LP={n} sharp={ns} width={nw} bad=0', flush=True)
    assert tot_lp == 44601 and tot_sh == 3761 and tot_w == 465, (tot_lp, tot_sh, tot_w)
    print(f'[OK] all {tot_lp}+{tot_sh}+{tot_w}={tot_lp+tot_sh+tot_w} certificates exact-verified '
          f'({time.time()-t0:.1f}s)', flush=True)
    print('D8_M2_ALL_CERTS_AUDIT_PASSED', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Exact verifier for the 30 closed Farey-exception profiles (direction d4).

Rechecks every exact rational dual record, full coverage of all Farey cells
for the cell-wise records, H(q,n) recomputation, and SHA-256 manifest.
"""
import json, os, sys, hashlib
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'work'))
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import auglp as au, exact_certs2 as ec, typewindow as tw
from h_farey import H_cell

def main():
    certdir = os.path.join(HERE, 'certs')
    base = '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/certs/remaining_open_after_m8.json'
    rem = json.load(open(base))
    remset = {(r['q'], r['n'], tuple(r['p'])): r['H'] for r in rem}
    man = json.load(open(os.path.join(certdir, 'manifest_closed.json')))
    seen = set(); ncells = 0; minlb = None; nrec = 0
    for item in man:
        path = os.path.join(certdir, item['file'])
        data = json.load(open(path))
        q = data['q']; n = data['n']; p = tuple(data['p']); H = data['H']
        key = (q, n, p)
        assert key in remset and remset[key] == H, ('not in rem/H mismatch', key)
        assert key not in seen, ('duplicate', key)
        seen.add(key)
        Hrec, _ = H_cell(q, n)
        assert Hrec == H, ('H recompute mismatch', key, Hrec, H)
        recs = data['certs']
        if data['mode'] == 'cellfree':
            assert len(recs) == 1
        else:
            assert len(recs) == len(tw.cells(q)), ('cell count', key)
        for rec in recs:
            assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p
            assert rec['H'] == H
            assert rec['cellfree'] == (data['mode'] == 'cellfree')
            assert rec['shadow'] == data['shadow']
            lb = ec.check_cert(rec)
            assert lb == F(*rec['lb']), ('lb mismatch', key)
            assert lb > H - 1, ('not > H-1', key, lb, H)
            nrec += 1
            if minlb is None or lb < minlb:
                minlb = lb
        ncells += len(recs)
    assert len(seen) == 30, ('expected 30 profiles', len(seen))
    # write sha256 manifest
    lines = []
    for fn in sorted(os.listdir(certdir)):
        if fn in ('manifest_closed.json', 'SHA256SUMS.txt'):
            continue
        fp = os.path.join(certdir, fn)
        if os.path.isfile(fp):
            h = hashlib.sha256(open(fp, 'rb').read()).hexdigest()
            lines.append(f'{h}  {fn}')
    open(os.path.join(certdir, 'SHA256SUMS.txt'), 'w').write('\n'.join(lines) + '\n')
    print(f'VERIFIED {len(seen)} profiles, {nrec} exact dual records, '
          f'min exact lb = {minlb} = {float(minlb):.6f} (> H-1 on all)')
    print('SHA256SUMS.txt written with', len(lines), 'files')

if __name__ == '__main__':
    main()

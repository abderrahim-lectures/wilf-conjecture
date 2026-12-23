#!/usr/bin/env python3
"""Fast replay checker for out/delta43_groundtruth_cert.jsonl.gz.

Re-derives every census count and the exact residual list from the saved
per-hit certificate alone, checks all per-hit field identities, and compares
against the saved m2 summary/pkl artifacts.  This is a fast companion to the
full independent verifier verify_delta43_groundtruth.py (which also
re-derives bounds and KDC/allocation statuses from scratch).

Exact integer arithmetic only.
"""
import os, sys, json, gzip, hashlib, pickle
from collections import Counter

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
if not os.path.isdir(os.path.join(REPO, '.ultramath', 'smxym6ggh')):
    REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'v9'))
M2 = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm2')
OUT = os.path.join(HERE, 'out')
Q = 9
DELTA = 43
EXPECT = dict(partitions=14008, hits=26460, calls=625495,
              B=368680, K=96519, A=8016, residual=152280)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def main():
    p_cert = os.path.join(OUT, 'delta43_groundtruth_cert.jsonl.gz')
    p_sum = os.path.join(OUT, 'delta43_verification_summary.json')
    summary = json.load(open(p_sum))
    cert_hash = sha256_file(p_cert)
    assert cert_hash == summary['certificate']['sha256_gz'], 'cert sha mismatch'
    assert summary['status'] == 'PASS' and not summary['mismatches']
    raw = gzip.open(p_cert, 'rb').read()
    assert len(raw) == summary['certificate']['uncompressed_bytes']
    recs = [json.loads(line) for line in raw.decode('utf-8').splitlines() if line]
    assert len(recs) == EXPECT['hits'] == summary['certificate']['records']

    counts = Counter()
    residual_list = []
    residual_by_m = Counter()
    residual_by_slack = Counter()
    alive_hits = set()
    for i, r in enumerate(recs):
        assert r['idx'] == i
        lam = {int(k): v for k, v in r['lam'].items()}
        h = r['h']
        n = r['n']
        alpha = r['alpha_q']
        m = r['m']
        assert h == sum(lam.values())
        assert sum(d * mu for d, mu in lam.items()) == DELTA
        assert m == h + alpha + 2
        assert r['e'] == n + 1 and r['D'] == m - r['e']
        ell = Q + DELTA
        A = Q * m - r['e'] * ell
        B = (Q - 1) * m - (r['e'] + alpha) * (ell - h - 1)
        assert (r['A'], r['B']) == (A, B)
        lo = max(0, B)
        hi = min(A - 1, m - 2)
        assert (r['rho_lo'], r['rho_hi']) == (lo, hi)
        st = r['status']
        assert len(st) == hi - lo + 1
        assert len(r['bounds']) == m - 1
        assert set(st) <= {'B', 'K', 'A', 'R'}
        # status B positions must agree exactly with bound < alpha_q
        bmask = ''.join('B' if b < alpha else 'x' for b in r['bounds'][lo:hi + 1])
        assert all((st[j] == 'B') == (bmask[j] == 'B') for j in range(len(st)))
        rr = [lo + j for j, ch in enumerate(st) if ch == 'R']
        assert rr == r['residual_rhos']
        counts.update(st)
        if rr:
            alive_hits.add(i)
        for rho in rr:
            residual_list.append((i, rho))
            residual_by_m[m] += 1
            residual_by_slack[r['bounds'][rho] - alpha] += 1

    computed = {
        'hits': len(recs), 'calls': len(residual_list) + counts['B'] + counts['K'] + counts['A'],
        'B': counts['B'], 'K': counts['K'], 'A': counts['A'],
        'residual': counts['R'], 'S': 0,
        'hits_with_residual': len(alive_hits),
        'residual_by_m': {str(k): v for k, v in sorted(residual_by_m.items())},
        'residual_by_slack': {str(k): v for k, v in sorted(residual_by_slack.items())},
    }
    for k in ('hits', 'calls', 'B', 'K', 'A', 'residual'):
        assert computed[k] == EXPECT[k], (k, computed[k], EXPECT[k])
    saved = json.load(open(os.path.join(M2, 'certs', 'delta43_presat_summary.json')))
    for k in ('hits', 'calls', 'B', 'K', 'A', 'residual', 'residual_by_m',
              'residual_by_slack'):
        assert saved[k] == computed[k], (k, saved[k], computed[k])
    alive = pickle.load(open(os.path.join(M2, 'work', 'delta43_afterAK.pkl'), 'rb'))
    assert sorted(residual_list) == list(alive)
    for k, v in computed.items():
        assert summary['computed_counts'][k] == v, (k, summary['computed_counts'][k], v)
    print('CERT REPLAY PASS: hits=%d calls=%d B=%d K=%d A=%d residual=%d '
          'residual_hits=%d cert_sha256=%s' % (
              computed['hits'], computed['calls'], computed['B'],
              computed['K'], computed['A'], computed['residual'],
              computed['hits_with_residual'], cert_hash))
    print('saved summary and delta43_afterAK.pkl match exactly.')


if __name__ == '__main__':
    main()

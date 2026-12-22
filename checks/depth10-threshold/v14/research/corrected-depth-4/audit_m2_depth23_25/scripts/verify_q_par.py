#!/usr/bin/env python3
"""Parallel driver around the independent exact verifier scripts/verify_q.py.

The record checks and coverage checks are imported unchanged from
verify_q.py (which builds every model from the independent implementation
research/corrected-q1112/verify_certs.py and uses int/Fraction only); this
driver only distributes the record checks over a multiprocessing Pool and
aggregates the results exactly as verify_q.main does.

Usage: python3 verify_q_par.py --q 24 --procs 4 certs/q24_all.jsonl.gz
"""
import os, sys, json, gzip, time, argparse, hashlib
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_q as VQ


def work(args):
    q, recs = args
    out = []
    for rec in recs:
        if rec['mode'] == 'free':
            lb = VQ.check_free_full(rec, q)
            key = (tuple(rec['p']), 'free')
        else:
            lb = VQ.check_cell_full(rec, q)
            key = (tuple(rec['p']), 'cell', rec['lam'], rec['mu'], rec['op'])
        out.append((key, lb))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--table', default=VQ.REPO + '/.ultramath/smxxp7k8a/m6/out/cap_table.json')
    ap.add_argument('files', nargs='+')
    a = ap.parse_args()
    q = a.q
    t0 = time.time()
    recs = []
    for fn in a.files:
        op = gzip.open if fn.endswith('.gz') else open
        with op(fn, 'rt') as f:
            for line in f:
                if line.strip():
                    recs.append(json.loads(line))
    print('loaded', len(recs), 'records from', len(a.files), 'file(s); elapsed %.1f' % (time.time() - t0), flush=True)
    chunks = [(q, recs[i:i + 16]) for i in range(0, len(recs), 16)]
    profs = {}
    seen = set()
    pern = {}
    minlb = None
    bad = 0
    with Pool(a.procs) as pool:
        done = 0
        for res in pool.imap_unordered(work, chunks):
            done += len(res)
            for key, lb in res:
                p = key[0]
                if key in seen:
                    bad += 1
                seen.add(key)
                if key[1] == 'free':
                    profs.setdefault(p, []).append(('free', None, lb))
                else:
                    profs.setdefault(p, []).append(('cell', (key[2], key[3], key[4]), lb))
                st = pern.setdefault(sum(p), {'prof': set(), 'free': 0, 'cell': 0, 'minlb': None})
                st['prof'].add(p)
                st[key[1]] += 1
                if st['minlb'] is None or lb < st['minlb']:
                    st['minlb'] = lb
                if minlb is None or lb < minlb:
                    minlb = lb
            if done % 1000 < 16:
                print(' checked', done, '/', len(recs), 'elapsed %.1f' % (time.time() - t0), flush=True)
    exp = VQ.exp_profiles(q, a.table)
    missing = exp - set(profs)
    extra = set(profs) - exp
    badcov = []
    cellkeys = set((str(lam), str(mu), int(op)) for lam, mu, op in VQ.V.cell_list(q))
    modes = {'free': 0, 'cell': 0}
    for p, lst in profs.items():
        ms = [x[0] for x in lst]
        if ms == ['free']:
            modes['free'] += 1
        else:
            keys = [x[1] for x in lst]
            if 'free' in ms or len(keys) != len(set(keys)) or set(keys) != cellkeys:
                badcov.append(p)
            else:
                modes['cell'] += 1
    print('profiles expected=%d seen=%d missing=%d extra=%d badcov=%d dup=%d modes=%s' % (
        len(exp), len(profs), len(missing), len(extra), len(badcov), bad, modes), flush=True)
    for n in sorted(pern):
        st = pern[n]
        print('  n=%2d profiles=%5d free=%5d cell=%5d minLB=%s (%.6f)' % (
            n, len(st['prof']), st['free'], st['cell'], st['minlb'], float(st['minlb'])), flush=True)
    print('global minLB', minlb, flush=True)
    for fn in a.files:
        h = hashlib.sha256()
        with open(fn, 'rb') as f:
            for chunk in iter(lambda: f.read(1 << 20), b''):
                h.update(chunk)
        print('SHA256', h.hexdigest(), fn, flush=True)
    assert not missing and not extra and not badcov and bad == 0, (list(missing)[:3], list(extra)[:3], badcov[:3], bad)
    print('EXACT VERIFICATION PASSED q=%d; elapsed %.1f' % (q, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Exact verification of all q=9 depth bound certificates (no floating point).

Coverage partition (non-concentrated profiles, 3<=n<=9, 44 cells):
  base.jsonl.gz      282,301 base-model duals (cells not in the 229 base-bad list)
  modelA128.jsonl.gz   128 Model A duals (base-bad non-concentrated non-residual)
  moment47.jsonl.gz     47 Model M duals
  activity4.jsonl.gz     4 Model A+ duals
  concentrated         308 cases cited by the q=9 strong concentrated theorem.
Total 282,480 non-concentrated + 308 concentrated = 282,788 = 6427*44.
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import models

def residual_keys():
    non = json.load(open(os.path.join(HERE, 'residual51.json')))
    bad4 = {(2,1,0,0,0,0,0),(3,1,0,0,0,0,0),(4,1,0,0,0,0,0),(5,1,0,0,0,0,0)}
    moment = set(); activity = set()
    for r in non:
        rec = (tuple(r['p']), r['lam'], r['mu'], bool(r['op']))
        if tuple(r['p']) in bad4 and r['lam'] == '0' and r['mu'] == '1/8' and r['op']:
            activity.add(rec)
        else:
            moment.add(rec)
    return moment, activity

def bad_keys():
    bad=set()
    for r in json.load(open(os.path.join(HERE, '..', '..', '.ultramath/smxw5r45s/m1/certs/q9_scan_conflict.json')))['bad']:
        bad.add((tuple(r['p']), r['lam'], r['mu'], bool(r['op'])))
    return bad

CELLS = models.cell_list()
def encode(p, lam_s, mu_s, op):
    val = 0
    for x in p: val = val * 10 + x
    cidx = None
    for idx, (a, b, o) in enumerate(CELLS):
        if str(a) == lam_s and str(b) == mu_s and bool(o) == bool(op):
            cidx = idx; break
    if cidx is None: raise AssertionError(('bad cell', lam_s, mu_s, op))
    return (val, cidx)

def verify_dual_linear_fast(model, y):
    N = model['N']; D = 1; ys = []
    for ri, num, den in y:
        den = int(den); num = int(num)
        if num > 0: raise AssertionError(('positive dual', ri))
        ys.append((int(ri), num, den))
        D = D // gcd(D, den) * den
    acc = {}; dobj_num = 0
    for ri, num, den in ys:
        Y = num * (D // den); d, ub = model['rows'][ri]
        ubv = ub if isinstance(ub, int) else int(ub)
        dobj_num += Y * ubv
        for k, a in d.items():
            av = a if isinstance(a, int) else int(a)
            acc[k] = acc.get(k, 0) + Y * av
    for k in range(N):
        ck = model['c'][k]
        cn = ck.numerator if hasattr(ck, 'numerator') else int(ck)
        cd = ck.denominator if hasattr(ck, 'denominator') else 1
        if acc.get(k, 0) * cd > cn * D:
            raise AssertionError(('dual infeasible', k, acc.get(k, 0), D, ck))
    const = model['const']
    pn = const.numerator if hasattr(const, 'numerator') else int(const)
    pd = const.denominator if hasattr(const, 'denominator') else 1
    lbn = pn * D + pd * dobj_num; lbd = pd * D
    if lbn <= -lbd: raise AssertionError(('bound <= -1', lbn, lbd))
    return F(lbn, lbd)

def verify_chunk(args):
    kind, chunk = args
    stats = dict(cases=0, minlb=None, mininfo=None)
    caches = {}
    for rec in chunk:
        p = tuple(rec['p']); lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
        if kind == 'base':
            cache = caches.get(p)
            if cache is None:
                cache = models.profile_cache(p); caches[p] = cache
            m = models.base_model(p, lam, mu, op, with_C=False, cache=cache)
        elif kind == 'linear':
            cache = caches.get(p)
            if cache is None:
                cache = models.profile_cache(p); caches[p] = cache
            m = models.build_linear_model(p, lam, mu, op, cache=cache)
        elif kind == 'moment':
            m = models.build_moment_model(p, lam, mu, op)
        elif kind == 'activity':
            m = models.build_activity_model(p[0] - 1, p[1], lam, mu, op)
        else:
            raise ValueError(kind)
        y = rec['y']
        if kind in ('base', 'linear'):
            lb = verify_dual_linear_fast(m, y)
        else:
            lb = models.verify_dual(m, [(i, int(n), int(d)) for i, n, d in y], F(-1))
        stored = F(int(rec['lb'][0]), int(rec['lb'][1]))
        if lb != stored:
            raise AssertionError(('stored lb mismatch', kind, p, str(lam), str(mu), op, lb, stored))
        stats['cases'] += 1
        if stats['minlb'] is None or lb < stats['minlb']:
            stats['minlb'] = lb; stats['mininfo'] = (sum(p), p, str(lam), str(mu), op)
    return stats

def read_keys_and_chunks(path, chunk_size=200):
    chunks = []; buf = []; keys = set(); nrec = 0
    with gzip.open(path, 'rt') as f:
        for line in f:
            if not line.strip(): continue
            r = json.loads(line); nrec += 1
            key = (tuple(r['p']), r['lam'], r['mu'], bool(r['op']))
            if key in keys: raise AssertionError(('duplicate', path, key))
            keys.add(key); buf.append(r)
            if len(buf) >= chunk_size:
                chunks.append(buf); buf = []
        if buf: chunks.append(buf)
    return keys, chunks, nrec

def verify_file(path, kind, procs, expected=None, encoded=False):
    t0 = time.time()
    keys, chunks, nrec = read_keys_and_chunks(path)
    if expected is not None:
        cmpkeys = {encode(k[0], k[1], k[2], k[3]) for k in keys} if encoded else keys
        if cmpkeys != expected:
            miss = expected - cmpkeys; extra = cmpkeys - expected
            raise AssertionError(('coverage mismatch', path, len(keys), len(expected), len(miss), len(extra), list(miss)[:3], list(extra)[:3]))
    minlb = None; info = None; cnt = 0
    with Pool(procs) as pool:
        for st in pool.imap_unordered(verify_chunk, ((kind, ch) for ch in chunks), chunksize=1):
            cnt += st['cases']
            if st['minlb'] is not None and (minlb is None or st['minlb'] < minlb):
                minlb = st['minlb']; info = st['mininfo']
    print(path, kind, 'records', cnt, 'min_lower', minlb, float(minlb) if minlb is not None else None,
          'at', info, 'time %.1fs' % (time.time() - t0), flush=True)
    return keys, minlb, info

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--certs', default=os.path.join(HERE, 'certs'))
    a = ap.parse_args()
    moment_keys, activity_keys = residual_keys()
    bad = bad_keys()
    res51 = moment_keys | activity_keys
    expected_base = set(); expected_modelA = set()
    for n in range(3, 10):
        for p in models.profiles(n):
            if all(x == 0 for x in p[1:]): continue
            pl = 0
            for x in p: pl = pl * 10 + x
            for cidx, (aa, bb, oo) in enumerate(CELLS):
                key = (tuple(p), str(aa), str(bb), bool(oo))
                enc = (pl, cidx)
                if key in bad:
                    if key not in res51: expected_modelA.add(enc)
                else:
                    expected_base.add(enc)
    _, mb, ib = verify_file(os.path.join(a.certs, 'base.jsonl.gz'), 'base', a.procs, expected_base, encoded=True)
    _, ma, ia = verify_file(os.path.join(a.certs, 'modelA128.jsonl.gz'), 'linear', a.procs, expected_modelA, encoded=True)
    _, mm, im = verify_file(os.path.join(a.certs, 'moment47.jsonl.gz'), 'moment', a.procs, moment_keys)
    _, mx, ix = verify_file(os.path.join(a.certs, 'activity4.jsonl.gz'), 'activity', a.procs, activity_keys)
    print('COUNTS base', len(expected_base), 'modelA', len(expected_modelA), 'moment', len(moment_keys), 'activity', len(activity_keys))
    print('TOTAL nonconcentrated', len(expected_base)+len(expected_modelA)+len(moment_keys)+len(activity_keys),
          'plus concentrated 308 =', len(expected_base)+len(expected_modelA)+len(moment_keys)+len(activity_keys)+308)
    print('ALL EXACT CERTIFICATES VERIFIED')

if __name__ == '__main__':
    main()

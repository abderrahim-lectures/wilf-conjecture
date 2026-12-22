#!/usr/bin/env python3
"""Independent audit of d1/m2 q=9 Delta=41 sweep certificate records.

Checks (exact integers/Fraction, exact SAT only if requested):
- recomputes all 13572 formal hits via the inherited scan_pq1_hits;
- loads bounds cache and verifies each record's bound slice, m/n/alpha_q/rho
  fields, length, and B/K statuses exactly from the cache and KDC filter;
- statuses must be in B,K,U,E,S; any S witness is independently decoded and
  checked as an actual numerical semigroup with W computed exactly;
- optional --check-empty rebuilds the exact encoder for every E record and
  requires pre-SAT empty;
- --complete requires all 13572 hits covered exactly once.
Usage: python3 audit_d1_delta41.py [--dir ../m2] [--complete] [--check-empty]
"""
import os, sys, json, glob, argparse
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, '.ultramath', 'smxy17dm3', 'm2'))
import scan_pq1_hits as sph
sys.path.insert(0, os.path.join(HERE, '..', 'm2'))
import kdc as KDC

def semigroup_W_from_levels(m, rho, lev, q=9):
    """Independent check: lev is list level[0..m-1] (lev[0]=0). Build Kunz
    k_r = lev[r] - delta_r, w_r=r+m*k_r, S up to conductor c=q*m-rho,
    primitive set P (minimal nonzero elements of S), W=e*ell-c."""
    rstar = m - 1 - rho
    delta = [0] + [1 if r > rstar else 0 for r in range(1, m)]
    if len(lev) != m or lev[0] != 0:
        return None, 'shape'
    k = [0] * m
    for r in range(1, m):
        k[r] = lev[r] - delta[r]
        if k[r] < 1:
            return None, 'k<1'
    # carry form Kunz inequalities
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            kap = delta[t] + eps - delta[i] - delta[j]
            if lev[t] > lev[i] + lev[j] + kap:
                return None, 'kunz'
    if lev[rstar] != q:
        return None, 'rstar_level'
    c = q * m - rho
    Ap = [0] + [r + m * k[r] for r in range(1, m)]
    S = set()
    for w in Ap:
        if w < c:
            S.add(w)
    # closure of S below c: since Ap is Apéry, S = {w + t*m}
    Smax = c - 1
    S = set()
    for w in Ap:
        v = w
        while v <= Smax:
            S.add(v)
            v += m
    assert 0 in S
    P = []
    for n in sorted(S):
        if n == 0:
            continue
        # check minimal generator: no a,b in S\{0} with a+b=n
        prim = True
        for a in sorted(S):
            if a == 0 or a >= n:
                break
            if n - a in S:
                prim = False
                break
        if prim:
            P.append(n)
    ell = len(S) - 1  # S cap [0,c) has c elements? Wait |L|=|S∩[0,c)| includes 0
    # Actually L = S∩[0,c), and S contains all >=c, so S∩[0,c) = S set below c built above
    ell = len(S)
    e = len(P)
    W = e * ell - c
    return dict(e=e, ell=ell, c=c, W=W), None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dir', default=os.path.join(HERE, '..', 'm2'))
    ap.add_argument('--old-dir', default=os.path.join(REPO, '.ultramath', 'smxy17dm3', 'm2'))
    ap.add_argument('--no-old', action='store_true')
    ap.add_argument('--complete', action='store_true')
    ap.add_argument('--check-empty', action='store_true')
    ap.add_argument('--max-print', type=int, default=20)
    args = ap.parse_args()
    D = 41
    cnt, hits = sph.partition_hits(9, D)
    print(f"Delta={D}: partitions={cnt} hits={len(hits)}")
    cache = {}
    for line in open(os.path.join(args.dir, 'bounds_cache_delta41.jsonl')):
        if line.strip():
            r = json.loads(line)
            cache[(tuple(r['n']), r['m'])] = r['bounds']
    seen = set()
    sc = Counter(); kc = Counter(); bad = 0; records = 0; sat_models = []
    encoder_checked = 0
    import sat_exist as se
    from collections import Counter as C
    cert_files = [(f, False) for f in sorted(glob.glob(os.path.join(args.dir, 'certs', '*.jsonl')))]
    if not args.no_old and args.old_dir:
        cert_files += [(f, True) for f in sorted(glob.glob(os.path.join(args.old_dir, 'certs', 'cert_delta41_*.jsonl')))]
    for f, is_old in cert_files:
        for line in open(f):
            if not line.strip():
                continue
            r = json.loads(line)
            records += 1
            key = (r.get('Delta', D), r['idx'])
            if key in seen:
                bad += 1; print('duplicate', key); continue
            seen.add(key)
            if r.get('Delta', D) != D:
                bad += 1; print('wrong Delta', key); continue
            idx = r['idx']
            if not (0 <= idx < len(hits)):
                bad += 1; print('idx range', idx); continue
            h = hits[idx]
            m = r['m']; aq = r['alpha_q']; lo = r['rho_lo']; hi = r['rho_hi']
            if (m, r['n'], aq, lo, hi) != (h['m'], h['n'], h['alpha_q'],
                                            h['rho'][0], h['rho'][1]):
                bad += 1; print('header mismatch', idx); continue
            if r['lam'] != {str(k): v for k, v in sorted(h['lam'].items())}:
                bad += 1; print('lam mismatch', idx); continue
            # level counts and cache bound
            ncnt = [0] * 10
            for d, mu in h['lam'].items():
                ncnt[9 - d] += mu
            ncnt[9] += aq + 1
            nvec = tuple(ncnt[1:10])
            b = cache[(nvec, m)]
            if b[lo:hi+1] != r['bound'][lo:hi+1]:
                bad += 1; print('bound slice mismatch', idx); continue
            S = KDC.level_sizes_from_lam(h['lam'], 9)
            st = r['status']
            if len(st) != hi - lo + 1:
                bad += 1; print('status length', idx); continue
            for k, rho in enumerate(range(lo, hi + 1)):
                if b[rho] < aq:
                    exp = 'B'
                elif KDC.kdc_kill(S, 9, m, rho):
                    exp = 'K'
                else:
                    exp = None
                got = st[k]
                sc[got] += 1
                if exp is not None:
                    if got != exp:
                        # old certs were produced before KDC: U allowed where K applies
                        if is_old and exp == 'K' and got in 'UE':
                            pass
                        else:
                            bad += 1
                            if bad <= args.max_print:
                                print('status mismatch', idx, rho, got, exp)
                elif got not in 'UES':
                    bad += 1
                    if bad <= args.max_print:
                        print('unexpected status', idx, rho, got)
                if got == 'S':
                    # find witness matching rho
                    ws = [w for w in r.get('witnesses', []) if w.get('rho') == rho]
                    if not ws:
                        bad += 1; print('SAT without witness', idx, rho); continue
                    w = ws[0]
                    chk, err = semigroup_W_from_levels(m, rho, w['lev'], 9)
                    if err or chk['W'] != w.get('W'):
                        bad += 1; print('bad SAT witness', idx, rho, err, chk, w.get('W'))
                    else:
                        sat_models.append((idx, rho, m, chk))
                if got == 'E' and args.check_empty:
                    lm = C({9 - d: mu for d, mu in h['lam'].items()})
                    lm[9] += m - 1 - h['h']
                    built = se.build_cnf_exist(m, 9, rho, lm, h['n'], pq=1)
                    encoder_checked += 1
                    if built is not None:
                        bad += 1; print('E not empty', idx, rho)
            kc[(tuple(r.get('kdc', []) if isinstance(r.get('kdc'), list) else []),
                r.get('sat', 0))] += 0
    print(f"records={records} unique={len(seen)} status_counts={dict(sc)} "
          f"sat_models={len(sat_models)} E_checked={encoder_checked} bad={bad}")
    if args.complete:
        missing = set(range(len(hits))) - set(i for (d, i) in seen if d == D)
        print(f"complete check: missing_hits={len(missing)} (first {sorted(missing)[:5]})")
        if missing:
            bad += len(missing)
    if sat_models:
        print('SAT MODELS:', sat_models[:5])
    assert bad == 0, f'audit found {bad} problems'
    print('D1 DELTA41 AUDIT PASS')

if __name__ == '__main__':
    main()

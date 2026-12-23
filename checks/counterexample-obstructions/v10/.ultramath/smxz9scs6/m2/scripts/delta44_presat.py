#!/usr/bin/env python3
"""Exact formal scan and B/K/A pre-SAT classification for Delta=44 (q=9,p_q=1,|L|=53).

Adapted from the exact Delta=43 scanner of swarm smxym6ggh m2.  All arithmetic
is exact Python integer arithmetic.  The certificate certs/delta44_presat.jsonl
contains one record per formal hit; status string characters correspond to
rho = rho_lo .. rho_hi:
  B = arc-aware pair bound < alpha_q
  K = Kneser divisor closure (per rho)
  A = no admissible H-level allocation
  R = residual call not killed by B/K/A (settlement open at pre-SAT stage)
"""
import sys, os, json, time, itertools
from collections import Counter

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import scan_pq1_hits as sph
import pairbound as pb
import kdc
import regionbound as rb


def has_alloc(n, m, rho, aq, caps):
    n9 = n[9]
    rstar = m - 1 - rho
    A_lo, A_hi, B_lo, B_hi = pb.region_caps(rstar, rho)
    for hs in itertools.product(*[range(n[u] + 1) for u in range(2, 9)]):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        hd = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
              6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        if not rb.allocation_ok(n, hd, caps, n9):
            continue
        l, LL8, LL9, LH9, HH9, HH10 = rb.raw_components(n, hd)
        Pcaps = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                 + min(HH9, B_hi) + min(HH10, B_lo))
        if Pcaps >= aq:
            return True
    return False


def main():
    D = 44
    t0 = time.time()
    cnt, hits = sph.partition_hits(9, D)
    print('scan', cnt, len(hits), round(time.time() - t0, 1), flush=True)
    t1 = time.time()
    groups = {}
    for h in hits:
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        groups[(nvec, h['m'])] = n
    cache = {}
    with open(os.path.join(HERE, f'certs/bounds_cache_delta{D}.jsonl'), 'w') as f:
        for (nvec, m), n in sorted(groups.items()):
            b = pb.compute_bounds(n, m, capped=True)
            cache[(nvec, m)] = b
            f.write(json.dumps({'n': list(nvec), 'm': m, 'bounds': b},
                               sort_keys=True) + '\n')
    print('cache groups', len(groups), round(time.time() - t1, 1), flush=True)

    t2 = time.time()
    tot = B = K = A = alive = 0
    bym = Counter()
    bym_B = Counter(); bym_K = Counter(); bym_A = Counter(); bym_R = Counter()
    sl = Counter()
    capcache = {}
    cert_path = os.path.join(HERE, f'certs/delta{D}_presat.jsonl')
    with open(cert_path, 'w') as cf:
        for idx, h in enumerate(hits):
            aq = h['alpha_q']
            m = h['m']
            n = pb.level_counts(h['lam'], aq)
            nvec = tuple(n[u] for u in range(1, 10))
            b = cache[(nvec, m)]
            S = kdc.level_sizes_from_lam(h['lam'], 9)
            nd = {u: n[u] for u in range(1, 10)}
            lo, hi = h['rho']
            chars = []
            for rho in range(lo, hi + 1):
                tot += 1
                if b[rho] < aq:
                    chars.append('B'); B += 1; bym_B[m] += 1; continue
                if kdc.kdc_kill(S, 9, m, rho):
                    chars.append('K'); K += 1; bym_K[m] += 1; continue
                key = (m, rho)
                caps = capcache.get(key)
                if caps is None:
                    caps = rb.region_caps_split(m, rho)
                    capcache[key] = caps
                if has_alloc(nd, m, rho, aq, caps):
                    chars.append('R'); alive += 1; bym_R[m] += 1
                    bym[m] += 1; sl[b[rho] - aq] += 1
                else:
                    chars.append('A'); A += 1; bym_A[m] += 1
            rec = dict(Delta=D, idx=idx, lam={str(k): v for k, v in sorted(h['lam'].items())},
                       m=m, n=h['n'], alpha_q=aq, h=h['h'],
                       rho_lo=lo, rho_hi=hi, calls=hi - lo + 1,
                       status=''.join(chars), bound=b, source='certs/delta44_presat.jsonl')
            cf.write(json.dumps(rec, sort_keys=True) + '\n')
    summ = dict(Delta=D, partitions=cnt, hits=len(hits), calls=tot,
                B=B, K=K, A=A, residual=alive,
                residual_by_m={str(k): v for k, v in sorted(bym.items())},
                B_by_m={str(k): v for k, v in sorted(bym_B.items())},
                K_by_m={str(k): v for k, v in sorted(bym_K.items())},
                A_by_m={str(k): v for k, v in sorted(bym_A.items())},
                R_by_m={str(k): v for k, v in sorted(bym_R.items())},
                residual_by_slack={str(k): v for k, v in sorted(sl.items())},
                elapsed_seconds=round(time.time() - t0, 1))
    with open(os.path.join(HERE, f'certs/delta{D}_presat_summary.json'), 'w') as f:
        json.dump(summ, f, indent=1, sort_keys=True)
    print(json.dumps({k: v for k, v in summ.items()
                      if k in ('Delta', 'partitions', 'hits', 'calls', 'B', 'K', 'A',
                               'residual', 'elapsed_seconds')}), flush=True)
    print('filter_time', round(time.time() - t2, 1), flush=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Independent audit of m7 settle_t35.py job classification:
  * compare exact K3 and DH job sets vs m6 audit_t35_smallq_jobs.jsonl;
  * independently enumerate A1=1, k=3 dominance-failing branch for t=35
    and compare counts/stats/job set with m7 certs/t35_jobs.json.
All exact integer arithmetic.
"""
import os, sys, json, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm7')
sys.path.insert(0, HERE)
import audit_t35_core as CORE

T = 35


def parts_le_tuple(rem, mx):
    if rem == 0:
        return ((),)
    if rem < 0 or mx <= 0:
        return ()
    mx = min(mx, rem)
    out = []
    for first in range(mx, 0, -1):
        for rest in parts_le_tuple(rem - first, first):
            out.append((first,) + rest)
    return tuple(out)


def a1_branch():
    counts = Counter(); jobs = set()
    ncases = nb4 = nimp = nclos = 0
    for q in range(41, 2 * T + 12):
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, (q + 1) // 2 + 1):
                R = T + 1 + A2 + A3 - q
                if R < 0:
                    continue
                for mu in parts_le_tuple(R, maxrest):
                    lam = [q - 1, q - A2, q - A3] + list(mu)
                    h, pa, pp, pm, zp = CORE.pair_counts_ind(lam, q)
                    bm = CORE.bad_m_ind(q, T, h, pa, pp, pm, zp)
                    ncases += 1
                    if not bm:
                        nb4 += 1
                        continue
                    Mmu = mu[0] if mu else 0
                    M0 = max(q - A3, Mmu)
                    A1 = 1
                    assert (q - A1 - A2 - 1 > M0) and (q - 2 * A1 - 1 > M0), (q, A2, A3, mu)
                    if A2 == 2 and Mmu < q - A3 - 2:
                        nimp += 1
                        continue
                    bad3 = [m for m in bm if m % 3 == 0]
                    if not bad3:
                        nclos += 1
                        continue
                    Delta = 2 * q + T
                    for m in bad3:
                        maxD0 = m * Delta // (q + Delta)
                        bmv = CORE.b_match_ind(q, lam, h, m)
                        if bmv <= maxD0:
                            counts['A1_Bmatch'] += 1
                            continue
                        counts['A1_SAT_jobs'] += 1
                        jobs.add(('A1', q, T, m, (1, A2, A3), tuple(mu)))
    stats = dict(cases=ncases, b4_killed=nb4, impossible=nimp, closure_killed=nclos)
    return counts, stats, jobs


def audit_survivors():
    sys.path.insert(0, os.path.join(M7, 'inherited'))
    import m8_verify_helpers as H
    summaries, surv = H.parse_sq(os.path.join(HERE, 'm7_snapshot_sq_t35.out'))
    counts = Counter(); jobs = set()
    for r in surv:
        q, A, mu, h = r['q'], r['A'], r['mu'], r['h']
        lam = [q - a for a in A] + list(mu)
        h2, pa, pp, pm, zp = CORE.pair_counts_ind(lam, q)
        assert (h2, pa, pp, pm, zp) == (h, r['pa'], r['pp'], r['pm'], r['zp'])
        bm = CORE.bad_m_ind(q, T, h, pa, pp, pm, zp)
        Delta = 2 * q + T
        if r['kind'] == 'K5_SURV':
            counts['K5'] += 1
            continue
        if r['kind'] == 'K3_SURV':
            As = sorted(A); A1, A2 = As[0], As[1]
            Mrest = max([q - a for a in As[2:]] + list(mu)) if (len(As) > 2 or mu) else 0
            assert (q - A1 - A2 - 1 > Mrest) and (q - 2 * A1 - 1 > Mrest)
            bad3 = [m for m in bm if m % 3 == 0]
            if not bad3:
                counts['K3_closure'] += 1
            else:
                for m in bad3:
                    maxD0 = m * Delta // (q + Delta)
                    if CORE.b_match_ind(q, lam, h, m) <= maxD0:
                        counts['K3_Bmatch'] += 1
                    else:
                        counts['K3_SAT_jobs'] += 1
                        jobs.add(('K3', q, T, m, tuple(A), tuple(mu)))
            continue
        for m in bm:
            maxD0 = m * Delta // (q + Delta)
            if CORE.b_match_ind(q, lam, h, m) <= maxD0:
                counts['DH_Bmatch'] += 1
            else:
                # independent parity check
                As = sorted(A); A1 = As[0]
                pk = False
                if m % 2 == 0 and list(A).count(A1) == 1:
                    du = q - A1
                    others = list(lam); others.remove(du)
                    if (not others) or q - 2 * A1 - 1 > max(others):
                        maxo = max(others) if others else 0
                        for theta in range(1, maxo + 2):
                            P = [v for v in others if v >= theta]
                            if len(P) % 2 == 1 and all(v - A1 - 1 >= theta for v in P):
                                pk = True; break
                if pk:
                    counts['DH_parity'] += 1
                else:
                    counts['DH_SAT_jobs'] += 1
                    jobs.add(('DH', q, T, m, tuple(A), tuple(mu)))
    return counts, jobs


def main():
    t0 = time.time()
    m7data = json.load(open(os.path.join(HERE, 'm7_snapshot_t35_jobs.json')))
    m7jobs = set((j[0], j[1], j[2], j[3], tuple(j[4]), tuple(j[5]))
                 for j in m7data['jobs'])
    counts, jobs = audit_survivors()
    counts_a1, stats_a1, jobs_a1 = a1_branch()
    counts.update(counts_a1)
    jobs |= jobs_a1
    assert jobs == m7jobs, (len(jobs), len(m7jobs),
                            len(jobs - m7jobs), len(m7jobs - jobs))
    for k, v in m7data['counts'].items():
        assert counts.get(k, 0) == v, (k, counts.get(k, 0), v)
    for k, v in counts.items():
        assert m7data['counts'].get(k, 0) == v, (k, v, m7data['counts'].get(k, 0))
    assert stats_a1 == m7data['stats'], (stats_a1, m7data['stats'])
    tasks = sum(m - 1 for (_, _, _, m, _, _) in m7jobs)
    out = dict(total_jobs=len(m7jobs), total_cnf_tasks=tasks,
               counts=dict(counts), a1_stats=stats_a1,
               elapsed_seconds=round(time.time() - t0, 1),
               status="T35 SETTLE JOB AUDIT PASSED (current B_match rules)")
    json.dump(out, open(os.path.join(HERE, 'audit_t35_settle_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()

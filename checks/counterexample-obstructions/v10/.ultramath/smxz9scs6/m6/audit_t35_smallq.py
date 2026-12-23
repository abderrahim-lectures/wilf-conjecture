#!/usr/bin/env python3
"""Independent exact audit of m7/d4 t=35 small-q branch survivor outputs.

Parses sq35_k3.out, sq35_k3dh.out, sq35_k4.out, sq35_k4dh.out, sq35_k5.out;
for every *_SURV row independently recomputes:
  * pair_counts (h,Pany,Ppos,pos_mult,Zpos) and minf value;
  * exact bad_m list where refined B4 is negative;
  * kill classification: closure (no bad 3|m), exact B_match flow,
    involution parity, five-subset K5 lemma, or leftover SAT job.
Reports per-branch survivor counts, kill counts, residual SAT candidates.
All integer arithmetic, no floating point.
"""
import os, sys, re, json, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm7', 'work')
sys.path.insert(0, HERE)
import audit_t35_core as CORE

T = 35


def parse_rows(fn):
    rows = []
    summaries = {}
    for line in open(fn):
        line = line.strip()
        if not line:
            continue
        toks = line.split()
        kind = toks[0]
        if 'SUMMARY' in kind:
            kv = {}
            for tok in toks[1:]:
                if '=' in tok:
                    k, v = tok.split('=', 1)
                    kv[k] = v
            summaries[kind] = kv
            continue
        kv = {}
        for tok in toks[1:]:
            if '=' in tok:
                k, v = tok.split('=', 1)
                kv[k] = v
        mu_m = re.search(r'mu=\(([^)]*)\)', line)
        mu = tuple(int(x) for x in mu_m.group(1).split(',') if x.strip()) if mu_m else ()
        if 'A' in kv and kv['A'].startswith('('):
            A = tuple(int(x) for x in kv['A'].strip('()').split(',') if x.strip())
        else:
            A = tuple(int(kv[f'A{i}']) for i in range(1, 4) if f'A{i}' in kv)
        rows.append(dict(kind=kind, q=int(kv['q']), A=A, mu=mu,
                         h=int(kv['h']), pa=int(kv['pa']), pp=int(kv['pp']),
                         pm=int(kv['pm']), zp=int(kv['zp']),
                         minf=int(kv['minf'])))
    return summaries, rows


def minf_ind(q, h, pa, pp, pm, zp):
    Delta = 2 * q + T
    m0 = max(20, h + 1)
    mstar = max(pa - pp + h + 1, pa - min(pm, zp) + h + 1)
    m_pos = (pa * (q + Delta) + Delta - 1) // Delta
    m_end = max(m0, mstar, m_pos) + 2
    best = None
    for m in range(m0, m_end + 1):
        B4 = min(pa, pp + m - 1 - h, m - 1 - h + min(pm, zp))
        val = m * Delta - B4 * (q + Delta)
        if best is None or val < best:
            best = val
    assert best < 0
    return best


def parity_kill(q, A, mu, h, m):
    if m % 2 != 0:
        return False
    As = sorted(A)
    A1 = As[0]
    if list(A).count(A1) != 1:
        return False
    lam = [q - a for a in A] + list(mu)
    du = q - A1
    others = list(lam)
    others.remove(du)
    if others and not (q - 2 * A1 - 1 > max(others)):
        return False
    maxo = max(others) if others else 0
    for theta in range(1, maxo + 2):
        P = [v for v in others if v >= theta]
        if len(P) % 2 == 1 and all(v - A1 - 1 >= theta for v in P):
            return True
    return False


def audit_branch(name):
    fn = os.path.join(HERE, f'm7_snapshot_sq35_{name.lower()}.out')
    summaries, rows = parse_rows(fn)
    surv = [r for r in rows if '_SURV' in r['kind']]
    counts = Counter()
    sat_jobs = []
    seen = set()
    for r in surv:
        key = (r['kind'], r['q'], r['A'], r['mu'])
        assert key not in seen
        seen.add(key)
        q, A, mu, h = r['q'], r['A'], r['mu'], r['h']
        lam = [q - a for a in A] + list(mu)
        h2, pa, pp, pm, zp = CORE.pair_counts_ind(lam, q)
        assert (h2, pa, pp, pm, zp) == (h, r['pa'], r['pp'], r['pm'], r['zp']), (name, r, (h2, pa, pp, pm, zp))
        mf = minf_ind(q, h, pa, pp, pm, zp)
        assert mf == r['minf'], (name, r, mf)
        bm = CORE.bad_m_ind(q, T, h, pa, pp, pm, zp)
        assert bm and all(m * (2 * q + T) - min(pa, pp + m - 1 - h, m - 1 - h + min(pm, zp)) * (q + (2 * q + T)) < 0 for m in bm)
        if r['kind'] == 'K5_SURV':
            assert bm == [21], (name, r, bm)
            counts['K5 killed (5-subset lemma)'] += 1
            continue
        if r['kind'] == 'K3_SURV':
            As = sorted(A)
            A1, A2 = As[0], As[1]
            Mrest = max([q - a for a in As[2:]] + list(mu)) if (len(As) > 2 or mu) else 0
            closure = (q - A1 - A2 - 1 > Mrest) and (q - 2 * A1 - 1 > Mrest)
            assert closure, (name, r, Mrest)
            bad_mult3 = [m for m in bm if m % 3 == 0]
            if not bad_mult3:
                counts['K3 killed (closure forces 3|m, no bad multiple of 3)'] += 1
            else:
                counts['K3 SAT-job candidates (3|m in bad_m)'] += len(bad_mult3)
                for m in bad_mult3:
                    sat_jobs.append((name, q, T, m, A, mu))
            continue
        # K3DH / K4DH
        for m in bm:
            maxD0 = m * (2 * q + T) // (q + (2 * q + T))
            f = CORE.b_match_ind(q, lam, h, m)
            if f <= maxD0:
                counts[f'{r["kind"]} killed by B_match flow'] += 1
            elif parity_kill(q, A, mu, h, m):
                counts[f'{r["kind"]} killed by involution parity'] += 1
            else:
                counts[f'{r["kind"]} SAT-job candidates'] += 1
                sat_jobs.append((name, q, T, m, A, mu))
    out = dict(branch=name, summaries=summaries, surv_rows=len(surv),
               kill_counts=dict(sorted(counts.items())),
               sat_candidates=sat_jobs[:50], sat_candidate_count=len(sat_jobs))
    print(f"{name}: surv={len(surv)} {dict(sorted(counts.items()))} sat_candidates={len(sat_jobs)}", flush=True)
    return out, sat_jobs


def main():
    t0 = time.time()
    res = []
    alljobs = []
    for name in ('K3', 'K3DH', 'K4', 'K4DH', 'K5'):
        r, jobs = audit_branch(name)
        res.append(r)
        alljobs.extend(jobs)
    total_sat = sum(r['sat_candidate_count'] for r in res)
    out = dict(branches=res, sat_candidate_count_total=total_sat,
               elapsed_seconds=round(time.time() - t0, 1),
               status="T35 SMALLQ SURVIVOR AUDIT DONE")
    with open(os.path.join(HERE, 'audit_t35_smallq_jobs.jsonl'), 'w') as f:
        for j in alljobs:
            f.write(json.dumps(dict(branch=j[0], q=j[1], t=j[2], m=j[3],
                                    A=list(j[4]), mu=list(j[5])), sort_keys=True) + '\n')
    json.dump(out, open(os.path.join(HERE, 'audit_t35_smallq_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(out['status'], 'sat_candidate_count_total=', total_sat,
          f"elapsed={out['elapsed_seconds']}s")


if __name__ == '__main__':
    main()

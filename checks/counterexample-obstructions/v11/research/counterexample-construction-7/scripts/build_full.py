#!/usr/bin/env python3
"""Merge exact per-call sweep records into canonical full certificates for
Delta=43 and Delta=44 (CC7). Reads CC6 census/filter inputs read-only and
CC6 partial + CC7 new sweep outputs; writes CC7 certs/full_deltaDD.jsonl,
certs/calls_deltaDD.jsonl and certs/deltaDD_summary.json.
"""
import os, sys, json, glob, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
CC6 = os.path.join(ROOT, 'research', 'counterexample-construction-6')
sys.path.insert(0, os.path.join(CC6, 'lib'))
import scan_pq1_hits as sph, pairbound as pb, kdc
sys.path.insert(0, os.path.join(BASE, 'scripts'))
from sweep_correct import reflection_affected

def glob_pat(base, pat):
    return sorted(glob.glob(os.path.join(base, pat)))

def load_sweep(paths):
    res = {}
    for p in paths:
        for line in open(p):
            if line.strip():
                r = json.loads(line)
                key = (int(r['idx']), int(r['rho']))
                if key in res:
                    raise AssertionError(('duplicate sweep key', key, p))
                res[key] = r
    return res

def merge_valid(hits, surv, old_paths, new_paths):
    """Keep old records only if pre-SAT-empty or reflection-unaffected;
    load all corrected records; reject duplicates with different status."""
    res = {}
    kept_old = 0; dropped_aff = 0
    for p in old_paths:
        for line in open(p):
            if not line.strip(): continue
            r = json.loads(line)
            k = (int(r['idx']), int(r['rho']))
            assert k in surv, ('old key not survivor', k, p)
            if r['status'] == 'E' or not reflection_affected(hits[k[0]], k[1], 9):
                if k in res:
                    assert res[k]['status'] == r['status']
                res[k] = r; kept_old += 1
            else:
                dropped_aff += 1
    for p in new_paths:
        for line in open(p):
            if not line.strip(): continue
            r = json.loads(line)
            k = (int(r['idx']), int(r['rho']))
            assert k in surv, ('new key not survivor', k, p)
            assert r.get('reflection') == 'correct', ('not corrected', k, p)
            if k in res:
                assert res[k]['status'] == r['status'], ('conflict', k)
            res[k] = r
    print('merge_valid: kept_old_records=%d dropped_buggy_affected=%d merged=%d new=%d'
          % (kept_old, dropped_aff, len(res), len(res) - kept_old))
    return res

def build43():
    cnt, hits = sph.partition_hits(9, 43)
    assert cnt == 14008 and len(hits) == 26460
    cache = {}
    for line in open(os.path.join(CC6, 'certs', 'bounds_cache_delta43.jsonl')):
        if line.strip():
            r = json.loads(line); cache[(tuple(r['n']), r['m'])] = r['bounds']
    kill = {}
    for line in open(os.path.join(CC6, 'certs', 'arith_kill_delta43.jsonl')):
        if line.strip():
            r = json.loads(line); kill[(int(r['idx']), int(r['rho']))] = r['status']
    surv = set()
    for line in open(os.path.join(CC6, 'certs', 'arith_surv_delta43.jsonl')):
        if line.strip():
            r = json.loads(line); surv.add((int(r['idx']), int(r['rho'])))
    alive = set(kill) | set(surv)
    assert len(alive) == 152280 and len(kill) == 105382 and len(surv) == 46898
    old_paths = (glob_pat(os.path.join(CC6, 'work'), 'cert43_s[0-9].jsonl')
                 + glob_pat(os.path.join(CC6, 'work'), 'cert43_sr[0-9].jsonl')
                 + glob_pat(os.path.join(BASE, 'certs'), 'cert43_s[0-9].jsonl')
                 + glob_pat(os.path.join(BASE, 'certs'), 'cert43_sub[0-9]*.jsonl'))
    new_paths = glob_pat(os.path.join(BASE, 'certs_correct'), 'cert43_c[0-9]*.jsonl')
    sweep = merge_valid(hits, surv, old_paths, new_paths)
    assert len(sweep) == len(surv) and set(sweep) == surv, (len(sweep), len(surv))
    # write merged per-call records
    callpath = os.path.join(BASE, 'certs', 'calls_delta43.jsonl')
    with open(callpath, 'w') as f:
        for k in sorted(sweep):
            r = sweep[k]
            assert r['status'] in ('U', 'E'), (k, r['status'])
            f.write(json.dumps(r, sort_keys=True) + '\n')
    outpath = os.path.join(BASE, 'certs', 'full_delta43.jsonl')
    tot = Counter(); nrec = 0; missing = []; sat_total = 0
    with open(outpath, 'w') as fout:
        for idx, h in enumerate(hits):
            m = h['m']; aq = h['alpha_q']; lo, hi = h['rho']
            n = pb.level_counts(h['lam'], aq)
            nvec = tuple(n[u] for u in range(1, 10))
            b = cache[(nvec, m)]
            S = kdc.level_sizes_from_lam(h['lam'], 9)
            sts = []; witnesses = []; by = Counter(); miss = []
            for rho in range(lo, hi + 1):
                if b[rho] < aq:
                    ch = 'B'
                elif kdc.kdc_kill(S, 9, m, rho):
                    ch = 'K'
                elif (idx, rho) not in alive:
                    ch = 'A'
                elif (idx, rho) in kill:
                    kv = kill[(idx, rho)]
                    ch = 'C' if kv == 'P' else 'R'
                else:
                    sr = sweep.get((idx, rho))
                    if sr is None:
                        ch = '?'; miss.append(rho)
                    else:
                        ch = sr['status']
                        if ch == 'S':
                            sat_total += 1; witnesses.append(sr)
                sts.append(ch); by[ch] += 1
            if miss:
                missing.append((idx, miss))
            rec = dict(Delta=43, idx=idx, lam={str(k): v for k, v in sorted(h['lam'].items())},
                       m=m, n=h['n'], alpha_q=aq, rho_lo=lo, rho_hi=hi, bound=b,
                       calls=hi - lo + 1, status=''.join(sts),
                       by_status=dict(sorted(by.items())), sat=by.get('S', 0),
                       witnesses=witnesses,
                       source='CC6_census+filter + CC6_partial + CC7_remaining_PT_glucose42')
            fout.write(json.dumps(rec, sort_keys=True) + '\n')
            tot.update(by); nrec += 1
    assert not missing, missing[:5]
    assert sat_total == 0
    summ = dict(Delta=43, partitions=14008, hits=26460, calls=625495,
                B=tot.get('B', 0), K=tot.get('K', 0), A=tot.get('A', 0),
                C=tot.get('C', 0), R=tot.get('R', 0), U=tot.get('U', 0),
                E=tot.get('E', 0), S=tot.get('S', 0), missing=0,
                sweep_records=len(sweep), survivors=len(surv),
                kill_capacity=104927, kill_reflection=455)
    json.dump(summ, open(os.path.join(BASE, 'certs', 'delta43_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print('Delta=43 built:', nrec, 'hits; totals', dict(sorted(tot.items())))

def build44():
    cnt, hits = sph.partition_hits(9, 44)
    assert cnt == 15761 and len(hits) == 33947
    pres = {}
    for line in open(os.path.join(CC6, 'delta44', 'presat.jsonl')):
        if line.strip():
            r = json.loads(line); pres[int(r['idx'])] = r
    assert len(pres) == len(hits)
    kill = {}
    for line in open(os.path.join(CC6, 'delta44', 'arith_kill_delta44.jsonl')):
        if line.strip():
            r = json.loads(line); kill[(int(r['idx']), int(r['rho']))] = r['status']
    surv = set()
    for line in open(os.path.join(CC6, 'delta44', 'arith_surv_delta44.jsonl')):
        if line.strip():
            r = json.loads(line); surv.add((int(r['idx']), int(r['rho'])))
    assert len(kill) == 149503 and len(surv) == 74027 and set(kill).isdisjoint(surv)
    old_paths = (glob_pat(os.path.join(CC6, 'work'), 'cert44_sr[0-9].jsonl')
                 + glob_pat(os.path.join(BASE, 'certs'), 'cert44_s[0-9].jsonl')
                 + glob_pat(os.path.join(BASE, 'certs'), 'cert44_sub[0-9]*.jsonl'))
    new_paths = glob_pat(os.path.join(BASE, 'certs_correct'), 'cert44_c[0-9]*.jsonl')
    sweep = merge_valid(hits, surv, old_paths, new_paths)
    assert len(sweep) == len(surv) and set(sweep) == surv, (len(sweep), len(surv))
    callpath = os.path.join(BASE, 'certs', 'calls_delta44.jsonl')
    with open(callpath, 'w') as f:
        for k in sorted(sweep):
            r = sweep[k]
            assert r['status'] in ('U', 'E'), (k, r['status'])
            f.write(json.dumps(r, sort_keys=True) + '\n')
    outpath = os.path.join(BASE, 'certs', 'full_delta44.jsonl')
    tot = Counter(); nrec = 0; missing = []; sat_total = 0
    with open(outpath, 'w') as fout:
        for idx, h in enumerate(hits):
            pr = pres[idx]; lo, hi = h['rho']
            sts = []; by = Counter(); miss = []
            for j, rho in enumerate(range(lo, hi + 1)):
                base = pr['status'][j]
                if base in 'BKA':
                    ch = base
                else:
                    key = (idx, rho)
                    if key in kill:
                        ch = 'C' if kill[key] == 'P' else 'R'
                    else:
                        sr = sweep.get(key)
                        if sr is None:
                            ch = '?'; miss.append(rho)
                        else:
                            ch = sr['status']
                            if ch == 'S': sat_total += 1
                sts.append(ch); by[ch] += 1
            if miss:
                missing.append((idx, miss))
            rec = dict(Delta=44, idx=idx, lam={str(k): v for k, v in sorted(h['lam'].items())},
                       m=h['m'], n=h['n'], alpha_q=h['alpha_q'], rho_lo=lo, rho_hi=hi,
                       bound=pr['bound'], calls=hi - lo + 1, status=''.join(sts),
                       by_status=dict(sorted(by.items())), sat=by.get('S', 0),
                       witnesses=[],
                       source='CC6_delta44_presat+filter + CC6_partial + CC7_remaining_PT_glucose42')
            fout.write(json.dumps(rec, sort_keys=True) + '\n')
            tot.update(by); nrec += 1
    assert not missing, missing[:5]
    assert sat_total == 0
    summ = dict(Delta=44, partitions=15761, hits=33947, calls=901722,
                B=tot.get('B', 0), K=tot.get('K', 0), A=tot.get('A', 0),
                C=tot.get('C', 0), R=tot.get('R', 0), U=tot.get('U', 0),
                E=tot.get('E', 0), S=tot.get('S', 0), missing=0,
                sweep_records=len(sweep), survivors=len(surv),
                kill_capacity=148792, kill_reflection=711)
    json.dump(summ, open(os.path.join(BASE, 'certs', 'delta44_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print('Delta=44 built:', nrec, 'hits; totals', dict(sorted(tot.items())))

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    t0 = time.time()
    if which in ('43', 'all'): build43()
    if which in ('44', 'all'): build44()
    print('elapsed', round(time.time() - t0, 1))

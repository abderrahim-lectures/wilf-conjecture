#!/usr/bin/env python3
"""Exact sweep for q=9, p_q=1 Delta=41 formal hits with KDC closure filter.

Per (hit,rho):
  B = old arc-aware pair bound N(rho) < alpha_q
  K = Kneser divisor closure criterion violation (kdc.py; exact integers)
  E = pre-SAT empty encoder
  U = exact carry-form CNF UNSAT (cadical195)
  S = SAT model (decoded and checked by sat_realise.check_semigroup)

Exact integer arithmetic; no floating point in any certificate assertion.
"""
import sys, os, json, time, argparse, glob
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sat_realise as sr
import sat_exist as se
import sat_slackk as sk
import scan_pq1_hits as sph
import pairbound as pb
import kdc


def load_cache(path):
    cache = {}
    if path and os.path.exists(path):
        for line in open(path):
            if line.strip():
                r = json.loads(line)
                cache[(tuple(r['n']), r['m'])] = r['bounds']
    return cache


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('delta', type=int)
    ap.add_argument('--tasks-file', required=True)
    ap.add_argument('--cert', required=True)
    ap.add_argument('--resume', action='store_true')
    ap.add_argument('--time-budget', type=float, default=1e9)
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--cache', default='bounds_cache_delta41.jsonl')
    ap.add_argument('--max-hits', type=int, default=0)
    ap.add_argument('--slack-max', type=int, default=4)
    args = ap.parse_args()
    D = args.delta
    q = 9
    t_start = time.time()
    cache = load_cache(args.cache)
    cnt, hits = sph.partition_hits(q, D)
    allowed = []
    for line in open(args.tasks_file):
        if line.strip():
            allowed.append(int(line.strip()))
    todo = sorted(set(allowed))
    done = set()
    if args.resume and os.path.exists(args.cert):
        for line in open(args.cert):
            if line.strip():
                r = json.loads(line)
                done.add((r['Delta'], r['idx']))
    print(f"=== Delta={D} |L|={q+D} tasks={len(todo)} done={len(done)} solver={args.solver} ===", flush=True)
    out = open(args.cert, 'a', buffering=1)
    processed = 0
    calls_done = sat_done = empty_done = bound_done = kdc_done = 0
    t_hits = time.time()
    for idx in todo:
        if (D, idx) in done:
            continue
        if args.max_hits and processed >= args.max_hits:
            break
        if time.time() - t_start > args.time_budget:
            print("TIME BUDGET REACHED", flush=True)
            break
        h = hits[idx]
        m, n, aq = h['m'], h['n'], h['alpha_q']
        lo, hi = h['rho']
        nvec = tuple(pb.level_counts(h['lam'], aq)[u] for u in range(1, 10))
        b = cache[(nvec, m)]
        S = kdc.level_sizes_from_lam(h['lam'], q)
        lm = Counter({q - d: mult for d, mult in h['lam'].items()})
        lm[q] += m - 1 - h['h']
        t0 = time.time()
        status = []
        witnesses = []
        empty = sat = kcount = 0
        for rho in range(lo, hi + 1):
            if b[rho] < aq:
                status.append('B'); bound_done += 1; continue
            if kdc.kdc_kill(S, q, m, rho):
                status.append('K'); kdc_done += 1; kcount += 1; continue
            slack = b[rho] - aq
            calls_done += 1
            if slack <= args.slack_max:
                built = sk.build_cnf_slackk(m, q, rho, lm, n, pq=1, slack=slack)
            else:
                built = se.build_cnf_exist(m, q, rho, lm, n, pq=1)
            if built is None:
                status.append('E'); empty += 1; empty_done += 1; continue
            cnf = built[0]
            satres, model = sr.solve_cnf(cnf, solver_name=args.solver)
            if satres:
                lev = sr.decode(model, built[1], built[2], m)
                chk = sr.check_semigroup(m, q, rho, lev)
                p = chk['prim_by_level']
                e = sum(p.values()) + 1
                ell = q + sum(q - lev[r] for r in range(1, m))
                c = q * m - rho
                W = e * ell - c
                status.append('S'); sat += 1; sat_done += 1
                witnesses.append(dict(rho=rho, lev=[lev[r] for r in range(m)],
                                      p={str(k): v for k, v in p.items()},
                                      e=e, ell=ell, W=W))
                print(f"SAT Delta={D} idx={idx} lam={h['lam']} m={m} n={n} aq={aq} rho={rho} e={e} ell={ell} W={W}", flush=True)
            else:
                status.append('U')
        rec = dict(Delta=D, idx=idx, lam={str(k): v for k, v in sorted(h['lam'].items())},
                   m=m, n=n, alpha_q=aq, rho_lo=lo, rho_hi=hi,
                   bound=b, calls=len(range(lo, hi + 1)), status=''.join(status),
                   empty=empty, kdc=kcount, sat=sat, witnesses=witnesses,
                   elapsed_seconds=round(time.time() - t0, 3))
        out.write(json.dumps(rec, sort_keys=True) + "\n")
        processed += 1
        if processed % 20 == 0 or sat:
            dt = time.time() - t_hits
            print(f"progress {processed}/{len(todo)} idx={idx} m={m} calls={len(status)} "
                  f"K={kcount} U/surv={calls_done} E={empty_done} S={sat_done} "
                  f"elapsed={dt:.1f}s rate={dt/max(1,processed):.2f}s/hit", flush=True)
    out.close()
    print(f"=== SUMMARY Delta={D}: processed={processed} calls_solved={calls_done} "
          f"B={bound_done} K={kdc_done} E={empty_done} S={sat_done} "
          f"elapsed={time.time()-t_start:.1f}s ===", flush=True)


if __name__ == '__main__':
    main()

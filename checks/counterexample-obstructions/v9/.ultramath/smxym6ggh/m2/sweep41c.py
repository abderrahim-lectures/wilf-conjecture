#!/usr/bin/env python3
"""Exact Delta=41 sweep, final version.

Per (hit,rho):
  B = old arc-aware pair bound N(rho) < alpha_q
  K = Kneser divisor closure violation
  A = allocation filter: no H-level allocation passes both the
      region target-capacity bound (regionbound) and P_h >= alpha_q
  E = pre-SAT empty
  U = allocation-refined single-selector exact carry-form CNF UNSAT
  S = SAT model (decoded and checked by check_semigroup)
"""
import sys, os, json, time, argparse
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sat_realise as sr
import sat_exist as se
import sat_slackk as sk
import scan_pq1_hits as sph
import pairbound as pb
import kdc
import regionbound as rb
import sat_alloc as sa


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
    ap.add_argument('--allocation-only-count', action='store_true')
    args = ap.parse_args()
    D = args.delta; q = 9
    t_start = time.time()
    cache = load_cache(args.cache)
    cnt, hits = sph.partition_hits(q, D)
    todo = sorted(set(int(x) for x in open(args.tasks_file) if x.strip()))
    done = set()
    if args.resume and os.path.exists(args.cert):
        for line in open(args.cert):
            if line.strip():
                r = json.loads(line)
                done.add((r['Delta'], r['idx']))
    print(f"=== Delta={D} tasks={len(todo)} done={len(done)} solver={args.solver} ===", flush=True)
    out = open(args.cert, 'a', buffering=1)
    capcache = {}
    processed = 0; cnf_done = sat_done = empty_done = bound_done = kdc_done = alloc_done = 0
    t_hits = time.time()
    for idx in todo:
        if (D, idx) in done:
            continue
        if args.max_hits and processed >= args.max_hits:
            break
        if time.time() - t_start > args.time_budget:
            print("TIME BUDGET REACHED", flush=True); break
        h = hits[idx]
        m, n, aq = h['m'], h['n'], h['alpha_q']
        lo, hi = h['rho']
        nfull = pb.level_counts(h['lam'], aq)
        nvec = tuple(nfull[u] for u in range(1, 10))
        b = cache[(nvec, m)]
        S = kdc.level_sizes_from_lam(h['lam'], q)
        lm = Counter({q - d: mult for d, mult in h['lam'].items()})
        lm[q] += m - 1 - h['h']
        n_dict = {u: nfull[u] for u in range(1, 10)}
        t0 = time.time()
        status = []; witnesses = []
        empty = sat = kcount = acount = 0
        for rho in range(lo, hi + 1):
            if b[rho] < aq:
                status.append('B'); bound_done += 1; continue
            if kdc.kdc_kill(S, q, m, rho):
                status.append('K'); kdc_done += 1; kcount += 1; continue
            key = (m, rho)
            caps = capcache.get(key)
            if caps is None:
                caps = rb.region_caps_split(m, rho); capcache[key] = caps
            allocs = sa.get_allocations(n_dict, m, rho, aq, caps=caps)
            if not allocs:
                status.append('A'); alloc_done += 1; acount += 1; continue
            slack = b[rho] - aq
            res, info = sa.solve_call_single(m, q, rho, lm, n, 1, aq, slack,
                                             allocs, solver_name=args.solver,
                                             slack_max=args.slack_max)
            if res == 'empty':
                status.append('E'); empty += 1; empty_done += 1; continue
            cnf_done += 1
            if res == 'unsat':
                status.append('U')
            else:
                model, built, hd = info
                lev = sr.decode(model, built[1], built[2], m)
                chk = sr.check_semigroup(m, q, rho, lev)
                p = chk['prim_by_level']
                e = sum(p.values()) + 1
                ell = q + sum(q - lev[r] for r in range(1, m))
                W = e * ell - (q * m - rho)
                status.append('S'); sat += 1; sat_done += 1
                witnesses.append(dict(rho=rho, alloc=hd,
                                      lev=[lev[r] for r in range(m)],
                                      p={str(k): v for k, v in p.items()},
                                      e=e, ell=ell, W=W))
                print(f"SAT Delta={D} idx={idx} lam={h['lam']} m={m} n={n} aq={aq} rho={rho} e={e} ell={ell} W={W}", flush=True)
        rec = dict(Delta=D, idx=idx, lam={str(k): v for k, v in sorted(h['lam'].items())},
                   m=m, n=n, alpha_q=aq, rho_lo=lo, rho_hi=hi, bound=b,
                   calls=hi - lo + 1, status=''.join(status), empty=empty,
                   kdc=kcount, alloc=acount, sat=sat, witnesses=witnesses,
                   elapsed_seconds=round(time.time() - t0, 3))
        out.write(json.dumps(rec, sort_keys=True) + "\n")
        processed += 1
        if processed % 20 == 0 or sat:
            dt = time.time() - t_hits
            print(f"progress {processed}/{len(todo)} idx={idx} m={m} calls={len(status)} "
                  f"K={kcount} A={acount} solved={cnf_done} E={empty_done} S={sat_done} "
                  f"elapsed={dt:.1f}s rate={dt/max(1,processed):.2f}s/hit", flush=True)
    out.close()
    print(f"=== SUMMARY: processed={processed} cnf={cnf_done} B={bound_done} K={kdc_done} "
          f"A={alloc_done} E={empty_done} S={sat_done} elapsed={time.time()-t_start:.1f}s ===", flush=True)


if __name__ == '__main__':
    main()

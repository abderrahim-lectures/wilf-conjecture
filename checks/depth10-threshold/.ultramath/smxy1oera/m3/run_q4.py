#!/usr/bin/env python3
"""Resumable exact runner for the q=4, |L|=21 open task list.

Usage:
  python3 run_q4.py [--limit N] [--timeout SEC] [--solver PATH] [--out FILE] [--shuffle-seed S]
All arithmetic exact; solver is cadical or kissat on the exact full-Kunz CNF.
"""
import os, sys, json, time, argparse, hashlib
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'pipe'))
from fast_solver import build_cnf_fast, solve_cnf

def decode_check(model, var, q, m, rho, lam, T, b, dom):
    byr = {}
    for (r, v), x in var.items():
        byr.setdefault(r, []).append((v, x))
    d = {}
    errs = []
    for r in range(1, m):
        got = [v for v, x in byr[r] if x in model]
        if len(got) != 1:
            errs.append('residue_%d_got_%s' % (r, got))
            if not got:
                return False, None, None, errs
        d[r] = got[0]
    mult = Counter(d[r] for r in range(1, m) if d[r] > 0)
    if mult != Counter(lam):
        errs.append('mult_mismatch')
    if d.get(m - 1 - rho) != 0:
        errs.append('rstar_nonzero')
    k = {r: b[r] - d[r] for r in range(1, m)}
    if any(k[r] < 1 for r in range(1, m)):
        errs.append('k_nonpositive')
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[t]:
                errs.append('kunz_%d_%d_%d' % (i, j, t))
                break
        if any(e.startswith('kunz') for e in errs):
            break
    dec = set()
    for i in range(1, m):
        if d[i] == 0:
            continue
        for j in range(i, m):
            if d[j] == 0:
                continue
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps == k[t]:
                dec.add(t)
    D = len(dec)
    W = m * sum(lam) + rho - D * (q + sum(lam))
    ok = (not errs) and D >= T and W < 0
    return ok, D, W, errs

def run_one(task, timeout, solver):
    lam = tuple(task['lam']); q = task['q']; m = task['m']; rho = task['rho']; T = task['T']
    t0 = time.time()
    res, reason = build_cnf_fast(lam, q, m, rho, T)
    rec = {'q': q, 'L': task['L'], 'lam': list(lam), 'm': m, 'T': T, 'rho': rho}
    if res is None:
        rec.update(status='empty', reason=reason, secs=round(time.time() - t0, 3))
        return rec
    nv, clauses, var, y, dom, b = res
    model, st = solve_cnf(nv, clauses, timeout=timeout, solver=solver)
    rec.update(nvars=nv, nclauses=len(clauses), secs=round(time.time() - t0, 3))
    if st == 'unsat':
        rec['status'] = 'unsat'
    elif st == 'sat':
        ok, D, W, errs = decode_check(model, var, q, m, rho, lam, T, b, dom)
        rec['status'] = 'sat'
        rec['sat_ok'] = ok
        rec['D'] = D
        rec['W'] = W
        rec['errors'] = errs
        rec['model_positive'] = sorted(x for x in model if x > 0)
    else:
        rec['status'] = st
    return rec

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--timeout', type=float, default=30.0)
    ap.add_argument('--solver', default='cadical')
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'q4_L21_records.jsonl'))
    ap.add_argument('--tasks', default=os.path.join(HERE, 'results', 'q4_L21_tasks.jsonl'))
    ap.add_argument('--shuffle-seed', type=int, default=0)
    ap.add_argument('--max-seconds', type=float, default=0.0)
    ap.add_argument('--skip-done', action='store_true', default=True)
    args = ap.parse_args()
    tasks = [json.loads(l) for l in open(args.tasks) if l.strip()]
    if args.shuffle_seed:
        import random
        random.Random(args.shuffle_seed).shuffle(tasks)
    done = {}; seen = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            if l.strip():
                r = json.loads(l)
                key = (tuple(r['lam']), r['m'], r['rho'])
                seen.add(key)
                if r['status'] in ('unsat', 'empty'):
                    done[key] = r
    todo = []
    for t in tasks:
        key = (tuple(t['lam']), t['m'], t['rho'])
        if key not in done:
            todo.append(t)
    # never-attempted tasks first, then retries
    todo.sort(key=lambda t: ((tuple(t['lam']), t['m'], t['rho']) in seen))
    if args.limit:
        todo = todo[:args.limit]
    print('tasks=%d done=%d todo=%d solver=%s timeout=%.1f' % (
        len(tasks), len(done), len(todo), args.solver, args.timeout), flush=True)
    t0 = time.time()
    stats = Counter()
    with open(args.out, 'a') as out:
        for i, task in enumerate(todo, 1):
            if args.max_seconds and time.time() - t0 > args.max_seconds:
                print('STOP max_seconds at %d/%d stats=%s %.1fs' % (i - 1, len(todo), dict(stats), time.time() - t0), flush=True)
                break
            rec = run_one(task, args.timeout, args.solver)
            out.write(json.dumps(rec, sort_keys=True) + '\n')
            out.flush()
            stats[rec['status']] += 1
            if rec['status'] not in ('unsat', 'empty'):
                print('NONKILL', json.dumps(rec)[:400], flush=True)
            if i % 10 == 0 or i == len(todo):
                print('progress %d/%d stats=%s %.1fs' % (i, len(todo), dict(stats), time.time() - t0), flush=True)
    print('DONE stats=%s elapsed=%.1fs' % (dict(stats), time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

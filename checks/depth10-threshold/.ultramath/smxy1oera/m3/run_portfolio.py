#!/usr/bin/env python3
"""Portfolio runner: cadical (short) then exact C++ branch-and-bound bnb2.

Records one JSON line per attempt.  Done = status in (unsat, empty).
All exact integer/String computations; bnb2 is exact C++ search.
"""
import os, sys, json, time, subprocess, argparse, re
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'pipe'))
from fast_solver import check_task_fast

BNB = os.path.join(HERE, 'pipe', 'bnb2')

def bnb_run(task, timeout):
    lam = tuple(task['lam'])
    counts = [lam.count(v) for v in (1, 2, 3)]
    cmd = [BNB, '4', '17', '21', str(task['m'])] + list(map(str, counts)) + [str(task['rho']), str(task['rho']), '0']
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout', 'source': 'bnb2', 'secs': round(time.time() - t0, 3)}
    txt = p.stdout.strip().splitlines()
    line = txt[-1] if txt else ''
    rec = {'status': 'error', 'source': 'bnb2', 'secs': round(time.time() - t0, 3),
           'rc': p.returncode, 'bnb_line': line[:300]}
    mm = re.search(r'minW=(-?\d+) maxD=(-?\d+) neg=(\d+) nodes=(\d+) leaves=(\d+) rb_skips=(\d+)', line)
    if mm:
        rec['bnb_minW'] = int(mm.group(1)); rec['bnb_maxD'] = int(mm.group(2))
        rec['bnb_neg'] = int(mm.group(3)); rec['bnb_nodes'] = int(mm.group(4))
        rec['bnb_leaves'] = int(mm.group(5)); rec['bnb_rb_skips'] = int(mm.group(6))
    if p.returncode == 0 and mm and mm.group(3) == '0':
        rec['status'] = 'unsat'
    elif p.returncode == 1 and mm and mm.group(3) == '1':
        rec['status'] = 'counterexample'
    elif p.returncode == 3 and 'EMPTY' in p.stdout:
        rec['status'] = 'empty'; rec['reason'] = 'bnb_EMPTY'
    return rec

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tasks', default=os.path.join(HERE, 'results', 'q4_L21_tasks_cand.jsonl'))
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'q4_L21_portfolio.jsonl'))
    ap.add_argument('--cadical-timeout', type=float, default=2.0)
    ap.add_argument('--bnb-timeout', type=float, default=25.0)
    ap.add_argument('--max-seconds', type=float, default=0.0)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--mode', default='portfolio', choices=['portfolio', 'cadical', 'bnb'])
    args = ap.parse_args()
    tasks = [json.loads(l) for l in open(args.tasks) if l.strip()]
    done = set(); seen = Counter()
    if os.path.exists(args.out):
        for l in open(args.out):
            if l.strip():
                r = json.loads(l)
                key = (tuple(r['lam']), r['m'], r['rho'])
                seen[key] += 1
                if r['status'] in ('unsat', 'empty'):
                    done.add(key)
    todo = [t for t in tasks if (tuple(t['lam']), t['m'], t['rho']) not in done]
    # a3>0 tasks first (unseen then retries), then a3=0 (unseen then retries)
    todo.sort(key=lambda t: (tuple(t['lam']).count(3) == 0,
                             seen[(tuple(t['lam']), t['m'], t['rho'])] > 0))
    if args.limit:
        todo = todo[:args.limit]
    print('tasks=%d done=%d todo=%d mode=%s' % (len(tasks), len(done), len(todo), args.mode), flush=True)
    t0 = time.time(); stats = Counter()
    with open(args.out, 'a') as out:
        for i, task in enumerate(todo, 1):
            if args.max_seconds and time.time() - t0 > args.max_seconds:
                print('STOP at %d/%d stats=%s %.1fs' % (i - 1, len(todo), dict(stats), time.time() - t0), flush=True)
                break
            rec = {'q': task['q'], 'L': task['L'], 'lam': task['lam'], 'm': task['m'],
                   'T': task['T'], 'rho': task['rho']}
            if args.mode in ('portfolio', 'cadical'):
                ct = args.cadical_timeout if tuple(task['lam']).count(3) > 0 else min(1.0, args.cadical_timeout)
                r1 = check_task_fast(tuple(task['lam']), 4, task['m'], task['rho'], task['T'],
                                     timeout=ct)
                rec['cadical'] = r1['status']
                rec['cadical_secs'] = 0.0
                if r1['status'] in ('unsat', 'empty'):
                    rec['status'] = r1['status']; rec['source'] = 'cadical'
                    if r1['status'] == 'empty': rec['reason'] = r1.get('reason')
                elif args.mode == 'cadical':
                    rec['status'] = r1['status']; rec['source'] = 'cadical'
                else:
                    bt = args.bnb_timeout if tuple(task['lam']).count(3) > 0 else max(args.bnb_timeout, 45.0)
                    r2 = bnb_run(task, bt)
                    rec.update(r2)
            else:
                rec.update(bnb_run(task, args.bnb_timeout))
            out.write(json.dumps(rec, sort_keys=True) + '\n'); out.flush()
            stats[rec['status']] += 1
            if rec['status'] not in ('unsat', 'empty'):
                print('NONKILL', json.dumps(rec)[:400], flush=True)
            if i % 10 == 0 or i == len(todo):
                print('progress %d/%d stats=%s %.1fs' % (i, len(todo), dict(stats), time.time() - t0), flush=True)
    print('DONE stats=%s elapsed=%.1fs' % (dict(stats), time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

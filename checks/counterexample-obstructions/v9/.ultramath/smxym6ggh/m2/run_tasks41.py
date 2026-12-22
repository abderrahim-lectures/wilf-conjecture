#!/usr/bin/env python3
import sys, os, subprocess, time, argparse

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--time-budget', type=float, default=3000)
    ap.add_argument('--tasks-prefix', default='work/rem_tasks')
    ap.add_argument('--cert-prefix', default='certs/cert_delta41_k')
    ap.add_argument('--logdir', default='logs')
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--tag', default='delta41_k')
    args = ap.parse_args()
    os.makedirs('certs', exist_ok=True); os.makedirs(args.logdir, exist_ok=True)
    here=os.path.dirname(os.path.abspath(__file__))
    procs=[]; t0=time.time()
    for i in range(args.workers):
        tf=f'{args.tasks_prefix}_s{i}.txt'
        cert=f'{args.cert_prefix}{i}.jsonl'
        log=os.path.join(args.logdir, f'{args.tag}_s{i}.log')
        cmd=[sys.executable,'-u',os.path.join(here,'sweep41.py'),'41',
             '--tasks-file',tf,'--cert',cert,'--resume',
             '--time-budget',str(args.time_budget),'--solver',args.solver,
             '--cache','bounds_cache_delta41.jsonl']
        lf=open(log,'a')
        p=subprocess.Popen(cmd,stdout=lf,stderr=subprocess.STDOUT)
        procs.append((p,log,lf))
    print(f'launched {args.workers} workers budget={args.time_budget}s',flush=True)
    rc=0
    for p,log,lf in procs:
        code=p.wait(); lf.close()
        print(f'worker done rc={code} log={log}',flush=True); rc=rc or code
    print(f'all finished elapsed={time.time()-t0:.1f}s',flush=True)
    return rc
if __name__=='__main__':
    sys.exit(main() or 0)

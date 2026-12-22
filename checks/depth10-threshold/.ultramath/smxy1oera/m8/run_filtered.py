#!/usr/bin/env python3
"""Solve exact Kunz CNFs for the filtered completion layers (sequential, exact).

Input: next_final.jsonl (verdict CNF records with alive_rhos_after_kdc).
Resumes from <certs_dir>/tasks.jsonl.  All arithmetic exact Python integers;
cadical is used as an exact UNSAT oracle.
Usage: python3 run_filtered.py [certs_dir] [--max-secs N] [--timeout T]
"""
import sys, os, json, time, hashlib, subprocess
from collections import Counter
import lib as LB

CADICAL='cadical'
def cnf_sha(nvars, clauses):
    h=hashlib.sha256(); h.update(("p cnf %d %d\n"%(nvars,len(clauses))).encode())
    for cl in clauses: h.update((" ".join(str(x) for x in cl)+" 0\n").encode())
    return h.hexdigest()

def solve_cnf(nvars,clauses,timeout,fn):
    with open(fn,'w') as fh:
        fh.write("p cnf %d %d\n"%(nvars,len(clauses)))
        fh.write("\n".join(" ".join(map(str,cl))+" 0" for cl in clauses))
        fh.write("\n")
    try:
        p=subprocess.run([CADICAL,'--quiet',fn],capture_output=True,text=True,timeout=timeout)
    except subprocess.TimeoutExpired:
        return None,'timeout'
    out=p.stdout
    if 's SATISFIABLE' in out:
        model=set()
        for line in out.splitlines():
            if line.startswith('v '):
                for tok in line.split()[1:]:
                    x=int(tok)
                    if x>0: model.add(x)
        return model,'sat'
    if 's UNSATISFIABLE' in out: return None,'unsat'
    return None,'error'

def one_task(t,timeout,fn):
    q,L,lam,m,T,rho = t['q'],t['L'],tuple(t['lam']),t['m'],t['T'],t['rho']
    t0=time.time()
    res=LB.build_kunz_cnf(lam,q,m,rho,T)
    if res is None:
        return {'q':q,'L':L,'lam':list(lam),'m':m,'T':T,'rho':rho,'status':'empty','secs':0.0}
    nv,clauses,var,y,dom,b=res
    sha=cnf_sha(nv,clauses)
    model,st=solve_cnf(nv,clauses,timeout,fn)
    rec={'q':q,'L':L,'lam':list(lam),'m':m,'T':T,'rho':rho,'status':st,
         'nvars':nv,'nclauses':len(clauses),'cnf_sha256':sha,'secs':round(time.time()-t0,3)}
    if st=='sat':
        ok,D,W,d,dec,err=LB.decode_and_check_kunz(model,var,dom,b,q,m,rho,lam,T)
        rec['sat_check_ok']=ok; rec['D']=D; rec['W']=W; rec['decode_error']=err
        rec['d']={str(k):v for k,v in sorted(d.items())}
    return rec

def main():
    args=sys.argv[1:]; certs='certs_next'; max_secs=3100; timeout=300
    i=0
    while i<len(args):
        if args[i]=='--max-secs': max_secs=int(args[i+1]); i+=2
        elif args[i]=='--timeout': timeout=int(args[i+1]); i+=2
        else: certs=args[i]; i+=1
    os.makedirs(certs,exist_ok=True); os.makedirs('.scratch',exist_ok=True)
    order={13:0,14:0,15:0,16:0,17:0,18:0,12:1,10:2,11:3}
    recs_all=[json.loads(l) for l in open('next_final.jsonl') if l.strip()]
    tasks=[]
    for r in recs_all:
        if r['verdict']!='CNF': continue
        for rho in r['alive_rhos_after_kdc']:
            tasks.append({'q':r['q'],'L':r['L'],'lam':r['lam'],'m':r['m'],'T':r['T'],'rho':rho})
    tasks.sort(key=lambda t:(order.get(t['q'],9),t['q'],t['L'],t['m'],t['rho'],t['lam']))
    outfile=os.path.join(certs,'tasks.jsonl')
    done=set(); recs=[]
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r=json.loads(line); recs.append(r)
                done.add((r['q'],r['L'],tuple(r['lam']),r['m'],r['T'],r['rho']))
    todo=[t for t in tasks if (t['q'],t['L'],tuple(t['lam']),t['m'],t['T'],t['rho']) not in done]
    print('total tasks %d already done %d todo %d'%(len(tasks),len(done),len(todo)),flush=True)
    t0=time.time(); status=Counter(r['status'] for r in recs)
    fn=os.path.join('.scratch','work.cnf')
    with open(outfile,'a') as out:
        for k,t in enumerate(todo,1):
            rec=one_task(t,timeout,fn)
            recs.append(rec); status[rec['status']]+=1
            out.write(json.dumps(rec)+'\n')
            if rec['status'] not in ('unsat','empty'):
                print('NON_UNSAT '+json.dumps(rec),flush=True)
            if k%200==0 or k==len(todo):
                out.flush()
                print('progress %d/%d %.1fs %s'%(k,len(todo),time.time()-t0,dict(status)),flush=True)
            if time.time()-t0>=max_secs and k<len(todo):
                print('TIME_BUDGET reached after %d/%d'%(k,len(todo)),flush=True)
                out.flush()
                return
    bad=[r for r in recs if r['status'] not in ('unsat','empty')]
    print('DONE records=%d statuses=%s elapsed=%.1fs'%(len(recs),dict(status),time.time()-t0),flush=True)
    if bad:
        print('NON-UNSAT RECORDS: %d'%len(bad)); sys.exit(1)
    sys.exit(0)
if __name__=='__main__': main()

#!/usr/bin/env python3
import gzip, hashlib, json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE); DATA = os.path.join(ROOT, 'data'); WORK = os.path.join(ROOT, 'work', 'width_parts')

def full_key(alpha, p, aq, m, rho): return (tuple(alpha), tuple(p), aq, m, rho)
def row_key(t):
    a=tuple(t[1:4]); p=(a[0]+1,t[4],t[5]); return (a,p,t[9],t[11],t[13])

def main():
    Wn = int(sys.argv[1]) if len(sys.argv)>1 else 8
    infile = os.path.join(DATA, 'q4_L40_sharp_feasible.txt')
    rows = [ln.rstrip('\n') for ln in open(infile) if ln.strip()]
    os.makedirs(WORK, exist_ok=True)
    for fn in os.listdir(DATA):
        if re.match(r'^q4_L40_w\d+_width', fn): os.remove(os.path.join(DATA, fn))
    procs=[]; t0=time.time()
    for i in range(Wn):
        inp=os.path.join(WORK, f'in_{i:02d}.txt')
        with open(inp,'w') as f:
            for ln in rows[i::Wn]: f.write(ln+'\n')
        log=open(os.path.join(WORK, f'w{i:02d}.log'),'w')
        cmd=[sys.executable, os.path.join(HERE,'width_worker.py'),'4',inp,f'q4_L40_w{i}']
        procs.append((subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT),log,i))
    bad=0
    for p,log,i in procs:
        rc=p.wait(); log.close()
        if rc!=0: bad+=1; print('worker fail',i,rc)
    if bad: raise SystemExit(1)
    cert={}; feas={}; fails=[]
    for i in range(Wn):
        with gzip.open(os.path.join(DATA,f'q4_L40_w{i}_width_farkas.jsonl.gz'),'rt') as f:
            for ln in f:
                if not ln.strip(): continue
                r=json.loads(ln); k=full_key(r['alpha'],r['p'],r['aq'],r['m'],r['rho'])
                assert k not in cert; cert[k]=ln.rstrip('\n')
        for ln in open(os.path.join(DATA,f'q4_L40_w{i}_width_feasible.txt')):
            if not ln.strip(): continue
            t=tuple(int(x) for x in ln.split()); k=row_key(t)
            assert k not in feas; feas[k]=' '.join(map(str,t))
        for ln in open(os.path.join(DATA,f'q4_L40_w{i}_width_fail.txt')):
            if ln.strip(): fails.append(ln.strip())
    assert not (set(cert)&set(feas))
    assert len(cert)+len(feas)+len(fails)==len(rows),(len(cert),len(feas),len(fails),len(rows))
    tmpf=os.path.join(DATA,'q4_L40_width_feasible.txt.tmp'); tmpc=os.path.join(DATA,'q4_L40_width_farkas.jsonl.gz.tmp'); tmpx=os.path.join(DATA,'q4_L40_width_fail.txt.tmp')
    with open(tmpf,'w') as ff, gzip.open(tmpc,'wt') as fc:
        for ln in rows:
            t=tuple(int(x) for x in ln.split()); k=row_key(t)
            if k in feas: ff.write(feas[k]+'\n')
            elif k in cert: fc.write(cert[k]+'\n')
            elif k in set(row_key(tuple(int(x) for x in fl.split())) for fl in fails): pass
            else: raise SystemExit('missing key')
    with open(tmpx,'w') as fx:
        for ln in fails: fx.write(ln+'\n')
    os.replace(tmpf,os.path.join(DATA,'q4_L40_width_feasible.txt'))
    os.replace(tmpc,os.path.join(DATA,'q4_L40_width_farkas.jsonl.gz'))
    os.replace(tmpx,os.path.join(DATA,'q4_L40_width_fail.txt'))
    for fn in os.listdir(DATA):
        if re.match(r'^q4_L40_w\d+_width',fn): os.remove(os.path.join(DATA,fn))
    summary={'q4_L40':dict(rows=len(rows),feasible=len(feas),certified=len(cert),failed=len(fails))}
    with open(os.path.join(DATA,'width_lp_summary.json'),'w') as f: json.dump(summary,f,indent=2,sort_keys=True)
    def sha(p):
        h=hashlib.sha256(); h.update(open(p,'rb').read()); return h.hexdigest()
    print(f'WIDTH_PAR_DONE rows={len(rows)} feasible={len(feas)} certified={len(cert)} failed={len(fails)} time={time.time()-t0:.1f}s')
    print('width_feasible_sha256', sha(os.path.join(DATA,'q4_L40_width_feasible.txt')))
    print('width_farkas_sha256', sha(os.path.join(DATA,'q4_L40_width_farkas.jsonl.gz')))
    print('width_fail_sha256', sha(os.path.join(DATA,'q4_L40_width_fail.txt')))
    return 0
if __name__=='__main__': sys.exit(main())

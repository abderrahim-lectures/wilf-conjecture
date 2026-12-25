#!/usr/bin/env python3
"""Exact resumable node-cap pass for one K=12 nonforced shard.

Usage: resume_cap.py CAP SHARD BUDGET_SECONDS
- Reads completed keys from outputs/nonforced_shards/shard_XX_of_32.txt.
- Skips keys already recorded as CAPPED at cap >= CAP in
  work/capped/shard_XX_capped.txt.
- Runs the audited engine on the remaining cases in proc order with node cap CAP.
- Appends exact non-CAPPED CASE12 lines to the canonical shard output.
- Records CAPPED keys with their cap (they are NOT results).
All arithmetic/text handling exact; no floating point in any assertion.
"""
import hashlib, os, re, subprocess, sys, time
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
CASE_RE=re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
NS=32
def key_of_proc(ln):
    p=ln.split(); return tuple(map(int,p[1:7]))
def main():
    cap=int(sys.argv[1]); s=int(sys.argv[2]); budget=int(sys.argv[3])
    outf=os.path.join(PKG,'outputs','nonforced_shards','shard_%02d_of_%d.txt'%(s,NS))
    procf=os.path.join(PKG,'work','shards','proc_%02d_of_%d.txt'%(s,NS))
    capf=os.path.join(PKG,'work','capped','shard_%02d_capped.txt'%s)
    os.makedirs(os.path.dirname(capf),exist_ok=True)
    os.makedirs(os.path.join(PKG,'work','tmp'),exist_ok=True)
    done=set(); total_nodes=0
    if os.path.exists(outf):
        for ln in open(outf):
            m=CASE_RE.match(ln.rstrip('\n'))
            if not m: print('BAD_OUT_LINE',outf,repr(ln[:100])); return 1
            k=tuple(map(int,m.groups()[:6])); assert k not in done, ('DUP',k)
            done.add(k); total_nodes+=int(m.group(8))
    capped={}
    if os.path.exists(capf):
        for ln in open(capf):
            p=ln.split(); k=tuple(map(int,p[1:7])); c=int(p[0])
            capped[k]=max(capped.get(k,-1),c)
    todo=[]
    for ln in open(procf):
        k=key_of_proc(ln)
        if k in done: continue
        if capped.get(k,-1) >= cap: continue
        todo.append(ln.rstrip('\n'))
    if not todo:
        rem=sum(1 for ln in open(procf) if key_of_proc(ln) not in done)
        print('RESUME shard %02d cap=%d input=0 added=0 newcapped=0 rem=%d wall_ms=0 status=NONE'%(s,cap,rem))
        return 0
    tag='%d_%d_%d'%(cap,s,os.getpid())
    tmpin=os.path.join(PKG,'work','tmp','in_%s.txt'%tag)
    tmpout=os.path.join(PKG,'work','tmp','out_%s.txt'%tag)
    with open(tmpin,'w') as f:
        f.write('\n'.join(todo)+'\n')
    allow=os.path.join(PKG,'data','k12_nonforced_allowed.txt')
    binp=os.path.join(PKG,'bin','search_k12_gen')
    t0=time.monotonic()
    try:
        r=subprocess.run([binp,'--batch',tmpin,allow,tmpout,'0','1',str(cap)],
                         stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,
                         timeout=max(1,budget))
        rc=r.returncode
    except subprocess.TimeoutExpired:
        rc=124
    wall_ms=int(round((time.monotonic()-t0)*1000))
    added=0; newly_capped=0; nodes_added=0; processed=0
    newlines=[]
    if os.path.exists(tmpout):
        with open(tmpout,'rb') as f: raw=f.read()
        # keep only complete newline-terminated valid CASE12 lines
        parts=raw.split(b'\n')
        for b in parts[:-1]:
            ln=b.decode('utf-8')
            m=CASE_RE.match(ln)
            if not m:
                print('BAD_ENGINE_LINE',repr(ln[:120])); return 1
            k=tuple(map(int,m.groups()[:6]))
            rest=m.group(12)
            if rest not in ('',' CAPPED'):
                print('BAD_ENGINE_TAIL',repr(rest[:60])); return 1
            processed+=1
            if rest==' CAPPED':
                if capped.get(k,-1) < cap:
                    capped[k]=cap; newly_capped+=1
            else:
                lv=int(m.group(9)); fd=int(m.group(10)); nd=int(m.group(8))
                if k in done: print('DUP_ENGINE_KEY',k); return 1
                if lv!=0 or fd!=0: print('NONZERO_LF',k,lv,fd); return 1
                D=list(map(int,m.group(11).split(',')))
                if len(D)!=13 or D[0]!=1 or sum(D)!=nd: print('BAD_D',k); return 1
                done.add(k); added+=1; nodes_added+=nd; newlines.append(ln)
    if newlines:
        with open(outf,'a') as f:
            for ln in newlines: f.write(ln+'\n')
    if newly_capped:
        # preserve existing cap values, update
        with open(capf,'w') as f:
            for k in sorted(capped): f.write('%d %d %d %d %d %d %d\n'%(capped[k],*k))
    try: os.remove(tmpin)
    except OSError: pass
    try: os.remove(tmpout)
    except OSError: pass
    done_total=len(done)
    exp=sum(1 for _ in open(procf))
    rem=exp-done_total
    logd=os.path.join(PKG,'logs','resume'); os.makedirs(logd,exist_ok=True)
    with open(os.path.join(logd,'shard_%02d.log'%s),'a') as lf:
        lf.write('cap=%d input=%d processed=%d added=%d newcapped=%d nodes_added=%d rem=%d total_nodes=%d wall_ms=%d rc=%d\n'%
                 (cap,len(todo),processed,added,newly_capped,nodes_added,rem,total_nodes+nodes_added,wall_ms,rc))
    print('RESUME shard %02d cap=%d input=%d processed=%d added=%d newcapped=%d rem=%d wall_ms=%d rc=%d'%
          (s,cap,len(todo),processed,added,newly_capped,rem,wall_ms,rc))
    return 0 if rc==0 else 0
if __name__=='__main__':
    sys.exit(main())

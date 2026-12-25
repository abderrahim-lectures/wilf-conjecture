#!/usr/bin/env python3
"""Record inferred CAPPED keys for earlier capped runs whose CAPPED lines were
stripped without archiving.  For a shard run with rc=124 that processed keys
strictly in proc-file order, the capped keys are exactly the first N residual
keys in current proc order (they precede all unprocessed keys)."""
import os, re, sys
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
pat=re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
def key_of_case_line(ln):
    p=ln.split(); return tuple(map(int,p[1:7]))
def done_keys(s):
    fn=os.path.join(PKG,'outputs','nonforced_shards','shard_%02d_of_32.txt'%s)
    d=set()
    for ln in open(fn):
        m=pat.match(ln.strip()); assert m, ln
        d.add(tuple(map(int,m.groups()[:6])))
    return d
def mark(s, cap, n):
    done=done_keys(s)
    resid=[ln.rstrip('\n') for ln in open(os.path.join(PKG,'work','shards','proc_%02d_of_32.txt'%s)) if key_of_case_line(ln) not in done]
    assert len(resid)>=n, (s,len(resid),n)
    sel=resid[:n]
    fn=os.path.join(PKG,'work','capped','shard_%02d_capped.txt'%s)
    old={}
    if os.path.exists(fn):
        for l in open(fn):
            p=l.split(); old[tuple(map(int,p[1:7]))]=max(old.get(tuple(map(int,p[1:7])),-1),int(p[0]))
    for ln in sel:
        k=key_of_case_line(ln); old[k]=max(old.get(k,-1),cap)
    with open(fn,'w') as f:
        for k in sorted(old): f.write('%d %d %d %d %d %d %d\n'%(old[k],*k))
    print('MARK shard %02d cap=%d count=%d residual_before=%d'%(s,cap,n,len(resid)))
if __name__=='__main__':
    for spec in sys.argv[1:]:
        s,c,n=map(int,spec.split(':')); mark(s,c,n)

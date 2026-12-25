#!/usr/bin/env python3
"""Repair a possibly interrupted CASE13 shard output: drop trailing partial line, validate CASE13 lines, reject duplicates."""
import os,sys
def main():
    if len(sys.argv)!=2:
        print('usage: repair_shard_k13.py OUTFILE',file=sys.stderr); return 2
    fn=sys.argv[1]
    if not os.path.exists(fn):
        print('repair: %s absent'%fn); return 0
    data=open(fn,'rb').read(); removed=0
    if data and not data.endswith(b'\n'):
        pos=data.rfind(b'\n'); removed=len(data)-(pos+1); data=data[:pos+1]
        open(fn,'wb').write(data)
    keys=set(); n=0
    for ln in data.decode('utf-8').splitlines():
        n+=1
        if not ln.startswith('CASE13 '):
            print('repair: BAD LINE %d in %s'%(n,fn),file=sys.stderr); return 1
        p=ln.split()
        if len(p)<7:
            print('repair: SHORT LINE %d'%n,file=sys.stderr); return 1
        key=(int(p[1]),int(p[2]),int(p[3]),int(p[4]),int(p[5]),int(p[6]))
        if key in keys:
            print('repair: DUPLICATE %s in %s'%(key,fn),file=sys.stderr); return 1
        keys.add(key)
    print('repair: %s lines=%d unique=%d removed_partial_bytes=%d'%(fn,n,len(keys),removed))
    return 0
if __name__=='__main__': sys.exit(main())

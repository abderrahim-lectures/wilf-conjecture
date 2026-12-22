#!/usr/bin/env python3
"""Run order3_dp on a job input file in parallel chunks with per-chunk cache.
Usage: run_dp_parallel.py infile outfile nchunks workers [cache_dir] [first_chunk] [last_chunk]
"""
import sys, os, subprocess, time, hashlib
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__))

def run_chunk(idx, lines, cache_dir):
    cpath=os.path.join(cache_dir, f'chunk_{idx:04d}.out')
    if os.path.exists(cpath):
        out=open(cpath).read().strip().splitlines()
        if len(out)==len(lines): return out
    inp=''.join(lines)
    r=subprocess.run([os.path.join(HERE,'order3_dp')],input=inp,capture_output=True,text=True)
    if r.returncode!=0: raise RuntimeError(r.stderr)
    out=r.stdout.strip().splitlines()
    if len(out)!=len(lines): raise RuntimeError(f"chunk {idx} output {len(out)} != {len(lines)}")
    tmp=cpath+'.tmp'
    with open(tmp,'w') as fh:
        for l in out: fh.write(l+'\n')
    os.replace(tmp,cpath)
    return out

def run_file(infile,outfile,nchunks=60,workers=4,cache_dir=None,first=0,last=None):
    lines=[l for l in open(infile) if l.strip()]
    if cache_dir is None: cache_dir=outfile+'.cache'
    os.makedirs(cache_dir,exist_ok=True)
    chunks=[]
    n=len(lines)
    for i in range(nchunks):
        a=i*n//nchunks; b=(i+1)*n//nchunks
        if a<b: chunks.append((i,lines[a:b]))
    if last is None: last=len(chunks)
    todo=[(i,ch) for (i,ch) in chunks if first<=i<last]
    t0=time.time(); done=0
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs=[ex.submit(run_chunk,i,ch,cache_dir) for i,ch in todo]
        for f in futs:
            f.result(); done+=1
            if done%10==0: print(f"  {done}/{len(todo)} chunks done {time.time()-t0:.1f}s",flush=True)
    return len(todo), time.time()-t0, len(chunks)

if __name__=='__main__':
    args=sys.argv[1:]
    infile=args[0]; outfile=args[1]
    nchunks=int(args[2]) if len(args)>2 else 60
    workers=int(args[3]) if len(args)>3 else 4
    cache_dir=args[4] if len(args)>4 else None
    first=int(args[5]) if len(args)>5 else 0
    last=int(args[6]) if len(args)>6 else None
    if first==0 and (last is None) or (last==nchunks):
        pass
    nt,dt,total=run_file(infile,outfile,nchunks,workers,cache_dir,first,last)
    print(f"ran {nt}/{total} chunks in {dt:.1f}s")
    # if all chunks present, concatenate in order
    cdir=cache_dir or (outfile+'.cache')
    allok=all(os.path.exists(os.path.join(cdir,f'chunk_{i:04d}.out')) for i in range(nchunks))
    if allok:
        with open(outfile,'w') as fh:
            for i in range(nchunks):
                fh.write(open(os.path.join(cdir,f'chunk_{i:04d}.out')).read())
        print("concatenated ->",outfile)

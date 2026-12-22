#!/usr/bin/env python3
"""Save explicit canonical CNF (DIMACS text) for every global-closure UNSAT record at Delta=41.
Output: certs/u_cnfs_delta41.jsonl.gz (one JSON record per U hit: idx, sha256, dimacs)."""
import os,sys,json,gzip,hashlib,time
from concurrent.futures import ProcessPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.dirname(HERE)
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0,HERE); sys.path.insert(0,REPO+'/.ultramath/smxy17dm3/m2')
import scan_pq1_hits as sph, closure_lib as cl

def text(cnf):
    return f"p cnf {cnf.nv} {len(cnf.clauses)}\n"+'\n'.join(' '.join(map(str,c))+' 0' for c in cnf.clauses)+'\n'

def work(args):
    idx,h,m=args
    cnf=cl.build_global(m,cl.hit_lm(h))
    t=text(cnf); sha=hashlib.sha256(t.encode()).hexdigest()
    return idx,sha,t

def main():
    cnt,hits=sph.partition_hits(9,41)
    recs={json.loads(l)['idx']:json.loads(l) for l in open(os.path.join(ROOT,'certs','global_closure_delta41.jsonl'))}
    uids=sorted(i for i,r in recs.items() if r['status']=='U')
    out=os.path.join(ROOT,'certs','u_cnfs_delta41.jsonl.gz')
    t0=time.time()
    with gzip.open(out,'wt',compresslevel=6) as f:
        with ProcessPoolExecutor(max_workers=4) as ex:
            todo=[(i,hits[i],hits[i]['m']) for i in uids]
            for k,(idx,sha,t) in enumerate(ex.map(work,todo,chunksize=8)):
                r=recs[idx]
                assert sha==r['cnf_sha256'],(idx,'sha mismatch')
                f.write(json.dumps(dict(idx=idx,sha256=sha,nv=r['nv'],nc=r['nc'],dimacs=t),sort_keys=True)+'\n')
                if (k+1)%500==0: print(f'{k+1}/{len(todo)} elapsed={time.time()-t0:.1f}s',flush=True)
    print('saved',len(uids),'CNFs to',out,'bytes',os.path.getsize(out),'elapsed',round(time.time()-t0,1))
if __name__=='__main__': main()

import sys,os,json,time
sys.path.insert(0,'.')
import scan_pq1_hits as sph,pairbound as pb
D=int(sys.argv[1]); out=sys.argv[2] if len(sys.argv)>2 else f'bounds_cache_delta{D}.jsonl'
t0=time.time(); cnt,hits=sph.partition_hits(9,D)
groups={}
for h in hits:
 n=pb.level_counts(h['lam'],h['alpha_q']); nvec=tuple(n[u] for u in range(1,10)); groups[(nvec,h['m'])]=n
with open(out,'w') as f:
 for (nvec,m),n in groups.items():
  b=pb.compute_bounds(n,m,capped=True)
  f.write(json.dumps({'n':list(nvec),'m':m,'bounds':b})+'\n')
print(f'Delta={D} partitions={cnt} hits={len(hits)} groups={len(groups)} cache={out} time={time.time()-t0:.1f}s')

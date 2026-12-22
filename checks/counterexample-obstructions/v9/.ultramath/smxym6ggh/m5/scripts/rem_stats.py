import sys, os, json, glob, collections
M2='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxy17dm3/m2'
sys.path.insert(0,M2)
import scan_pq1_hits as sph, pairbound as pb
cnt,hits=sph.partition_hits(9,41)
cache={}
for line in open(os.path.join(M2,'bounds_cache_delta41.jsonl')):
    r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
done=set()
for f in glob.glob(os.path.join(M2,'certs/cert_delta41_*.jsonl')):
    for line in open(f):
        if line.strip(): done.add(json.loads(line)['idx'])
bym=collections.defaultdict(lambda:[0,0,0]) # hits, calls, surv_calls
slack=collections.Counter()
for idx,h in enumerate(hits):
    if idx in done: continue
    n=pb.level_counts(h['lam'],h['alpha_q']); nvec=tuple(n[u] for u in range(1,10))
    b=cache[(nvec,h['m'])]; aq=h['alpha_q']; lo,hi=h['rho']
    row=bym[h['m']]; row[0]+=1; row[1]+=hi-lo+1
    for rho in range(lo,hi+1):
        if b[rho]>=aq:
            row[2]+=1; slack[b[rho]-aq]+=1
print('done hits',len(done),'remaining hits',sum(r[0] for r in bym.values()),'remaining calls',sum(r[1] for r in bym.values()),'remaining SAT calls',sum(r[2] for r in bym.values()))
for m in sorted(bym): print('m',m,'hits',bym[m][0],'calls',bym[m][1],'satcalls',bym[m][2])
print('slack dist',sorted(slack.items())[:20],'... max',max(slack))

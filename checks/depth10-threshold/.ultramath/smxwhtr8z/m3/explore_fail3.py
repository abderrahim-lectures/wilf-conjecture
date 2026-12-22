import sys, time
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/research/wilf-completion/m8')
sys.path.insert(0, REPO+'/.ultramath/smxwagqtv/m5')
import verify_tables as vt
import matchbound as mb

for q,D,m in [(26,51,21),(26,48,20)]:
    t=time.time()
    parts=[p for p in vt.all_partitions(D,q-1) if len(p)<=m-2]
    print('q,D,m',q,D,m,'#parts',len(parts),flush=True)
    floor=(m*D)//(q+D)
    best=[]
    for p in parts:
        v=mb.match_bound_partition(p,q,m)
        if v>floor: best.append((v,p))
    best.sort(reverse=True)
    print('floor',floor,'#failing partitions',len(best),'time',time.time()-t,flush=True)
    for v,p in best[:50]:
        print(v,p)

import sys
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/research/wilf-completion/m8')
sys.path.insert(0, REPO+'/.ultramath/smxwagqtv/m5')
import verify_tables as vt
import verify_theorem as vth
for q,D,m in [(27,50,20),(27,53,21),(27,49,20),(27,52,21)]:
    stats=vth.part_stats(q,D)
    floor=(m*D)//(q+D)
    out=[]
    for h,Ppos,Pany,p in stats:
        if h>m-2: continue
        if min(Pany,Ppos+m-1-h)<=floor: continue
        v=vth.match_bound_partition(p,q,m)
        if v>floor: out.append((v,p))
    out.sort(reverse=True)
    print(q,D,m,'floor',floor)
    for v,p in out: print('  ',v,p,'h=',len(p))

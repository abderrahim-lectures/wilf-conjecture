import sys, time
from functools import lru_cache
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/research/wilf-completion/m8')
sys.path.insert(0, REPO+'/.ultramath/smxwagqtv/m5')
import verify_tables as vt
import matchbound as mb

q=26; D=48; m=20
parts=vt.all_partitions(D,q-1)
print('num partitions', len(parts))
parts=[p for p in parts if len(p)<=m-2]
print('with h<=18', len(parts))
t=time.time()
best=[]
for p in parts:
    v=mb.match_bound_partition(p,q,m)
    if v>=13: best.append((v,p))
print('time',time.time()-t)
best.sort(reverse=True)
print('count >=13:',len(best))
for v,p in best[:20]:
    print(v,p)

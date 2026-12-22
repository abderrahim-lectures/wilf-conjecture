from search_singlelevel2 import search_profile2
from typewindow import cellfree_value
import sys
q=int(sys.argv[1]); b=int(sys.argv[2]); mm=int(sys.argv[3])
for u in range(2,q):
    p=[0]*(q-1); p[0]=1; p[u-1]=b
    v,_=cellfree_value(tuple(p),q)
    best,info,cnt=search_profile2(q,u,b,mmax=mm,verbose=False)
    print(f"q={q} b={b} u={u}: LP={v} best_found={best} m={info['m'] if info else None} rho={info['rho'] if info else None} found={cnt}",flush=True)

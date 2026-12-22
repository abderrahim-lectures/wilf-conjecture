from explore_C12 import feas, partitions, stats
from collections import Counter
q=121
lam=(q-2,2,2,2,1,1,1,1,1,1,1,1)
print("lam sum",sum(lam),"h",len(lam))
cnt=Counter(lam); vals=sorted(cnt)
for ai,a in enumerate(vals):
    na=cnt[a]
    pairlist=[(a,a,True,na)]
    if na>=2: pairlist.append((a,a,False,na*(na-1)//2))
    for b in vals[ai+1:]:
        pairlist.append((a,b,False,na*cnt[b]))
    for aa,bb,sp,mult in pairlist:
        pos=[c for c in vals if feas(aa,bb,c,q,sp)]
        zer=feas(aa,bb,0,q,sp)
        if pos or zer:
            print("pair",aa,bb,"self" if sp else "distinct","mult",mult,"pos targets",pos,"zero",zer)

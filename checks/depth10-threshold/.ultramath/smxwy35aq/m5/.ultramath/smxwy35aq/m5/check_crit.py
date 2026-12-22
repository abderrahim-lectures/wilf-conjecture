from explore_C12 import feas, partitions, stats
from scan_C import all_shapes, min_margin

for C in range(12,21):
    bad=[]
    for q in [26,27,28,30,35,40,50,60,80,100,150,200]:
        for u,mu in all_shapes(C,q):
            M,m,B,h,Ppos,Pany=min_margin(C,q,u,mu)
            if M<=0:
                bad.append((q,u,mu,h,Ppos,Pany,m,B,M))
    # dedupe by (u,mu,h,Ppos,Pany,m,B)
    seen=set(); rows=[]
    for row in bad:
        key=row[1:]
        if key not in seen:
            seen.add(key); rows.append(row)
    okA=okB=okP=True
    details=[]
    for q,u,mu,h,Ppos,Pany,m,B,M in rows:
        Dmax=max(mu) if mu else 0
        condA = (Dmax + 2*u + 4 < 26)
        condB = (h > m//2)
        condP = (Pany == h-1)
        details.append((u,mu,h,Ppos,Pany,m,Dmax,condA,condB,condP))
        okA &= condA; okB &= condB; okP &= condP
    print("C",C,"shapes",len(rows),"allA",okA,"allB",okB,"allP",okP)
    if not (okA and okB and okP):
        for d in details:
            if not (d[7] and d[8] and d[9]): print("   FAIL",d)

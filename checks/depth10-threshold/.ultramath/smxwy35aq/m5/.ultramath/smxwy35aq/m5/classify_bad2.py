from explore_C12 import feas, partitions, stats
from scan_C import all_shapes, min_margin

for C in range(12,17):
    fails={}
    qs=list(range(26,90))+[100,120,150,200,300]
    for q in qs:
        for u,mu in all_shapes(C,q):
            lam=((q-1-u),)+mu
            h,Ppos,Pzero,Pany=stats(lam,q)
            for m in range(20,42):
                B=min(Pany,Ppos+m-1-h)
                M=m*(q+C)-B*(2*q+C)
                if M<=0:
                    key=(u,mu,h,Ppos,Pany,m,B)
                    fails.setdefault(key,[]).append((q,M))
    unresolved=[]
    for key,lst in fails.items():
        u,mu,h,Ppos,Pany,m,B=key
        Dmax=max(mu) if mu else 0
        condA = (Dmax+2*u+4 < 26)
        if m%2==1:
            if not condA: unresolved.append((key,"odd condA false",min(q for q,M in lst)))
            continue
        # even m
        reasons=[]
        for q,M in lst:
            if B!=Pany:
                reasons.append(("B<Pany",q)); break
            if (Pany-1)*(2*q+C) >= m*(q+C):
                reasons.append(("D=Pany not forced",q)); break
            if Pany <= m//2-1:
                reasons.append(("involution no contradiction",q)); break
        if reasons: unresolved.append((key,reasons[0],min(q for q,M in lst)))
    print("C",C,"failkeys",len(fails),"unresolved",len(unresolved))
    for x in unresolved[:10]: print("   ",x[0],"->",x[1])

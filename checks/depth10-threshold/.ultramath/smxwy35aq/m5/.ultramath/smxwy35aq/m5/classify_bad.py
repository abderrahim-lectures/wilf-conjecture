from explore_C12 import feas, partitions, stats
from scan_C import all_shapes, min_margin

for C in range(12,21):
    # collect failure (shape,q,m,B,M) over a range of q exhaustively up to Q, plus sample larger q
    fails={}
    qs=list(range(26,80))+[90,100,120,150,200,300]
    for q in qs:
        for u,mu in all_shapes(C,q):
            lam=((q-1-u),)+mu
            h,Ppos,Pzero,Pany=stats(lam,q)
            for m in range(20,40):
                B=min(Pany,Ppos+m-1-h)
                M=m*(q+C)-B*(2*q+C)
                if M<=0:
                    key=(u,mu,h,Ppos,Pany,m,B)
                    if key not in fails: fails[key]=[]
                    fails[key].append((q,M))
    # classify
    badcases=[]
    for key,lst in fails.items():
        u,mu,h,Ppos,Pany,m,B=key
        Dmax=max(mu) if mu else 0
        condA = (Dmax+2*u+4 < 26)
        # find small q failures
        qs_fail=[q for q,M in lst]
        qmin=min(qs_fail)
        # even m check
        if m%2==1:
            if not condA: badcases.append((key,"odd m but condA false",qmin))
        else:
            # check D=Pany forced at all failing q in list? test (Pany-1)*(2q+C) < m*(q+C)
            # need also B=Pany
            for q,M in lst:
                if B!=Pany:
                    badcases.append((key,"even m, B<Pany",q))
                    break
                if (Pany-1)*(2*q+C) >= m*(q+C):
                    badcases.append((key,"even m, D=Pany not forced",q))
                    break
            else:
                # also check Pany-1 <= m//2-1 for involution
                if not (Pany <= m//2):
                    badcases.append((key,"even m Pany too big",qmin))
    print("C",C,"num failure keys",len(fails),"unresolved",len(badcases))
    for b in badcases[:10]: print("   ",b[0],"reason",b[1],"q",b[2])

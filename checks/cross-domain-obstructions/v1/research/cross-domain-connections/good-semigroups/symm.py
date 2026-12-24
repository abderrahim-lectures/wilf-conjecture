import sys
sys.path.insert(0,'.')
from gs import GoodSemigroup

def Delta_empty_full(S, beta):
    # beta=(a,b) in Z^2. Δ^S(beta) = {η∈S: (η1=a and η2>b) or (η2=b and η1>a)}
    a,b=beta
    c1,c2=S.c
    if a>=0:
        # Δ_1: elements (a,y) in S with y>b
        # membership clamps to (min(a,c1), min(y,c2))
        aa=min(a,c1)
        # if b < c2: y from max(b+1,0) to c2-1 check; also y>=c2 gives membership (aa,c2)
        ystart=max(b+1,0)
        for y in range(ystart, c2):
            if (aa,y) in S.small: return False
        # y>=max(ystart,c2): membership (aa,c2) if y>=c2; such y exists above b? if b<c2 or b>=c2, exists y>max(b,c2-1) always; check (aa,c2) in small
        if (aa,c2) in S.small:
            # need y>=c2 and y>b -> always can choose large y
            return False
    if b>=0:
        bb=min(b,c2)
        xstart=max(a+1,0)
        for x in range(xstart, c1):
            if (x,bb) in S.small: return False
        if (c1,bb) in S.small:
            return False
    return True

def is_symmetric_full(S):
    c1,c2=S.c
    g1,g2=c1-1,c2-1
    # relevant alpha: those for which gamma-alpha coordinate may be around; alpha in [-c..2c] maybe enough?
    # Since S cofinite: if gamma-alpha coords both >? and in? Let's just check alpha in [-c1-2,2c1+2] x [-c2-2,2c2+2] for small
    for a in range(-c1-2, 2*c1+3):
        for b in range(-c2-2, 2*c2+3):
            inS = a>=0 and b>=0 and ((a,b) in S)
            de=Delta_empty_full(S,(g1-a,g2-b))
            if inS != de:
                return False,(a,b,inS,de)
    return True,None

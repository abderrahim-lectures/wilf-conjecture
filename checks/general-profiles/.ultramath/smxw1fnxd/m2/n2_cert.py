from fractions import Fraction as F
from itertools import combinations

def clip(poly, a,b,c):
    # keep a*x+b*y <= c, poly list of (x,y) Fraction CCW? Use Sutherland-Hodgman
    if not poly: return []
    out=[]
    n=len(poly)
    def val(p): return a*p[0]+b*p[1]-c
    for i in range(n):
        P=poly[i]; Q=poly[(i+1)%n]
        vP=val(P); vQ=val(Q)
        inP = vP <= 0; inQ = vQ <= 0
        if inP: out.append(P)
        if inP != inQ:
            # intersect segment P + t(Q-P), t = -vP/(vQ-vP)
            t = -vP / (vQ-vP)
            out.append((P[0]+t*(Q[0]-P[0]), P[1]+t*(Q[1]-P[1])))
    # dedup consecutive
    res=[]
    for p in out:
        if not res or p!=res[-1]: res.append(p)
    if len(res)>1 and res[0]==res[-1]: res.pop()
    return res

def feasible_region(constraints):
    # constraints list (a,b,c,strict)
    # start box [-2,2]^2 enough? alpha,beta in [-1,1]; use [-4,4]
    poly=[(F(-4),F(-4)),(F(4),F(-4)),(F(4),F(4)),(F(-4),F(4))]
    for a,b,c,strict in constraints:
        poly=clip(poly,a,b,c)
        if not poly: return None
    # check strict: for each strict constraint, max slack c-a*x-b*y over poly >0
    for a,b,c,strict in constraints:
        if strict:
            mx=max(c-a*p[0]-b*p[1] for p in poly)
            if mx<=0: return None
    return poly

def min_alpha(poly):
    return min(p[0] for p in poly)

def enumerate_cells(q,u):
    # sequences t_1=u < ... < t_K <= q, K>=1
    seqs=[]
    def rec(seq):
        K=len(seq); seqs.append(tuple(seq))
        last=seq[-1]
        for nxt in range(last+1,q+1):
            rec(seq+[nxt])
    rec([u])
    out=[]
    for ts in seqs:
        K=len(ts)
        cons=[]
        # alpha in [0,1)
        cons.append((F(-1),F(0),F(0),False)) # -alpha <=0 -> alpha>=0
        cons.append((F(1),F(0),F(1),True))   # alpha <1 (strict)
        # beta in [-alpha,1-alpha): beta+alpha >=0, beta+alpha <1
        cons.append((F(-1),F(-1),F(0),False)) # -alpha-beta <=0
        cons.append((F(1),F(1),F(1),True))   # alpha+beta <1
        # b>m: u+beta>1 -> -beta < u-1 (strict) => -beta <= u-1 with strict
        cons.append((F(0),F(-1),F(u-1),True))
        ok=True
        for r,t in enumerate(ts, start=1):
            kr=t-r*u
            # kr <= r*beta+alpha < kr+1
            # -(alpha + r beta) <= -kr
            cons.append((F(-1),F(-r),F(-kr),False))
            # alpha + r beta < kr+1
            cons.append((F(1),F(r),F(kr+1),True))
        poly=feasible_region(cons)
        if poly:
            L=min_alpha(poly)
            if L<0: L=F(0)
            out.append((ts,L))
    return out

def check(q):
    bad=[]
    total=0
    for u in range(1,q): # all levels u=1..q-1 (u=1 concentrated included)
        cells=enumerate_cells(q,u)
        for ts,L in cells:
            total+=1
            K=len(ts)
            S=sum(ts)
            base=q*(K+2)-4-2*S
            # rho lower: m>=K+1, rho=alpha*m, alpha>=L (in actual feasible region)
            rho_low = 0 if L==0 else -((-(L*(K+1))).numerator // (-(L*(K+1))).denominator) # ceil
            # simpler ceil
            x=L*(K+1)
            rho_low = 0 if x<=0 else (x.numerator + x.denominator -1)//x.denominator
            gap=base+rho_low
            if gap<0:
                bad.append((u,ts,L,base,rho_low,gap))
    return total,bad

if __name__=='__main__':
    for q in range(6,13):
        total,bad=check(q)
        print(f'q={q} feasible cells={total} negative={len(bad)}')
        for b in bad[:10]: print('  BAD',b)

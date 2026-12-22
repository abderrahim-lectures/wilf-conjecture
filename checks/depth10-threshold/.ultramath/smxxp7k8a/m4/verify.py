"""Exact verification for m4 direction d4 (non-concentrated minima, Farey H(q,n), searches).
All assertions use Python int/Fraction only; no floating point."""
from fractions import Fraction as F
from math import comb, floor
import json, os

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def G_beta(q,n,beta):
    obj=n*(n-1)*(q-2)
    for r in range(2,q+1):
        x=(1+beta)*r
        j=1+x.numerator//x.denominator
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def breakpoints(q):
    pts={F(0),F(1)}
    for r in range(2,q+1):
        for m in range(r+1):
            pts.add(F(m,r))
    return sorted(pts)

def farey_min(q,n,pts):
    best=None; bf=None; bi=None
    # include breakpoints themselves (floor convention) and open-interval midpoints
    cands=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        cands.append((a+b)/2); cands.append(a)
    for beta in cands:
        if beta>=1: continue
        v=G_beta(q,n,beta)
        if best is None or v<best:
            best=v; bf=beta; bi=(beta.numerator, beta.denominator)
    return best,bf

def has_unit_fraction(a,b):
    # does open/closed interval [a,b] contain 1/k for integer k>=1?
    # 1/k in [a,b] iff 1/b <= k <= 1/a (with a=0 handled); check finite range
    for k in range(1, 2*max(1,b.denominator)+5):
        x=F(1,k)
        if a<=x<=b: return True
    return False

def levels_for(q,beta):
    # j[r] = 1+floor((1+beta)r)
    lev={}
    for r in range(2,q+1):
        x=(1+beta)*r
        lev[r]=1+x.numerator//x.denominator
    return lev

def G_from_levels(q,n,lev):
    obj=n*(n-1)*(q-2)
    for r in range(2,q+1):
        j=lev[r]
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def main():
    QMAX=30; NMAX=12
    H={}; nonunit=[]
    for q in range(10,QMAX+1):
        pts=breakpoints(q)
        mids=[(pts[i]+pts[i+1])/2 for i in range(len(pts)-1)]
        levels=[levels_for(q,b) for b in mids]
        row={}
        for n in range(2,min(NMAX,q+2)+1):
            vals=[G_from_levels(q,n,lev) for lev in levels]
            v=min(vals)
            # optimal intervals (union; first)
            ints=[]
            for i,val in enumerate(vals):
                if val==v: ints.append((pts[i],pts[i+1]))
            a,b=ints[0]
            is_unit=any(aa==0 or has_unit_fraction(aa,bb) for aa,bb in ints)
            row[n]=(v,str((a+b)/2),str(a),str(b),is_unit)
            lb = Bq(q,n) + (1 if (q>=7 and 2<=n<=q-1) else 0) - n*(n-1)
            assert v >= lb, (q,n,v,lb)
            if not is_unit:
                nonunit.append((q,n,v,str(a),str(b)))
        H[q]=row
    json.dump(H,open('H_ext.json','w'))
    expected={
      (11,4):-296,(11,5):-1075,(12,5):-1367,(13,3):-90,(13,5):-2095,
      (14,4):-570,(15,5):-3705,(20,3):-213,(22,3):-270,(22,4):-2460,(22,5):-16410,
      (10,3):-52,(10,4):-216,(10,5):-710,(11,3):-63,(12,3):-75,(12,4):-360}
    for (q,n),v in expected.items():
        assert H[q][n][0]==v, (q,n,H[q][n],v)
    print("H table computed q=10..30, n=2..min(12,q+2); band lower bounds verified.")
    print("Non-unit-fraction optimum cells (no 1/k or 0 in any optimal interval):")
    for x in nonunit: print(" ",x)
    for q,n,beta in [(28,10,F(101,850)),(22,3,F(5,32))]:
        p,D=beta.numerator,beta.denominator
        b=n-1; K=2*q+1; Base=q+1
        e=[K*(Base**i) for i in range(b)]
        eb=e[-1]
        t=2*q+q*eb+1
        m=D*t
        deltas=[p*(m//D)+ei for ei in e]
        assert all(0<=d<m for d in deltas)
        assert m//D > 2*q+q*eb
        assert G_beta(q,n,beta)==H[q][n][0], (q,n,G_beta(q,n,beta),H[q][n][0])
        print(f"Family B check q={q} n={n} beta={beta}: m digits={len(str(m))}; G_beta=H={H[q][n][0]}")
    import sys
    sys.path.insert(0,'.')
    from exact import invariants_from_gens_tail
    tests=[([88,91,98],795,-52,10,3),([106,112,117],1065,-63,11,3),([126,133,138],1393,-75,12,3)]
    for gens,c,w,q,n in tests:
        inv=invariants_from_gens_tail(gens,c)
        assert inv['W0r']==w and inv['q']==q and inv['n']==n and inv['Lp']>=1
    inv=invariants_from_gens_tail([101,160,240],960)
    assert (inv['q'],inv['n'],inv['rho'],inv['W0r'],inv['p'][:2])==(10,3,50,44,(1,2))
    print("Known witnesses and collision example verified.")
    print("RESULT: ALL EXACT CHECKS PASSED; cells nonunit =",len(nonunit))

if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Exact c(0) = min C over alpha=0 for q=8 profiles 0,1,2.
All arithmetic exact int/Fraction.  Adapted from m6 c0_check.py."""
import os, sys, json, time
from fractions import Fraction as F
from math import gcd
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0,os.path.join(HERE,'scripts'))
import cad_support_exact as CAD
TMAX={(8,0):F(1,11),(8,1):F(32,225),(8,2):F(1,9),(10,0):F(1,2),(10,1):F(1,2),(10,2):F(1,2)}
def run(Q,prof):
    t0=time.time()
    setup,run_profile,cells_fn=CAD.make_cad(Q,TMAX[(Q,prof)])
    S=setup(prof); l1,l2=S['l1'],S['l2']
    a,b={0:(2,0),1:(1,1),2:(0,2)}[prof]
    baseC=3*((Q-1)*a+(Q-2)*b)
    coef={j:3*(Q-j)-Q for j in range(2,Q+1)}
    cands=[(c1,c2,c1+c2,c1*l1+c2*l2) for (c1,c2) in S['cand'] if c1+c2>=1]
    facets=S['facets']
    def eval_eta_xy(x,y):
        Mden=x.denominator*y.denominator//gcd(x.denominator,y.denominator)
        X=x.numerator*(Mden//x.denominator); Y=y.numerator*(Mden//y.denominator)
        best={0:(0,0)}
        for (c1,c2,r,lc) in cands:
            num=lc*Mden+c1*X+c2*Y
            lev=num//Mden
            if lev<=Q:
                res=(c1*X+c2*Y)%Mden
                cur=best.get(res)
                if cur is None or (lev,r)<cur: best[res]=(lev,r)
        eta=[0]*(Q+1)
        for res,(lev,sz) in best.items():
            if res!=0 and sz>=2 and 2<=lev<=Q: eta[lev]+=1
        return eta
    cells=cells_fn(S)
    minC=10**9; arg=None; checked=0
    for dim,(x,y),verts in cells:
        # cell must be contained in the alpha=0 feasible slice: test all vertices
        ok=True
        for (vx,vy) in verts:
            if any(B*vx+C*vy>D for (A,B,C,D) in facets):
                ok=False; break
        if not ok: continue
        eta=eval_eta_xy(x,y)
        C=baseC+sum(coef[j]*eta[j] for j in range(2,Q+1))
        checked+=1
        if C<minC:
            minC=C; arg=(dim,str(x),str(y),eta)
    out=dict(Q=Q,prof=prof,tmax=str(TMAX[(Q,prof)]),cells_checked=checked,
             minC=minC,arg=arg,cells_total=len(cells),elapsed=round(time.time()-t0,2))
    path=os.path.join(HERE,'work',f'c0_q{Q}_p{prof}.json')
    json.dump(out,open(path,'w'),indent=1)
    print('prof',prof,'c(0) minC=',minC,'checked',checked,'/',len(cells),'arg',arg,'elapsed',out['elapsed'],flush=True)
if __name__=='__main__':
    if len(sys.argv)>=3:
        run(int(sys.argv[1]),int(sys.argv[2]))
    else:
        for p in (0,1,2): run(8,p)
        for p in (0,1,2): run(10,p)

#!/usr/bin/env python3
"""Collect exact CAD strata with exact cell-closure query semantics that can
violate W0 >= target for fixed rho range.
Usage: collect_bad_general.py Q PROF TMAX_NUM TMAX_DEN DEN RHOMAX TARGET outfile
Queries t=rho/DEN for rho=1..RHOMAX; prune_above=RHOMAX/DEN.
Records exact vertex mnv/mxv and C; includes all dims (0,1,2).
"""
import sys, os, json, time
from fractions import Fraction as F
from math import gcd
from multiprocessing import Pool
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import cad_support_exact as CAD

Q=int(sys.argv[1]); PROF=int(sys.argv[2]); tmax=F(int(sys.argv[3]),int(sys.argv[4]))
DEN=int(sys.argv[5]); RHOMAX=int(sys.argv[6]); TARGET=int(sys.argv[7]); OUTFILE=sys.argv[8]
setup, run_profile, cells_fn = CAD.make_cad(Q, tmax)
S=setup(PROF)
t0=time.time(); CELLS=cells_fn(S); print('collect cells',len(CELLS),'time',round(time.time()-t0,2),flush=True)
facets=S['facets']; H=S['H']; ah=[h for h in H if h[0]!=0]
fpos=[h for h in facets if h[0]>0]; fneg=[h for h in facets if h[0]<0]; fzero=[h for h in facets if h[0]==0]
l1,l2=S['l1'],S['l2']
a,b={0:(2,0),1:(1,1),2:(0,2)}[PROF]
baseC=3*((Q-1)*a+(Q-2)*b)
coef={j:3*(Q-j)-Q for j in range(2,Q+1)}
cands=[(c1,c2,c1+c2,c1*l1+c2*l2) for (c1,c2) in S['cand'] if c1+c2>=1]
PRUNE=F(RHOMAX,DEN)
QS=[F(r,DEN) for r in range(1,RHOMAX+1)]
def aval(h,x,y):
    A,B,C,D=h; return F(D-B*x-C*y,A)
def eval_eta(alpha,x,y):
    M=1
    for z in (alpha.denominator,x.denominator,y.denominator): M=M*z//gcd(M,z)
    A=alpha.numerator*(M//alpha.denominator); X=x.numerator*(M//x.denominator); Y=y.numerator*(M//y.denominator)
    best={0:(0,0)}
    for (c1,c2,r,lc) in cands:
        num=lc*M+c1*X+c2*Y+A
        lev=num//M
        if lev<=Q:
            res=(c1*X+c2*Y)%M
            cur=best.get(res)
            if cur is None or (lev,r)<cur: best[res]=(lev,r)
    eta=[0]*(Q+1)
    for res,(lev,sz) in best.items():
        if res!=0 and sz>=2 and 2<=lev<=Q: eta[lev]+=1
    return eta
def proc(chunk):
    bad=[]; evals=0
    for dim,(x,y),verts in chunk:
        if any(B*x+C*y>D for (A,B,C,D) in fzero): continue
        lo=None; lo_h=None
        for h in fneg:
            v=aval(h,x,y)
            if lo is None or v>lo: lo=v; lo_h=h
        hi=None; hi_h=None
        for h in fpos:
            v=aval(h,x,y)
            if hi is None or v<hi: hi=v; hi_h=h
        if lo is None or hi is None or lo>hi: continue
        crit={}
        for h in ah:
            v=aval(h,x,y)
            if lo<=v<=hi: crit.setdefault(v,h)
        if lo==hi and lo not in crit: crit[lo]=lo_h or hi_h
        vals=sorted(crit)
        samples=[]
        if lo<hi:
            prev=lo; prev_h=crit.get(lo,lo_h)
            for v in vals:
                if v>prev: samples.append(((prev+v)/2,prev_h,False))
                samples.append((v,crit[v],True))
                prev=v; prev_h=crit[v]
            if hi>prev: samples.append(((prev+hi)/2,prev_h,False))
        else:
            samples=[(lo,hi_h,True)]
        for alpha,low_h,is_point in samples:
            vals_at=[aval(low_h,vx,vy) for (vx,vy) in verts]
            mnv=min(vals_at); mxv=max(vals_at)
            if mnv>PRUNE: continue
            hit_any=False
            for t in QS:
                if is_point: hit=(mnv<=t) if mnv==mxv else (mnv<t)
                else: hit=(mnv<t)
                if hit: hit_any=True; break
            if not hit_any: continue
            eta=eval_eta(alpha,x,y)
            C=baseC+sum(coef[j]*eta[j] for j in range(2,Q+1))
            evals+=1
            hits=[]
            for rho,t in zip(range(1,RHOMAX+1),QS):
                if is_point: hit=(mnv<=t) if mnv==mxv else (mnv<t)
                else: hit=(mnv<t)
                if hit and C+rho<TARGET: hits.append(rho)
            if hits:
                bad.append(dict(dim=dim, x=[x.numerator,x.denominator], y=[y.numerator,y.denominator],
                    alpha=[alpha.numerator,alpha.denominator],
                    verts=[[vx.numerator,vx.denominator,vy.numerator,vy.denominator] for vx,vy in verts],
                    low_h=list(low_h), mnv=[mnv.numerator,mnv.denominator],
                    mxv=[mxv.numerator,mxv.denominator], is_point=is_point, C=C, eta=eta, hits=hits))
    return bad,evals
if __name__=='__main__':
    n=len(CELLS)
    nwork=int(os.environ.get('NWORK','2'))
    k=(n+nwork-1)//nwork
    chunks=[CELLS[i:i+k] for i in range(0,n,k)]
    with Pool(nwork) as p: res=p.map(proc,chunks)
    bad=[]; evals=0
    for b,e in res: bad.extend(b); evals+=e
    with open(OUTFILE,'w') as f:
        for r in bad: f.write(json.dumps(r)+'\n')
    summary=dict(Q=Q,prof=PROF,tmax=str(tmax),den=DEN,rhomax=RHOMAX,target=TARGET,
        cells=n,evals=evals,bad=len(bad),elapsed=round(time.time()-t0,2))
    json.dump(summary,open(OUTFILE+'.summary.json','w'),indent=1)
    print('COLLECTED',summary,flush=True)

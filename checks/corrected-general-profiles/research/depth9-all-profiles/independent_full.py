#!/usr/bin/env python3
"""Independent full reimplementation of the three q=9 certificate models.
No imports from models.py; all formulas re-coded from the mathematical definitions.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

Q=9
def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)
BPS=sorted(set(F(a,b) for b in range(1,Q) for a in range(b+1)))
def cells():
    out=[]
    for i in range(len(BPS)-1):
        out.append((BPS[i],BPS[i],False)); out.append((BPS[i],BPS[i+1],True))
    return out
def profiles(n):
    res=[]
    def go(rem,depth,cur):
        if depth==6:
            res.append(tuple(cur+[rem])); return
        for v in range(rem+1): go(rem-v,depth+1,cur+[v])
    for p1 in range(1,n+1): go(n-p1,1,[p1])
    return res

_PCACHE={}
def base(p,lam,mu,is_open,with_C=False):
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,Q-1))
    b={1:p[0]-1}
    for j in range(2,Q-1): b[j]=p[j-1]
    b={u:v for u,v in b.items() if v>0}; supp=sorted(b)
    types=[]
    keyp=tuple(p)
    cc=_PCACHE.get(keyp)
    if cc is None:
        cc=[]
        for r in range(2,Q+1):
            for cu in combinations_with_replacement(supp,r):
                cnt={}
                for u in cu: cnt[u]=cnt.get(u,0)+1
                cap=1
                for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
                n1=cnt.get(1,0); S=sum(cu); c1=n1-r+1
                cc.append((r,tuple(sorted(cnt.items())),cap,S,c1))
        _PCACHE[keyp]=cc
    fl_lam={c:fl(F(c)*lam) for c in range(-Q,Q+1)}
    fl_mu={c:fl(F(c)*mu) for c in range(-Q,Q+1)}
    tmax_add={r:ce(F(r)-F(r-1)*lam)-1 for r in range(2,Q+1)}
    for (r,cntt,cap,S,c1) in cc:
        tmin=S+(fl_lam[c1] if c1>=0 else fl_mu[c1])
        tmax=S+tmax_add[r]
        lo=max(r,tmin,2); hi=min(Q,tmax)
        if lo<=hi: types.append((r,cntt,cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=(F(1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
    const=F(n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n)-n*Lp+lam*n+extra
    coeff=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:v for i,v in d.items() if v!=0}
        if dd: rows.append((dd,ub))
    byt={}
    for i,(ti,j) in enumerate(vars_): byt.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in byt: add({i:1 for i in byt[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,Q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    pfull={j:p[j-1] for j in range(1,Q-1)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,Q-1)+1))-1
    def hr(r,w):
        return {i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(Q,r+w-1)}
    for w in range(1,Q+1):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=hr(r,w)
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=hr(r-1,w); e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    bv={}
    for i,(ti,j) in enumerate(vars_): bv.setdefault((types[ti][0],j),[]).append(i)
    pairs=[(r,j) for r in range(2,Q+1) for j in range(r,Q+1) if bv.get((r,j))]
    P=len(pairs); pid={pr:k for k,pr in enumerate(pairs)}
    if with_C:
        TOT=N+P; cvec=coeff+[F(0)]*P
        for (r,j) in pairs:
            d={i:1 for i in bv[(r,j)]}; d[N+pid[(r,j)]]=-comb(n+r-2,r)
            add(d,0)
        for k in range(P): add({N+k:1},1)
        Mbig=F(sum(comb(n+r-2,r) for r in range(2,Q+1))+sum(b.values())+10)
        strata=[]
        for j in sorted(b): strata.append((j,1,None,b[j]))
        for (r,j) in pairs: strata.append((j,r,pid[(r,j)],None))
        for ia,(u,r,pia,fixa) in enumerate(strata):
            for ib in range(ia,len(strata)):
                v,s,pib,fixb=strata[ib]; t=r+s; Bt=F(comb(n+t-2,t))
                d={}
                if t<=Q:
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                if r>=2:
                    for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                if s>=2:
                    for i in bv.get((s,v),[]): d[i]=d.get(i,0)+1
                cb=F(fixa if r==1 else 0)+F(fixb if s==1 else 0)
                nz=0
                if r>=2:
                    d[N+pia]=d.get(N+pia,0)+Mbig; nz+=1
                if s>=2:
                    d[N+pib]=d.get(N+pib,0)+Mbig; nz+=1
                add(d,Bt+1-cb+nz*Mbig)
    else:
        TOT=N; cvec=coeff; P=0
    return dict(const=const,c=cvec,rows=rows,N=N,P=P,TOT=TOT,vars=vars_,types=types,pairs=pairs,b=b,bv=bv,n=n,p=tuple(p),lam=lam,mu=mu,is_open=is_open,Lp=Lp)

def extras(model):
    rows=[]; n=model['n']; b=model['b']; bv={}
    for i,(ti,j) in enumerate(model['vars']):
        bv.setdefault((model['types'][ti][0],j),[]).append(i)
    def add(d,ub):
        dd={k:v for k,v in d.items() if v!=0}
        if dd: rows.append((dd,ub))
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for i in bv[(r,u)]: d[i]=d.get(i,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
            add(d,comb(n+t-2,t)+1)
    B2=comb(n,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for i in bv.get((2,l),[]): d[i]=d.get(i,0)+1
        add(d,B2+1-2*b[u])
    for u in sorted(b):
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    add(d,Bt-b[v])
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    add(d,Bt)
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            for k in range(1,Q//r+1):
                for h in range(0,Q+1):
                    s=k*r+h
                    if s>Q: break
                    if h==0 and k<2: continue
                    if not any(k*u+h*jj-k-h+1>Q for jj in sorted(b)): continue
                    d={}
                    for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                    for j in range(s,Q+1):
                        for i in bv.get((s,j),[]): d[i]=d.get(i,0)+1
                    add(d,comb(n+s-2,s))
    for u in sorted(b):
        for h in range(1,Q+1):
            s=1+h
            if s>Q: break
            if not any(u+h*jj-h>Q for jj in sorted(b)): continue
            d={}
            for j in range(s,Q+1):
                for i in bv.get((s,j),[]): d[i]=d.get(i,0)+1
            add(d,comb(n+s-2,s)-b[u])
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            for k in range(2,Q//r+1):
                t=k*r
                if t>Q: break
                d={}
                for i in bv.get((r,u),[]): d[i]=d.get(i,0)+k
                for j in range(t,Q+1):
                    if j<=k*u-k or j>=k*u+k:
                        for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                add(d,comb(n+t-2,t)+(k-1))
    for u in sorted(b):
        for k in range(2,Q+1):
            d={}
            for j in range(k,Q+1):
                if j<=k*u-k or j>=k*u+k:
                    for i in bv.get((k,j),[]): d[i]=d.get(i,0)+1
            add(d,comb(n+k-2,k)-k*b[u]+(k-1))
    return rows

def build_linear(p,lam,mu,op):
    m=base(p,lam,mu,op,False); m['rows']=m['rows']+extras(m); return m

def build_moment(p,lam,mu,op):
    m=base(p,lam,mu,op,True); m['rows']=m['rows']+extras(m)
    n=m['n']; bd=m['b']; b1=bd.get(1,0); b2=bd.get(2,0)
    Nx=m['N']; btot=m['TOT']; nz=btot-Nx
    alpha=btot; Y1=btot+1; Y2=btot+2; cur=btot+3
    types=[]
    for r in range(2,10):
        for n1 in range(r+1):
            n2=r-n1
            if n1>0 and b1==0: continue
            if n2>0 and b2==0: continue
            cap=1
            if n1>0: cap*=comb(b1+n1-1,n1)
            if n2>0: cap*=comb(b2+n2-1,n2)
            if cap==0: continue
            S=n1+2*n2; jlo=max(1,S-(r-1)); jhi=S+r-1
            types.append(dict(r=r,n1=n1,n2=n2,cap=cap,S=S,jlo=jlo,jhi=jhi))
    umap={}
    for ti,T in enumerate(types):
        for j in range(T['jlo'],T['jhi']+1): umap[(ti,j)]=cur; cur+=1
    Ntot=cur; c=[F(0)]*Ntot
    for i in range(btot): c[i]=m['c'][i]
    rows=[]; add=lambda d,ub: rows.append(({k:F(v) for k,v in d.items() if v!=0},F(ub))) if any(v!=0 for v in d.values()) else None
    for d,u0 in m['rows']:
        dd={k:F(v) for k,v in d.items() if v!=0}
        if dd: rows.append((dd,F(u0)))
    add({alpha:-1},-lam); add({alpha:1},mu)
    add({Y1:-1},0); add({Y1:1},b1); add({Y2:-1},0); add({Y2:1},b2)
    for zi in range(nz): add({Nx+zi:1},1)
    xt={}
    for vi,(ti,j) in enumerate(m['vars']):
        T=m['types'][ti]; r=T[0]; cnt=dict(T[1]); n1=cnt.get(1,0)
        xt.setdefault((r,n1),[]).append((j,vi))
    for ti,T in enumerate(types):
        r=T['r']; n1=T['n1']; n2=T['n2']; cap=T['cap']; S=T['S']
        xlist=xt.get((r,n1),[]); us={j:umap[(ti,j)] for j in range(T['jlo'],T['jhi']+1)}
        add({u:1 for u in us.values()},cap); add({u:-1 for u in us.values()},-cap)
        for j,vi in xlist:
            if j not in us: add({vi:1},0)
            else: add({vi:1,us[j]:-1},0)
        d={u:j for j,u in us.items()}
        d[alpha]=d.get(alpha,0)+cap*(r-1)
        if b1>0 and n1>0: d[Y1]=d.get(Y1,0)-F(cap*n1,b1)
        if b2>0 and n2>0: d[Y2]=d.get(Y2,0)-F(cap*n2,b2)
        add(d,cap*S)
        d={u:-j for j,u in us.items()}
        d[alpha]=d.get(alpha,0)-cap*(r-1)
        if b1>0 and n1>0: d[Y1]=d.get(Y1,0)+F(cap*n1,b1)
        if b2>0 and n2>0: d[Y2]=d.get(Y2,0)+F(cap*n2,b2)
        add(d,-cap*S+cap)
    return dict(const=m['const'],c=c,rows=rows,N=Ntot,base=m)

def verify_dual(model,y,target=F(-1)):
    N=model['N']; acc={}; dobj=F(0); free=model.get('free',set())
    for ri,num,den in y:
        yi=F(num,den) if isinstance(num,int) else F(num)
        if yi>0: raise AssertionError(('positive',ri))
        d,ub=model['rows'][ri]; dobj+=yi*F(ub)
        for k,a in d.items(): acc[k]=acc.get(k,F(0))+yi*F(a)
    for k in range(N):
        val=acc.get(k,F(0)); ck=model['c'][k]
        if k in free:
            if val!=ck: raise AssertionError(('free eq',k,val,ck))
        elif val>ck: raise AssertionError(('infeasible',k,val,ck))
    lb=model['const']+dobj
    if lb<=target: raise AssertionError(('weak',lb,target))
    return lb

if __name__=='__main__':
    import sys
    sys.path.insert(0,'research/depth9-all-profiles')
    import models
    tests=[((3,1,0,0,0,0,0),F(2,7),F(2,7),False),((1,1,1,1,1,1,3),F(1,8),F(1,7),True),((5,1,0,0,0,0,0),F(3,8),F(3,8),False)]
    for p,l,m,o in tests:
        A=build_linear(p,l,m,o); B=models.build_linear_model(p,l,m,o)
        assert A['N']==B['N'] and A['const']==B['const'] and len(A['rows'])==len(B['rows'])
        for i,(ra,rb) in enumerate(zip(A['rows'],B['rows'])):
            assert {k:F(v) for k,v in ra[0].items()}==rb[0] and F(ra[1])==rb[1], ('linear row mismatch',i)
    print('linear independent matches')
    # moment equivalence samples
    for p,l,m,o in [((4,1,0,0,0,0,0),F(0),F(1,8),True),((3,2,0,0,0,0,0),F(1,8),F(1,8),False),((2,1,0,0,0,0,0),F(1,7),F(1,7),False)]:
        A=build_moment(p,l,m,o); B=models.build_moment_model(p,l,m,o)
        assert A['N']==B['N'] and A['const']==B['const'] and len(A['rows'])==len(B['rows']), ('moment size',p,len(A['rows']),len(B['rows']))
        for i,(ra,rb) in enumerate(zip(A['rows'],B['rows'])):
            assert ra[0]==rb[0] and ra[1]==rb[1], ('moment row mismatch',p,i)
    print('moment independent matches')

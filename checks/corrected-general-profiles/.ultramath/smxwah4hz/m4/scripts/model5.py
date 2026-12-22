"""Clean q=9 LP model with explicit beta, R(rho), z support, s saturation.
All rows intended as valid inequalities for every q=9 semigroup with p_8=0
in the given alpha cell (lam,mu,is_open)."""
from fractions import Fraction as F
from math import comb
from q9base import build_model, Kfun

def build5(p, lam, mu, is_open, use_C=True, use_S1=True, use_RSG=True, Mbig_val=100000):
    m0 = build_model(p, lam, mu, is_open, with_C=False)
    N = m0['N']; n = m0['n']; Lp = m0['Lp']; bdict = m0['b']; b = n-1
    bv = {}
    for i,(ti,jj) in enumerate(m0['vars']):
        r = m0['types'][ti][0]
        bv.setdefault((r,jj), []).append(i)
    pairs = sorted(bv.keys())
    P = len(pairs); pid = {pr:k for k,pr in enumerate(pairs)}
    Ridx = N+P; zoff = Ridx+1; soff = zoff+P; TOT = soff+P
    c = [F(n*(9-j)-9) for (ti,j) in m0['vars']] + [F(0)]*P + [F(1)] + [F(0)]*(2*P)
    const = F(Kfun(n,9)) - n*Lp
    rows=[]
    def add(d, ub):
        dd={}
        for k,v in d.items():
            v=F(v)
            if v!=0: dd[k]=dd.get(k,0)+v
        dd={k:v for k,v in dd.items() if v!=0}
        rows.append((dd,F(ub)))
    # base x rows (type caps, degree caps, Macaulay bands, level windows via vars)
    for d,ub in m0['rows']:
        add(d,ub)
    # beta equality
    for k,(r,j) in enumerate(pairs):
        d={i:F(1) for i in bv[(r,j)]}
        d[N+k]=F(-1)
        add(d,0)
    extra = (F(1) if lam==0 else F(1, lam.denominator)) if is_open else F(0)
    # R >= lam(n+D)+extra, R >= 0, closed cell R = lam(n+D)
    d={i:lam for i in range(N)}; d[Ridx]=F(-1)
    add(d, -(lam*n+extra))
    add({Ridx:F(-1)}, F(0))
    if not is_open:
        d={i:-lam for i in range(N)}; d[Ridx]=F(1)
        add(d, lam*n)
    def B(r): return F(comb(n+r-2, r))
    def bex(coeff):
        d={}
        for (r,j),v in coeff.items():
            if (r,j) in pid: d[N+pid[(r,j)]]=d.get(N+pid[(r,j)],0)+F(v)
        return d
    def addb(coeff, ub, zex=None):
        d=bex(coeff)
        if zex:
            for zv,co in zex: d[zv]=d.get(zv,0)+F(co)
        add(d, ub)
    # degree caps
    for r in range(2,10):
        addb({(r,j):1 for (rr,j) in pairs if rr==r}, B(r))
    # L1 self-capacity one-sided + two-sided self (k=2..)
    for (r,u) in pairs:
        t=2*r
        if t>9: continue
        coeff={(r,u):2}
        for j in range(t, min(9,2*u-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
        addb(coeff, B(t)+1)
        coeff={(r,u):2}
        for j in range(t,10):
            if j<=2*u-2 or j>=2*u+2: coeff[(t,j)]=coeff.get((t,j),0)+1
        addb(coeff, B(t)+1)
        for k in range(3,10):
            t=k*r
            if t>9: break
            coeff={(r,u):k}
            lo=k*u-k+1; hi=k*u+k-1
            for j in range(t,10):
                if j<lo or j>hi: coeff[(t,j)]=coeff.get((t,j),0)+1
            addb(coeff, B(t)+k-1)
    # L2 singleton-primitive capacity rows (unconditional)
    for u in sorted(bdict):
        bu=bdict[u]
        for s in range(1,9):
            t=1+s
            if t>9: continue
            if s==1:
                for v in sorted(bdict):
                    coeff={}
                    for j in range(t,min(9,u+v-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
                    addb(coeff, B(t)-bdict[v])
                    coeff2={}
                    for j in range(t,10):
                        if j<=u+v-2 or j>=u+v+2: coeff2[(t,j)]=coeff2.get((t,j),0)+1
                    addb(coeff2, B(t)-bdict[v])
            else:
                for v in range(s,10):
                    if (s,v) not in pid: continue
                    coeff={(s,v):1}
                    for j in range(t,min(9,u+v-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
                    addb(coeff, B(t))
                    coeff2={(s,v):1}
                    for j in range(t,10):
                        if j<=u+v-2 or j>=u+v+2: coeff2[(t,j)]=coeff2.get((t,j),0)+1
                    addb(coeff2, B(t))
    # (SC-h-j0) strong scaling with fixed multiset Q of h primitive copies at level j0
    maxlev=max(bdict) if bdict else 1
    for j0 in sorted(set([maxlev]+[u for u in bdict])):
        for (r,u) in pairs:
            for k in range(1,10):
                kr=k*r
                if kr>9: break
                for h in range(1,10-kr):
                    s=kr+h
                    if k*u + h*j0 - k - h + 1 <= 9: continue
                    coeff={(r,u):1}
                    for j in range(s,10):
                        if (s,j) in pid: coeff[(s,j)]=coeff.get((s,j),0)+1
                    addb(coeff, B(s))
        for u in sorted(bdict):
            for k in range(1,10):
                for h in range(1,10-k):
                    s=k+h
                    if k*u + h*j0 - k - h + 1 <= 9: continue
                    coeff={}
                    for j in range(s,10):
                        if (s,j) in pid: coeff[(s,j)]=coeff.get((s,j),0)+1
                    addb(coeff, B(s)-bdict[u])
    # (SC-h) scaling rows: r>=2: beta_{u,r}+T_s <= B_s for s=k*r+h<=9,
    # k>=1,h>=0, k*(u-1)+h+1>9.
    for (r,u) in pairs:
        for k in range(1,10):
            kr=k*r
            if kr>9: break
            for h in range(0,10-kr):
                s=kr+h
                if k*(u-1)+h+1<=9: continue
                coeff={(r,u):1}
                for j in range(s,10):
                    if (s,j) in pid: coeff[(s,j)]=coeff.get((s,j),0)+1
                addb(coeff, B(s))
    # r=1: b_u + T_s <= B_s, s=k+h, k>=1,h>=0, k*(u-1)+h+1>9
    for u in sorted(bdict):
        for k in range(1,10):
            for h in range(0,10-k):
                s=k+h
                if k*(u-1)+h+1<=9: continue
                coeff={}
                for j in range(s,10):
                    if (s,j) in pid: coeff[(s,j)]=coeff.get((s,j),0)+1
                addb(coeff, B(s)-bdict[u])
    # support z: beta <= B_r z, z<=1
    if use_C or use_S1:
        for (r,j) in pairs:
            add({N+pid[(r,j)]:F(1), zoff+pid[(r,j)]:-B(r)}, 0)
            add({zoff+pid[(r,j)]:F(1)}, 1)
    Mbig=F(Mbig_val)
    if use_C:
        strata2=[(u,r) for (r,u) in pairs]
        allstr=[(u,r,True) for (u,r) in strata2]+[(u,1,False) for u in sorted(bdict)]
        for ia in range(len(allstr)):
            u,r,hz1=allstr[ia]
            for ib in range(ia,len(allstr)):
                v,s,hz2=allstr[ib]
                t=r+s
                if t>9: continue
                Bt=B(t)
                # one-sided (C) full strata
                coeff={}
                if hz1: coeff[(r,u)]=coeff.get((r,u),0)+1
                else: pass
                if hz2: coeff[(s,v)]=coeff.get((s,v),0)+1
                for j in range(t, min(9,u+v-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
                zex=[]; nz=0; const_rhs=Bt+1
                if hz1: zex.append((zoff+pid[(r,u)],Mbig)); nz+=1
                else: const_rhs -= bdict[u]
                if hz2: zex.append((zoff+pid[(s,v)],Mbig)); nz+=1
                else: const_rhs -= bdict[v]
                addb(coeff, const_rhs + nz*Mbig, zex)
                # two-sided (C_2^pm)
                coeff={}
                if hz1: coeff[(r,u)]=coeff.get((r,u),0)+1
                if hz2: coeff[(s,v)]=coeff.get((s,v),0)+1
                for j in range(t,10):
                    if j<=u+v-2 or j>=u+v+2: coeff[(t,j)]=coeff.get((t,j),0)+1
                addb(coeff, const_rhs + nz*Mbig, zex)
    if use_S1 and bdict.get(1,0)>0:
        b1=bdict.get(1,0)
        for (r,u) in pairs:
            if r<2: continue
            for h in range(1,10-r):
                t=r+h
                coeff={(r,u):1}
                for j in range(t,10):
                    if not (u+h<=j<=u+2*h): coeff[(t,j)]=coeff.get((t,j),0)+1
                addb(coeff, B(t)-h*(b1-1)+Mbig, [(zoff+pid[(r,u)],Mbig)])
        for u in sorted(bdict):
            bu=bdict[u]
            for h in range(1,8):
                t=1+h
                if t>9: continue
                coeff={}
                for j in range(t,10):
                    if not (u+h<=j<=u+2*h): coeff[(t,j)]=coeff.get((t,j),0)+1
                addb(coeff, B(t)-bu-h*(b1-1))
    if use_RSG:
        Cmin=sum(F(bu*(bu-1),2) for bu in bdict.values())
        Cmax=Cmin
        for (r,j) in pairs:
            svar=soff+pid[(r,j)]
            add({svar:F(1)},1)
            add({N+pid[(r,j)]:F(1), svar:F(-1)}, B(r)-1)
            Br=B(r)
            # RSG-min: C*m - Bcoef*rho <= rhs where m>=n+D, valid when C>0
            Ccoef=F(r*(Lp+2*b)-b*(j+1))
            Bcoef=F(b*(r-1))
            rhs=F(r*b)+r*Cmax-F(b*(Br+1),2)
            if Ccoef>0:
                d={i:Ccoef for i in range(N)}; d[Ridx]=-Bcoef; d[svar]=Mbig
                add(d, rhs-Ccoef*n+Mbig)
            # RSG-max: A*m - Bcoef*rho >= rhs2, valid when A<0 using m>=n+D
            Acoef=F(r*(Lp+b)-b*j)
            rhs2=F(b*(Br-1),2)-r*Cmin
            if Acoef<0:
                d={i:-Acoef for i in range(N)}; d[Ridx]=Bcoef; d[svar]=Mbig
                add(d, -rhs2+Acoef*n+Mbig)
    bounds=[(F(0),None)]*N
    for (r,j) in pairs: bounds.append((F(0),B(r)))
    bounds.append((F(0),None))
    bounds += [(F(0),F(1))]*(2*P)
    return dict(rows=rows,c=c,const=const,N=N,P=P,TOT=TOT,Ridx=Ridx,zoff=zoff,soff=soff,
                pairs=pairs,pid=pid,bv=bv,vars=m0['vars'],types=m0['types'],b=bdict,
                n=n,p=tuple(p),lam=lam,mu=mu,is_open=is_open,Lp=Lp,bounds=bounds)

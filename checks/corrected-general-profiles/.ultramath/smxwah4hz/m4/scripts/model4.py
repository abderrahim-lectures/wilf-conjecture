"""q=9 model with x, beta, R(rho), z(support), s_level(saturation), and
strong valid rows: C one/two-sided, S1, RSG, L1/L2, SC."""
from fractions import Fraction as F
from math import comb
from q9base import build_model, Kfun

def build4(p, lam, mu, is_open, use_C=True, use_S1=True, use_RSG=True, Mbig_val=100000):
    m0 = build_model(p, lam, mu, is_open, with_C=False)
    N = m0['N']; n = m0['n']; Lp = m0['Lp']; bdict = m0['b']; b = n-1
    bv = {}
    for i,(ti,jj) in enumerate(m0['vars']):
        r = m0['types'][ti][0]
        bv.setdefault((r,jj), []).append(i)
    pairs = sorted(bv.keys())
    P = len(pairs); pid = {pr:k for k,pr in enumerate(pairs)}
    # layout: x [0,N), beta [N,N+P), R, z [..], s_level [..]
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
    for d,ub in m0['rows']:
        add(d,ub)
    # beta equality
    for k,(r,j) in enumerate(pairs):
        d={i:F(1) for i in bv[(r,j)]}
        d[N+k]=F(-1)
        add(d,0)
    extra = (F(1) if lam==0 else F(1, lam.denominator)) if is_open else F(0)
    # R >= lam(n+D)+extra
    d={i:lam for i in range(N)}; d[Ridx]=F(-1)
    add(d, -(lam*n+extra))
    add({Ridx:F(-1)}, F(0))
    if not is_open:
        # R = lam(n+D)
        d={i:lam for i in range(N)}; d[Ridx]=F(-1)
        add(d, -(lam*n))
    def B(r): return F(comb(n+r-2, r))
    def beta_expr(coeff):
        d={}
        for (r,j),v in coeff.items():
            if (r,j) in pid: d[N+pid[(r,j)]]=d.get(N+pid[(r,j)],0)+F(v)
        return d
    def add_beta(coeff, ub, zextra=None, Mbig=0, nz=0):
        d=beta_expr(coeff)
        if zextra:
            for zv,co in zextra:
                d[zv]=d.get(zv,0)+F(co)
        add(d, ub)
    # degree caps (already in base x rows, add beta)
    for r in range(2,10):
        add_beta({(r,j):1 for (rr,j) in pairs if rr==r}, B(r))
    # L1 self-capacity one-sided and two-sided
    for (r,u) in pairs:
        t=2*r
        if t>9: continue
        coeff={(r,u):2}
        for j in range(t, min(9,2*u-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
        add_beta(coeff, B(t)+1)
        coeff={(r,u):2}
        for j in range(t,10):
            if j<=2*u-2 or j>=2*u+2: coeff[(t,j)]=coeff.get((t,j),0)+1
        add_beta(coeff, B(t)+1)
    # k copies same stratum
    for (r,u) in pairs:
        for k in range(2,10):
            t=k*r
            if t>9: break
            coeff={(r,u):k}
            lo=k*u-k+1; hi=k*u+k-1
            for j in range(t,10):
                if j<lo or j>hi: coeff[(t,j)]=coeff.get((t,j),0)+1
            add_beta(coeff, B(t)+k-1)
    # fixed primitive L2 one/two-sided and k copies
    for u in sorted(bdict):
        bu=bdict[u]
        for s in range(1,9):
            t=1+s
            if t>9: continue
            if s==1:
                for v in sorted(bdict):
                    coeff={}
                    for j in range(t, min(9,u+v-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
                    add_beta(coeff, B(t)-bu-bdict[v])
                    coeff={}
                    for j in range(t,10):
                        if j<=u+v-2 or j>=u+v+2: coeff[(t,j)]=coeff.get((t,j),0)+1
                    add_beta(coeff, B(t)-(bu+bdict[v]-1))
            else:
                for v in range(s,10):
                    if (s,v) not in pid: continue
                    coeff={(s,v):1}
                    for j in range(t, min(9,u+v-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
                    add_beta(coeff, B(t)-bu+1)
                    coeff={(s,v):1}
                    for j in range(t,10):
                        if j<=u+v-2 or j>=u+v+2: coeff[(t,j)]=coeff.get((t,j),0)+1
                    add_beta(coeff, B(t)-bu+1)
    # SC rows
    for (r,u) in pairs:
        for k in range(2,10):
            kr=k*r
            if kr>9: break
            if k*(u-1)+1<=9: continue
            coeff={(r,u):1}
            for j in range(kr,10):
                if (kr,j) in pid: coeff[(kr,j)]=coeff.get((kr,j),0)+1
            add_beta(coeff, B(kr))
    for u in sorted(bdict):
        for k in range(2,10):
            if k*(u-1)+1<=9: continue
            coeff={}
            for j in range(k,10):
                if (k,j) in pid: coeff[(k,j)]=coeff.get((k,j),0)+1
            add_beta(coeff, B(k)-bdict[u])
    # support z constraints beta <= B z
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
                # one-sided (C)
                coeff={}
                if hz1: coeff[(r,u)]=coeff.get((r,u),0)+1
                if hz2: coeff[(s,v)]=coeff.get((s,v),0)+1
                for j in range(t, min(9,u+v-2)+1): coeff[(t,j)]=coeff.get((t,j),0)+1
                zex=[]; nz=0
                if hz1: zex.append((zoff+pid[(r,u)],Mbig)); nz+=1
                if hz2: zex.append((zoff+pid[(s,v)],Mbig)); nz+=1
                add_beta(coeff, Bt+1+nz*Mbig, zex)
                # two-sided
                coeff={}
                if hz1: coeff[(r,u)]=coeff.get((r,u),0)+1
                if hz2: coeff[(s,v)]=coeff.get((s,v),0)+1
                for j in range(t,10):
                    if j<=u+v-2 or j>=u+v+2: coeff[(t,j)]=coeff.get((t,j),0)+1
                add_beta(coeff, Bt+1+nz*Mbig, zex)
    if use_S1:
        b1=bdict.get(1,0)
        for (r,u) in pairs:
            if r<2: continue
            for h in range(1,10-r):
                t=r+h
                Bt=B(t)
                coeff={(r,u):1}
                for j in range(t,10):
                    if not (u+h<=j<=u+2*h): coeff[(t,j)]=coeff.get((t,j),0)+1
                # beta + h(b1-1) + out <= Bt + M(1-z)
                add_beta(coeff, Bt - h*(b1-1) + Mbig, [(zoff+pid[(r,u)], Mbig)])
        # r=1 unconditional
        for u in sorted(bdict):
            bu=bdict[u]
            for h in range(1,8):
                t=1+h
                if t>9: continue
                coeff={}
                for j in range(t,10):
                    if not (u+h<=j<=u+2*h): coeff[(t,j)]=coeff.get((t,j),0)+1
                add_beta(coeff, B(t) - bu - h*(b1-1))
    if use_RSG:
        Cmin=sum(F(bu*(bu-1),2) for bu in bdict.values())
        Cmax=Cmin
        for (r,j) in pairs:
            svar = soff+pid[(r,j)]
            add({svar:F(1)}, 1)
            # beta_{j,r} <= B_r -1 + svar
            add({N+pid[(r,j)]:F(1), svar:F(-1)}, B(r)-1)
            Br=B(r)
            # RSG-min: [r(Lp+2b)-b(j+1)] m - b(r-1) rho <= rb + rCmax - b(Br+1)/2, m>=n+D
            Ccoef = F(r*(Lp+2*b) - b*(j+1))
            Bcoef = F(b*(r-1))
            rhs = F(r*b) + r*Cmax - F(b*(Br+1),2)
            if Ccoef > 0:
                # Ccoef*(n+D) - Bcoef*R <= rhs  + M(1-s)
                d={i:Ccoef for i in range(N)}
                d[Ridx]=-Bcoef
                d[svar]=Mbig
                add(d, rhs - Ccoef*n + Mbig)
            # RSG-max: [r(Lp+b)-bj] m - b(r-1)rho >= b(Br-1)/2 - rCmin
            Acoef = F(r*(Lp+b) - b*j)
            rhs2 = F(b*(Br-1),2) - r*Cmin
            if Acoef < 0:
                # Acoef*(n+D) - Bcoef*R >= rhs2 - M(1-s)
                # -> -Acoef*(n+D) + Bcoef*R <= -rhs2 + M(1-s)
                d={i:-Acoef for i in range(N)}
                d[Ridx]=Bcoef
                d[svar]=Mbig
                add(d, -rhs2 + Acoef*n + Mbig)
    bounds=[(F(0),None)]*N
    for (r,j) in pairs: bounds.append((F(0),B(r)))
    bounds.append((F(0),None))  # R >= 0 handled by row; let free with row
    bounds += [(F(0),F(1))]*(2*P)
    return dict(rows=rows,c=c,const=const,N=N,P=P,TOT=TOT,Ridx=Ridx,zoff=zoff,soff=soff,
                pairs=pairs,pid=pid,bv=bv,vars=m0['vars'],types=m0['types'],b=bdict,
                n=n,p=tuple(p),lam=lam,mu=mu,is_open=is_open,Lp=Lp,bounds=bounds)

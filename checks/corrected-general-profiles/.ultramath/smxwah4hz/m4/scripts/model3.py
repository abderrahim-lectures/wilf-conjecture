"""q=9 LP with explicit beta_{j,r} variables, z indicators, R variable.
Variable layout: x (N), beta (P), R, z (P).
Branches can be placed on beta integrality and z binary.
"""
from fractions import Fraction as F
from math import comb
from q9base import build_model, Kfun
import ineq9 as AI
from ineq2 import add_uncond_rows

def build3(p, lam, mu, is_open, with_C=False):
    m0 = build_model(p, lam, mu, is_open, with_C=False)
    N = m0['N']; n = m0['n']; Lp = m0['Lp']; bdict = m0['b']; b = n-1
    # pairs (r,j) with nonempty bv
    bv = {}
    for i,(ti,jj) in enumerate(m0['vars']):
        r = m0['types'][ti][0]
        bv.setdefault((r,jj), []).append(i)
    pairs = sorted(bv.keys())  # list of (r,j)
    P = len(pairs)
    pid = {pr:k for k,pr in enumerate(pairs)}
    # layout: x 0..N-1, beta N..N+P-1, R N+P, z N+P+1..N+2P
    Ridx = N+P; zoff = N+P+1; TOT = N+2*P+1
    # objective raw
    c = [F(n*(9-j)-9) for (ti,j) in m0['vars']] + [F(0)]*P + [F(1)] + [F(0)]*P
    const = F(Kfun(n,9)) - n*Lp
    rows=[]
    def add(d, ub):
        dd={}
        for k,v in d.items():
            v=F(v)
            if v!=0: dd[k]=dd.get(k,0)+v
        dd={k:v for k,v in dd.items() if v!=0}
        rows.append((dd,F(ub)))
    # base rows in x only (no C) from m0
    for d,ub in m0['rows']:
        add(d,ub)
    # beta equality: sum_{var in bv} x - beta = 0
    for k,(r,j) in enumerate(pairs):
        d={i:F(1) for i in bv[(r,j)]}
        d[N+k]=F(-1)
        add(d,0)
    # D = sum x = sum beta; rho constraints
    Dcoef={i:F(1) for i in range(N)}
    extra = (F(1) if lam==0 else F(1, lam.denominator)) if is_open else F(0)
    # R >= lam*(n+D)+extra
    d={i:lam for i in range(N)}; d[Ridx]=F(-1)
    add(d, -(lam*n+extra))
    # R <= mu*(n+D)
    d={Ridx:F(1)}
    for i in range(N): d[i]=d.get(i,0)-mu
    add(d, mu*n)
    if not is_open:
        d={Ridx:F(1)}
        for i in range(N): d[i]=d.get(i,0)-lam
        add(d, lam*n)
    add({Ridx:F(-1)}, F(0))
    d={Ridx:F(1)}
    for i in range(N): d[i]=d.get(i,0)-F(1)
    add(d, F(n-1))
    # helper in beta terms
    def beta_row(coeffs, ub):
        d={}
        for (r,j),v in coeffs.items():
            if (r,j) not in pid: continue
            d[N+pid[(r,j)]]=d.get(N+pid[(r,j)],0)+F(v)
        add(d, ub)
    def B(r): return F(comb(n+r-2, r))
    # degree caps T_r <= B_r (already in base rows via x sums; add in beta)
    for r in range(2,10):
        beta_row({(r,j):1 for (rr,j) in pairs if rr==r}, B(r))
    # Macaulay bands in beta (base rows already in x; keep base only to avoid duplicate? base rows are in x)
    # Additional unconditional rows from ineq9/ineq2 need translation to beta.
    # We'll add self-capacity L1, two-sided self, fixed-primitive L2 and two-sided, SC, using beta.
    # L1 self-capacity (one-sided) and two-sided self:
    for (r,u) in pairs:
        for k in (2,):
            t=k*r
            if t>9: continue
            Bt=B(t)
            coeff={}
            coeff[(r,u)]=coeff.get((r,u),0)+k
            lo=u*k-k+1; hi=u*k+k-1
            for j in range(t,10):
                if j<lo or j>hi:
                    coeff[(t,j)]=coeff.get((t,j),0)+1
            beta_row(coeff, Bt+k-1)
    # L1 one-sided: 2 beta_{u,r} + sum_{j=2r}^{min(9,2u-2)} beta_{j,2r} <= B_{2r}+1
    for (r,u) in pairs:
        t=2*r
        if t>9: continue
        coeff={(r,u):2}
        for j in range(t, min(9,2*u-2)+1):
            coeff[(t,j)]=coeff.get((t,j),0)+1
        beta_row(coeff, B(t)+1)
    # fixed-primitive L2 one-sided and two-sided
    for u in sorted(bdict):
        bu=bdict[u]
        for s in range(1,9):
            t=1+s
            if t>9: continue
            Bt=B(t)
            if s==1:
                for v in sorted(bdict):
                    coeff={}
                    for j in range(t, min(9,u+v-2)+1):
                        coeff[(t,j)]=coeff.get((t,j),0)+1
                    beta_row(coeff, Bt-bu-bdict[v])
                    # two-sided
                    coeff2={}
                    for j in range(t,10):
                        if j<=u+v-2 or j>=u+v+2:
                            coeff2[(t,j)]=coeff2.get((t,j),0)+1
                    beta_row(coeff2, Bt-(bu+bdict[v]-1))
            else:
                for v in range(s,10):
                    if (s,v) not in pid: continue
                    coeff={(s,v):1}
                    for j in range(t, min(9,u+v-2)+1):
                        coeff[(t,j)]=coeff.get((t,j),0)+1
                    beta_row(coeff, Bt-bu+1)
                    coeff2={(s,v):1}
                    for j in range(t,10):
                        if j<=u+v-2 or j>=u+v+2:
                            coeff2[(t,j)]=coeff2.get((t,j),0)+1
                    beta_row(coeff2, Bt-bu+1)
    # SC rows
    for (r,u) in pairs:
        for k in range(2,10):
            kr=k*r
            if kr>9: break
            if k*(u-1)+1<=9: continue
            coeff={(r,u):1}
            for j in range(kr,10):
                if (kr,j) in pid: coeff[(kr,j)]=coeff.get((kr,j),0)+1
            beta_row(coeff, B(kr))
    for u in sorted(bdict):
        for k in range(2,10):
            if k*(u-1)+1<=9: continue
            coeff={}
            for j in range(k,10):
                if (k,j) in pid: coeff[(k,j)]=coeff.get((k,j),0)+1
            beta_row(coeff, B(k)-bdict[u])
    # C rows (one-sided and two-sided) with big-M z if requested
    if with_C:
        Mbig=F(100000)
        strata2=[(u,r) for (r,u) in pairs]
        prim=[(u,1) for u in sorted(bdict)]
        allstr=[(u,r,True) for (u,r) in strata2]+[(u,1,False) for u in sorted(bdict)]
        # beta <= B_r z
        for (r,j) in pairs:
            d={N+pid[(r,j)]:F(1), zoff+pid[(r,j)]: -B(r)}
            add(d,0)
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
                for j in range(t, min(9,u+v-2)+1):
                    coeff[(t,j)]=coeff.get((t,j),0)+1
                # d_beta + M(z1+z2) <= Bt+1 + 2M  (since |U|+|V|-1+sum <= Bt)
                d={}
                for (rr,jj),vv in coeff.items():
                    if (rr,jj) in pid: d[N+pid[(rr,jj)]]=d.get(N+pid[(rr,jj)],0)+F(vv)
                nz=0
                if hz1: d[zoff+pid[(r,u)]]=d.get(zoff+pid[(r,u)],0)+Mbig; nz+=1
                if hz2: d[zoff+pid[(s,v)]]=d.get(zoff+pid[(s,v)],0)+Mbig; nz+=1
                add(d, Bt+1+nz*Mbig)
                # two-sided
                coeff2={}
                if hz1: coeff2[(r,u)]=coeff2.get((r,u),0)+1
                if hz2: coeff2[(s,v)]=coeff2.get((s,v),0)+1
                for j in range(t,10):
                    if j<=u+v-2 or j>=u+v+2:
                        coeff2[(t,j)]=coeff2.get((t,j),0)+1
                d={}
                for (rr,jj),vv in coeff2.items():
                    if (rr,jj) in pid: d[N+pid[(rr,jj)]]=d.get(N+pid[(rr,jj)],0)+F(vv)
                nz=0
                if hz1: d[zoff+pid[(r,u)]]=d.get(zoff+pid[(r,u)],0)+Mbig; nz+=1
                if hz2: d[zoff+pid[(s,v)]]=d.get(zoff+pid[(s,v)],0)+Mbig; nz+=1
                add(d, Bt+1+nz*Mbig)
    # bounds: x>=0, beta 0..B_r, R free, z 0..1
    bounds=[(F(0),None)]*N
    for (r,j) in pairs: bounds.append((F(0), B(r)))
    bounds.append((None,None))
    bounds += [(F(0),F(1))]*P
    return dict(rows=rows,c=c,const=const,N=N,P=P,TOT=TOT,Ridx=Ridx,zoff=zoff,
                pairs=pairs,pid=pid,bv=bv,vars=m0['vars'],types=m0['types'],
                b=bdict,n=n,p=tuple(p),lam=lam,mu=mu,is_open=is_open,Lp=Lp,
                bounds=bounds)

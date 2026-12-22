"""q=9 model with rho variable, support z indicators, and strengthened rows."""
from fractions import Fraction as F
from math import comb, ceil
from q9base import build_model, all_profiles, cell_list, Kfun, ffloor, fceil

def add_rows_base(m):
    """Extract base model rows (without C). Returns rows, n, Lp, b, bv, N0."""
    rows=list(m['rows'])
    return rows

def build2(p, lam, mu, is_open, full_rows=True):
    """Build q9 LP with rho variable R, z indicators, and extra valid rows.
    Variables layout: x (m['N']), R, z (P).
    Returns dict with rows over combined variables, c, const, bounds.
    """
    m0 = build_model(p, lam, mu, is_open, with_C=True)
    # m0 has x vars 0..N-1, z vars N..N+P-1 with c=0 and bounds [0,1]
    N = m0['N']; P = m0['P']; TOT0 = m0['TOT']
    n = m0['n']; Lp = m0['Lp']; bdict = m0['b']; b = n-1
    # combined: x 0..N-1, R at N, z at N+1 .. N+P
    Ridx = N
    zoff = N+1
    TOT = TOT0+1
    c = list(m0['c']) + [F(0)]  # will overwrite x coeffs? m0 c includes lam; we want raw coeffs
    # raw coeffs for x:
    c = []
    for (ti,j) in m0['vars']:
        c.append(F(n*(9-j)-9))
    c.append(F(1))  # R
    c += [F(0)]*P
    const = F(Kfun(n,9)) - n*Lp
    # translate rows: m0 rows indices 0..N-1 x, N..TOT0-1 z -> shift z by +1
    rows=[]
    def tr_row(d, ub):
        nd={}
        for k,v in d.items():
            if k < N: nd[k]=nd.get(k,0)+F(v)
            else: nd[k+1]=nd.get(k+1,0)+F(v)
        return (nd, F(ub))
    for d,ub in m0['rows']:
        rows.append(tr_row(d,ub))
    # variable bounds: x>=0, z in [0,1]; R bounds handled by constraints
    # rho constraints: D = sum x
    Dcoef = {i: F(1) for i in range(N)}
    extra = (F(1) if lam==0 else F(1, lam.denominator)) if is_open else F(0)
    # R >= lam*(n+D) + extra  -> lam*D - R <= lam*n + extra  (wait: R >= lam n + lam D + extra -> lam D - R <= -(lam n+extra))
    d = {i: lam for i in Dcoef}; d[Ridx] = F(-1)
    rows.append((d, -(lam*n + extra)))
    # R <= mu*(n+D)  -> R - mu*D <= mu*n
    d = {Ridx: F(1)}
    for i,v in Dcoef.items(): d[i] = d.get(i,0) - mu*v
    rows.append((d, mu*n))
    if not is_open:
        # R = lam*(n+D): add R <= lam*n+lam D
        d = {Ridx: F(1)}
        for i,v in Dcoef.items(): d[i] = d.get(i,0) - lam*v
        rows.append((d, lam*n))
    # R >= 0, R <= n+D-1 (rho <= m-1 = n+D-1)
    d = {Ridx: F(-1)}
    rows.append((d, F(0)))
    d = {Ridx: F(1)}
    for i,v in Dcoef.items(): d[i] = d.get(i,0) - v
    rows.append((d, F(n-1)))
    # map (r,j) -> bv list
    bv = {}
    for i,(ti,jj) in enumerate(m0['vars']):
        r = m0['types'][ti][0]
        bv.setdefault((r,jj), []).append(i)
    pairs = m0['pairs']  # (r,j) with nonempty bv
    pid = {pr:k for k,pr in enumerate(pairs)}
    def zvar(r,j):
        return zoff + pid[(r,j)]
    Mbig = F(100000)
    # z indicators already have beta <= B_r z rows from m0 (translated).
    if full_rows:
        # (S1) rows
        # r>=2 strata with z var
        b1 = bdict.get(1,0)
        for (r,u) in pairs:
            if r < 2: continue
            for h in range(1, 10-r):
                t = r+h
                if t > 9: continue
                Bt = F(comb(n+t-2, t))
                d={}
                # |A_{u,r}| = beta_{u,r} = sum vars bv[(r,u)]
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                # constant h(b1-1)
                const_shift = F(h*(b1-1))
                # sum beta_{j,t} for j outside [u+h, u+2h]
                for j in range(t, 10):
                    if (u+h) <= j <= (u+2*h): continue
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                # big-M(1-z): d.x + M z <= Bt - const_shift + M
                zv = zvar(r,u)
                d[zv]=d.get(zv,0)+Mbig
                rows.append((d, Bt - const_shift + Mbig))
        # (S1) with r=1 fixed primitive strata: B_u nonempty with |B_u|=b_u
        for u in sorted(bdict):
            bu = bdict[u]
            for h in range(1, 10-1):
                t = 1+h
                if t > 9: continue
                if h*b1 - h == 0 and bu == 0: continue
                Bt = F(comb(n+t-2, t))
                d={}
                for j in range(t,10):
                    if (u+h) <= j <= (u+2*h): continue
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                rows.append((d, Bt - F(bu) - F(h*b1 - h)))
        # (C_2^pm) rows for pairs of strata
        strata2 = [(u,r) for (r,u) in pairs]
        # add primitive strata as (u,1, None, b_u)
        prim = [(u,1) for u in sorted(bdict)]
        allstr = [(u,r,True) for (u,r) in strata2] + [(u,1,False) for u in sorted(bdict)]
        for ia in range(len(allstr)):
            u,r,hasz1 = allstr[ia]
            if r==1 and bdict.get(u,0)==0: continue
            for ib in range(ia, len(allstr)):
                v,s,hasz2 = allstr[ib]
                t=r+s
                if t>9: continue
                Bt=F(comb(n+t-2,t))
                d={}
                if hasz1:
                    for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                if hasz2:
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                # sum outside band j<=u+v-2 or j>=u+v+2
                for j in range(t,10):
                    if (j <= u+v-2) or (j >= u+v+2):
                        for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                const_c = -(F(1) if r>=1 else 0) # |U|+|V|-1 constant -1
                nz=0
                if hasz1:
                    d[zvar(r,u)]=d.get(zvar(r,u),0)+Mbig; nz+=1
                if hasz2:
                    d[zvar(s,v)]=d.get(zvar(s,v),0)+Mbig; nz+=1
                # inequality: d.x -1 <= Bt + M*(2 - z1 - z2)  (if both z)
                # equivalently d.x + M(z1+z2) <= Bt + 1 + 2M
                rows.append((d, Bt + 1 + nz*Mbig))
        # RSG rows with saturation indicators s_r (degree saturation) and s_{r,j}
        # add variables s_r for each degree r present, and s_{r,j} for each pair
        # Layout after TOT: s_r (one per r in 2..9), then s_{r,j} per pair
        degs = sorted(set(r for (r,j) in pairs))
        sidx = {}
        nextv = TOT
        for r in degs:
            sidx[r]=nextv; nextv+=1
        sjidx = {}
        for pr in pairs:
            sjidx[pr]=nextv; nextv+=1
        TOT2 = nextv
        c = c + [F(0)]*(TOT2-TOT)
        # degree saturation: T_r <= B_r -1 + s_r
        for r in degs:
            Br = F(comb(n+r-2, r))
            d={}
            for j in range(r,10):
                for i in bv.get((r,j),[]): d[i]=d.get(i,0)+1
            d[sidx[r]] = F(-1)
            rows.append((d, Br-1))
            # s_r <= 1 handled by bounds
        # level saturation: beta_{j,r} <= B_r -1 + s_{r,j}
        for (r,j) in pairs:
            Br = F(comb(n+r-2, r))
            d={}
            for i in bv[(r,j)]: d[i]=d.get(i,0)+1
            d[sjidx[(r,j)]] = F(-1)
            rows.append((d, Br-1))
        # RSG inequalities with big-M*(1-s_{r,j})
        Cmin = sum(F(bu*(bu-1),2) for bu in bdict.values())
        Cmax = Cmin
        for (r,j) in pairs:
            Br = F(comb(n+r-2, r))
            svar = sjidx[(r,j)]
            # m = n + D
            # RSG-min: [r(Lp+b)-b j-b] m - b(r-1) R <= -b(Br+1)/2 - r Cmin
            A = F(r*(Lp+b) - b*j - b)
            Bcoef = F(b*(r-1))
            rhs = -F(b*(Br+1),2) - r*Cmin
            # LHS = A(n+D) - Bcoef R <= rhs + M(1-s)
            d={}
            for i in range(N): d[i]=d.get(i,0)+A
            d[Ridx]=d.get(Ridx,0)-Bcoef
            d[svar]=d.get(svar,0)+Mbig
            rows.append((d, rhs + A*n + Mbig))
            # RSG-max: [r(Lp+2b)-bj] m - b(r-1)R >= b(Br-1)/2 + r Cmax
            A2 = F(r*(Lp+2*b) - b*j)
            rhs2 = F(b*(Br-1),2) + r*Cmax
            # -A2(n+D) + Bcoef R <= -rhs2 + M(1-s)
            d={}
            for i in range(N): d[i]=d.get(i,0)-A2
            d[Ridx]=d.get(Ridx,0)+Bcoef
            d[svar]=d.get(svar,0)+Mbig
            rows.append((d, -rhs2 - A2*n + Mbig))
        # bounds: x>=0, R free-ish (constraints bound it), z in [0,1], s in [0,1]
        bounds = [(F(0), None)]*N + [(None, None)] + [(F(0), F(1))]*(TOT2-N-1)
        return dict(rows=rows, c=c, const=const, N=N, TOT=TOT2, Ridx=Ridx,
                    zoff=zoff, P=P, vars=m0['vars'], types=m0['types'], pairs=pairs,
                    bv=bv, b=bdict, n=n, p=tuple(p), lam=lam, mu=mu, is_open=is_open,
                    Lp=Lp, sidx=sidx, sjidx=sjidx, bounds=bounds)
    bounds = [(F(0), None)]*N + [(None, None)] + [(F(0), F(1))]*P
    return dict(rows=rows, c=c, const=const, N=N, TOT=TOT, Ridx=Ridx, zoff=zoff, P=P,
                vars=m0['vars'], types=m0['types'], pairs=pairs, bv=bv, b=bdict,
                n=n, p=tuple(p), lam=lam, mu=mu, is_open=is_open, Lp=Lp, bounds=bounds)

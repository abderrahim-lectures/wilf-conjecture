#!/usr/bin/env python3
"""Independent copy-based activity+moment model builder (separate module)."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
Q=9
q_global=9
def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def BPs(q=Q): return sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
def cell_list(q=Q):
    bps=BPs(q); out=[]
    for i in range(len(bps)-1):
        out.append((bps[i],bps[i],False)); out.append((bps[i],bps[i+1],True))
    return out
def Kfun(n): return n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n
def compositions(total, parts):
    # all tuples length parts nonneg sum total
    if parts==1:
        yield (total,); return
    for x in range(total+1):
        for rest in compositions(total-x,parts-1):
            yield (x,)+rest

def build_refined_12(b1,b2,lam,mu,is_open,with_order=True):
    # B has b1 elements in level1, b2 in level2; n=1+b1+b2
    n=1+b1+b2
    p=[0]*8
    p[0]=1+b1; p[1]=b2
    p=tuple(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,Q)) # = b2
    # element-level subtypes: counts tuple length b1+b2, levels: first b1 are level1, rest level2
    elem_levels=[1]*b1+[2]*b2
    subtypes=[]  # dict counts,r,n1,n2,S,lo,hi
    for r in range(2,Q+1):
        for ct in compositions(r,b1+b2):
            if sum(ct)!=r: continue
            n1=sum(ct[:b1]); n2=sum(ct[b1:])
            S=n1*1+n2*2
            c1=n1+1-r
            if c1>=0: tmin=S+ffloor(F(c1)*lam)
            else: tmin=S+ffloor(F(c1)*mu)
            tmax=S+fceil(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi:
                subtypes.append(dict(ct=ct,r=r,n1=n1,n2=n2,S=S,lo=lo,hi=hi))
    # vars
    vars_=[]; idx_by_t={}
    for ti,T in enumerate(subtypes):
        idx_by_t[ti]={}
        for j in range(T['lo'],T['hi']+1):
            idx_by_t[ti][j]=len(vars_); vars_.append((ti,j))
    N=len(vars_)
    extra=F(1) if (is_open and lam==0) else (F(1,lam.denominator) if is_open else F(0))
    const=F(Kfun(n))-n*Lp+lam*n+extra
    coeff=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={k:F(v) for k,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    # per subtype cap1
    for ti,T in enumerate(subtypes):
        if idx_by_t[ti]: add({k:1 for k in idx_by_t[ti].values()},1)
    # degree caps B_r
    byr={}
    for k,(ti,j) in enumerate(vars_): byr.setdefault(subtypes[ti]['r'],[]).append(k)
    for r,idxs in byr.items(): add({k:1 for k in idxs},comb(n+r-2,r))
    # Macaulay bands aggregated over degree r and level j in [r,min(Q,r+w-1)]
    def hdict(r,w):
        return {k:1 for k,(ti,j) in enumerate(vars_) if subtypes[ti]['r']==r and r<=j<=min(Q,r+w-1)}
    pfull={j:p[j-1] for j in range(1,Q)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,Q-1)+1))-1
    Hcache={(r,w):hdict(r,w) for w in range(1,Q) for r in range(2,Q+1)}
    for w in range(1,Q):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({k:2*v for k,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for k,v in cur.items(): e[k]=e.get(k,0)+r*v
                for k,v in prev.items(): e[k]=e.get(k,0)-(H1+r-1)*v
                add(e,0)
    # linear aggregate inequalities: need bv[(r,j)] = sum over subtypes with r and level j
    bv={}
    for k,(ti,j) in enumerate(vars_):
        r=subtypes[ti]['r']; bv.setdefault((r,j),[]).append(k)
    b={1:b1,2:b2}; b={k:v for k,v in b.items() if v>0}
    # L1a same stratum k=2, L1b primitive pair
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for k in bv[(r,u)]: d[k]=d.get(k,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for k in bv.get((t,l),[]): d[k]=d.get(k,0)+1
            add(d,comb(n+t-2,t)+1)
    B2=comb(n,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for k in bv.get((2,l),[]): d[k]=d.get(k,0)+1
        add(d,B2+1-2*b[u])
    # L2 fixed primitive (weaker Bt and stronger with support? use unconditional Bt)
    for u in sorted(b):
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t,min(Q,u+v-2)+1):
                        for k in bv.get((t,l),[]): d[k]=d.get(k,0)+1
                    add(d,Bt-b[v])
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for k in bv[(s,v)]: d[k]=d.get(k,0)+1
                    for l in range(t,min(Q,u+v-2)+1):
                        for k in bv.get((t,l),[]): d[k]=d.get(k,0)+1
                    add(d,Bt)
    # SC h=0 and SC-h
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
                    for kk in bv[(r,u)]: d[kk]=d.get(kk,0)+1
                    for j in range(s,Q+1):
                        for kk in bv.get((s,j),[]): d[kk]=d.get(kk,0)+1
                    add(d,comb(n+s-2,s))
    for u in sorted(b):
        for h in range(1,Q+1):
            s=1+h
            if s>Q: break
            if not any(u+h*jj-h>Q for jj in sorted(b)): continue
            d={}
            for j in range(s,Q+1):
                for kk in bv.get((s,j),[]): d[kk]=d.get(kk,0)+1
            add(d,comb(n+s-2,s)-b[u])
    # selfCk rows
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            for k in range(2,Q//r+1):
                t=k*r
                if t>Q: break
                d={}
                for kk in bv.get((r,u),[]): d[kk]=d.get(kk,0)+k
                for j in range(t,Q+1):
                    if j<=k*u-k or j>=k*u+k:
                        for kk in bv.get((t,j),[]): d[kk]=d.get(kk,0)+1
                if d: add(d,comb(n+t-2,t)+(k-1))
    for u in sorted(b):
        for k in range(2,Q+1):
            d={}
            for j in range(k,Q+1):
                if j<=k*u-k or j>=k*u+k:
                    for kk in bv.get((k,j),[]): d[kk]=d.get(kk,0)+1
            if d: add(d,comb(n+k-2,k)-k*b[u]+(k-1))
    if with_order:
        # cover relations: tau' = tau + one element; valid only if both subtypes exist as variables (or one)
        # map ct tuple -> ti
        ti_of={T['ct']:ti for ti,T in enumerate(subtypes)}
        def cumulative_ge(ti,J):
            return {k:1 for j,k in idx_by_t[ti].items() if j>=J}
        def cumulative_le(ti,J):
            return {k:1 for j,k in idx_by_t[ti].items() if j<=J}
        for ti,T in enumerate(subtypes):
            ct=T['ct']; r=T['r']
            if r>=Q: continue
            for eidx in range(b1+b2):
                ct2=list(ct); ct2[eidx]+=1; ct2=tuple(ct2)
                ti2=ti_of.get(ct2)
                if ti2 is None: continue
                # level(ti2) >= level(ti)+1: for all J, x_ti(>=J)+x_ti2(<=J)<=1
                for J in range(0,13):
                    d={}
                    for k,v in cumulative_ge(ti,J).items(): d[k]=d.get(k,0)+v
                    for k,v in cumulative_le(ti2,J).items(): d[k]=d.get(k,0)+v
                    if d: add(d,1)
        # within-level swaps x_i -> x_j (i<j): level nondecreasing and gap<=1 (same level interval length m)
        groups=[list(range(0,b1)), list(range(b1,b1+b2))]
        for ti,T in enumerate(subtypes):
            ct=T['ct']
            for grp in groups:
                for aidx in range(len(grp)):
                    for bidx in range(aidx+1,len(grp)):
                        i=grp[aidx]; jj=grp[bidx]
                        if ct[i]==0: continue
                        ct2=list(ct); ct2[i]-=1; ct2[jj]+=1; ct2=tuple(ct2)
                        ti2=ti_of.get(ct2)
                        if ti2 is None: continue
                        # ct2 has larger sum (replaced smaller element by larger) -> level(ti2) >= level(ti)
                        for J in range(0,13):
                            d={}
                            # if ti2 level <=J and ti level >=J? monotone: level(ti)<=level(ti2)
                            # forbid level(ti2)<level(ti): x_ti2(>=J)+x_ti(<=J-1)?
                            # level(ti2) >= level(ti): x_ti(>=J)+x_ti2(<=J-1)<=1
                            pass
                        # use: level(ti2)>=level(ti): x_ti(>=J)+x_ti2(<=J-1)<=1
                        for J in range(1,13):
                            d={}
                            for k,v in cumulative_ge(ti,J).items(): d[k]=d.get(k,0)+v
                            for k,v in cumulative_le(ti2,J-1).items(): d[k]=d.get(k,0)+v
                            if d: add(d,1)
                        # gap <=1: level(ti2) <= level(ti)+1: x_ti(<=J)+x_ti2(>=J+2)<=1
                        for J in range(0,13):
                            d={}
                            for k,v in cumulative_le(ti,J).items(): d[k]=d.get(k,0)+v
                            for k,v in cumulative_ge(ti2,J+2).items(): d[k]=d.get(k,0)+v
                            if d: add(d,1)
    return dict(const=const,c=coeff,rows=rows,N=N,vars=vars_,subtypes=subtypes,p=p,lam=lam,mu=mu,is_open=is_open)

def add_carry_activity(m,b1,b2):
    N=m['N']; k=b1+b2
    # columns: x 0..N-1, alpha=N, y=N+1..N+k,
    # then for each subtype: u_j for j in J (lo..q plus bucket if tmax>q), w_j same
    alpha_col=N; y0=N+1; cur=N+1+k
    # map (ti,j)->x index
    xidx={}
    for vi,(ti,j) in enumerate(m['vars']): xidx[(ti,j)]=vi
    # Determine U levels per subtype: from its window lo to q; if tmax>q include 'B' bucket level range [q+1, tmax]
    # Need tmax (unclipped); recompute using lam/mu? m stores lam,mu,is_open; subtype stores S,r,n1,n2,lo,hi
    lam,mu=m['lam'],m['mu']
    u_info=[]  # (ti, j_or_None_bucket, u_col, w_col, low, high)
    rows=[]
    # copy base rows
    for d,u0 in m['rows']: rows.append((dict(d),u0))
    # alpha bounds, y bounds
    rows.append(({alpha_col:-1}, -lam)); rows.append(({alpha_col:1}, mu))
    for i in range(k):
        rows.append(({y0+i:-1}, F(0))); rows.append(({y0+i:1}, F(1)))
    by_t={}
    for vi,(ti,j) in enumerate(m['vars']): by_t.setdefault(ti,[]).append((vi,j))
    # for all subtypes including those with no x vars? subtypes list only includes those with lo<=hi; if no vars, it can still have sum at some level but no x; however such subtype can't be Apéry in q; but its Φ still exists; no x so no need activity? It might matter? If no x vars, constraints on Φ not needed for x, so skip.
    for ti,lst in by_t.items():
        T=m['subtypes'][ti]; r=T['r']; S=T['S']; ct=T['ct']
        lo=T['lo']; hi=T['hi']
        # tmax unclipped:
        tmax=S+fceil(F(r)-F(r-1)*lam)-1
        J=list(range(lo,Q+1)) if False else list(range(lo,10))
        # Note hi<=9; J should include lo..min(9,tmax); add bucket if tmax>9
        J=[j for j in range(lo,10) if j<=tmax]
        bucket = tmax>9
        levels=[(j, False) for j in J] + ([('B',True)] if bucket else [])
        # add u,w columns
        entries=[]
        for jj,isb in levels:
            ucol=cur; wcol=cur+1; cur+=2
            if isb:
                low=F(10-S)   # level>=10 => Phi>=10-S
                high=F(r+1)   # upper bound on Phi: sum y <= r, -(r-1)alpha <=... use M
                # widen high to 2r+2 safe
                high=F(2*r+2)
            else:
                low=F(jj-S); high=F(jj-S+1)
            entries.append((jj,isb,ucol,wcol,low,high))
        # sum u =1
        rows.append(({e[2]:F(1) for e in entries},F(1)))
        rows.append(({e[2]:F(-1) for e in entries},F(-1)))
        # w bounds and sum w = Phi
        dsum={}
        for jj,isb,ucol,wcol,low,high in entries:
            # w >= low*u -> low*u - w <=0
            rows.append(({ucol:low, wcol:F(-1)},F(0)))
            # w <= high*u -> w - high*u <=0
            rows.append(({wcol:F(1), ucol:-high},F(0)))
            dsum[wcol]=dsum.get(wcol,0)+1
        for idx,cnt in enumerate(ct):
            if cnt: dsum[y0+idx]=dsum.get(y0+idx,0)-cnt
        dsum[alpha_col]=dsum.get(alpha_col,0)+(r-1)
        rows.append((dsum,F(0)))
        rows.append(({kk:-vv for kk,vv in dsum.items()},F(0)))
        # x_{ti,j} <= u_{ti,j}: x - u <=0
        for vi,j in lst:
            # find u for level j
            ucol=None
            for jj,isb,uc,wc,low,high in entries:
                if not isb and jj==j: ucol=uc; break
            if ucol is None: raise RuntimeError(('no u for level',ti,j,lo,tmax))
            rows.append(({vi:F(1), ucol:F(-1)},F(0)))
    TOT=cur
    c=[F(0)]*TOT
    for i,x in enumerate(m['c']): c[i]=x
    return dict(m=m,rows=rows,c=c,N=TOT,const=m['const'])


from fractions import Fraction as F
from math import comb

def add_moment_to_activity(cc,m,b1,b2):
    # cc from add_carry_activity; identify u columns by subtype/level from cc? We need mapping.
    # Recompute mapping same as add_carry_activity: x cols 0..m['N']-1; alpha=N0; y=N0+1..N0+k; pairs u,w in subtype order with same levels J+bucket
    N0=m['N']; k=b1+b2; alpha_col=N0; y0=N0+1; cur=N0+1+k
    # levels per subtype as in add_carry_activity
    lam,mu=m['lam'],m['mu']
        # need list of subtypes with vars; add_carry_activity iterated by_t keys order? by_t built from m['vars']; in Python insertion order by ti appearance
    by_t={}
    for vi,(ti,j) in enumerate(m['vars']): by_t.setdefault(ti,[]).append((vi,j))
    entries_by_ti={}
    for ti,lst in by_t.items():
        T=m['subtypes'][ti]; r=T['r']; S=T['S']
        lo=T['lo']; hi=T['hi']
        tmax=S+fceil(F(r)-F(r-1)*lam)-1
        J=[j for j in range(lo,10) if j<=tmax]
        bucket=tmax>9
        levels=[(j,False) for j in J]+([('B',True)] if bucket else [])
        es=[]
        for jj,isb in levels:
            ucol=cur; wcol=cur+1; cur+=2
            es.append((jj,isb,ucol,wcol))
        entries_by_ti[ti]=es
    rows=[]
    # group subtypes by level-count key (r,n1,n2) and capacity
    groups={}
    for ti,T in enumerate(m['subtypes']):
        key=(T['r'],T['n1'],T['n2']); groups.setdefault(key,[]).append(ti)
    for (r,n1,n2),tis in groups.items():
        S=n1+2*n2
        cap=1
        if n1>0: cap*=comb(b1+n1-1,n1)
        if n2>0: cap*=comb(b2+n2-1,n2)
        # L = sum over subtypes ti, levels j: j*u - bucket? bucket level >=10; we don't know exact level; use lower/upper for bucket: level in [10, S+r-1?]; moment bounds require exact sum levels; we can bound bucket contribution j>=10. For relaxation, use j=10 lower / max upper. But u bucket corresponds sums with level >9; their actual levels up to S+r-1. To be sound, need bound L from below/above; lower bound for bucket levels >=10, upper <=? max level of sum of r B elements: each b<3m, so sum+ρ <3rm → level≤3r-1. So add lower/upper rows accounting bucket interval [10,3r-1].
        # Instead introduce w? We don't have w mapping for bucket? We could ignore bucket contributions via bounds on L: L_lower = sum nonbucket j*u + 10*sum_bucket u; L_upper = sum nonbucket j*u + (3*r-1)*sum_bucket u.
        # moment inequality upper applies to true L <= expr; so L_lower <= expr (necessary)
        # lower applies to true L >= expr-cap; so L_upper >= expr-cap (necessary)
        # We'll write rows: L_lower - expr <=0 and expr-cap - L_upper <=0
        # precompute coefficients for L_lower/L_upper
        def L_coeff(use_upper):
            d={}
            for ti in tis:
                for jj,isb,ucol,wcol in entries_by_ti[ti]:
                    if isb:
                        coeff = (3*r-1) if use_upper else 10
                    else:
                        coeff = jj
                    d[ucol]=d.get(ucol,0)+coeff
            return d
        # expr = cap*S - cap*(r-1)*alpha + cap*n1/b1*Y1 + cap*n2/b2*Y2
        def expr_dict(sign): # sign=-1 for -expr? return coeffs for expr with given sign
            d={alpha_col:sign*(-cap*(r-1))}
            if b1>0 and n1>0:
                for i in range(b1): d[y0+i]=d.get(y0+i,0)+sign*F(cap*n1,b1)
            if b2>0 and n2>0:
                for i in range(b2): d[y0+b1+i]=d.get(y0+b1+i,0)+sign*F(cap*n2,b2)
            return d
        # upper: L_lower - expr <=0
        d=L_coeff(False)
        e=expr_dict(-1)
        for kk,v in e.items(): d[kk]=d.get(kk,0)+v
        rows.append(({kk:v for kk,v in d.items() if v!=0}, F(cap*S)))
        # lower: expr - cap - L_upper <=0 -> L_upper - expr <= -cap
        d=L_coeff(True)
        e=expr_dict(-1)
        for kk,v in e.items(): d[kk]=d.get(kk,0)+v
        rows.append(({kk:v for kk,v in d.items() if v!=0}, F(cap*S-cap)))
    return rows


def build_activity_ind(b1,b2,lam,mu,is_open):
    m=build_refined_12(b1,b2,lam,mu,is_open,with_order=False)
    cc=add_carry_activity(m,b1,b2)
    mr=add_moment_to_activity(cc,m,b1,b2)
    cc['rows']=cc['rows']+mr
    xN=m['N']; k=b1+b2
    ucols=set(range(xN+1+k,cc['N'],2))
    cc['n_x']=xN; cc['u_cols']=ucols
    cc['free']=set(range(cc['N']))-ucols-set(range(xN))
    return cc

from fractions import Fraction as F
from math import comb

def add_moment_to_activity(cc,m,b1,b2):
    # cc from add_carry_activity; identify u columns by subtype/level from cc? We need mapping.
    # Recompute mapping same as add_carry_activity: x cols 0..m['N']-1; alpha=N0; y=N0+1..N0+k; pairs u,w in subtype order with same levels J+bucket
    N0=m['N']; k=b1+b2; alpha_col=N0; y0=N0+1; cur=N0+1+k
    # levels per subtype as in add_carry_activity
    lam,mu=m['lam'],m['mu']
    from refined_model import fceil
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

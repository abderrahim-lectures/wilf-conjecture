from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement

def bv_of(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv

def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)

def add_prim_Ck_cell(model, maxk=9):
    """Unconditional (C_k^pm) with fixed primitive sources, cell-exact level band.
    For multiset of k primitive levels u_i with b_{u_i}>0: sum_i b_{u_i} -(k-1)
    + sum_{j excluded} beta_{j,k} <= B_k.
    Excluded: j < lo or j > hi, where lo=floor(U-(k-1)*mu_cell), hi=U+k-ceil((k-1)*lam).
    """
    Q=model.get('q',9); n=model['n']; b=model['b']; bv=bv_of(model)
    lam=model['lam']; mu=model['mu']; op=model['is_open']
    # for open cell alpha in (lam,mu): lower safe uses mu; upper safe uses lam
    # for closed alpha=lam: use lam=mu
    mu_safe = mu if op else lam
    lam_safe = lam
    rows=[]
    levels=sorted(b)
    for k in range(2,min(Q,maxk)+1):
        Bk=comb(n+k-2,k)
        for us in combinations_with_replacement(levels,k):
            U=sum(us)
            # allowed levels [lo,hi]; excluded j<=lo-1 or j>=hi+1
            lo=U - ce(F(k-1)*mu_safe)  # floor(U-(k-1)mu)=U-ceil((k-1)mu)
            hi=U + k - ce(F(k-1)*lam_safe)
            # note j range k..Q
            excl=[j for j in range(k,Q+1) if j<lo or j>hi]
            if not excl: continue
            d={}
            for j in excl:
                for i in bv.get((k,j),[]): d[i]=d.get(i,0)+1
            if not d: continue
            rhs=F(Bk - (sum(b[u] for u in us) - (k-1)))
            rows.append((d,rhs))
    return rows

def add_S1_fixed(model):
    """Unconditional (S_1) with fixed primitive A_{u,1}=B_u, b1>0."""
    Q=model.get('q',9); n=model['n']; b=model['b']; bv=bv_of(model)
    if b.get(1,0)<=0: return []
    b1=b[1]; rows=[]
    for u in sorted(b):
        for h in range(1,Q):
            t=1+h
            if t>Q: break
            Bt=comb(n+t-2,t)
            allowed_lo=u+h; allowed_hi=u+2*h
            excl=[j for j in range(t,Q+1) if j<allowed_lo or j>allowed_hi]
            if not excl: continue
            d={}
            for j in excl:
                for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
            if not d: continue
            # b_u + h*b1 - h + sum_excl <= B_t
            rhs=F(Bt - (b[u] + h*b1 - h))
            rows.append((d,rhs))
    return rows

def add_prim_C2_strict(model):
    """Primitive-primitive one? just strong full C2 with b_u+b_v-1+sum outside <=B2 (already Ck_cell includes)."""
    return []

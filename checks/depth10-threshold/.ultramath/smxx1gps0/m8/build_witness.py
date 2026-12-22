from fractions import Fraction as F
from math import comb, gcd
import sys

def generic_exact(q,n,delta,eps):
    # all w=1
    s=n-1
    tot=n*(n-1)*(q-2)
    def rec(idx,r,es):
        nonlocal tot
        if idx==s:
            if r>=2:
                E=(r-1)*delta+es
                e=E.numerator//E.denominator
                j=r+1+e
                if j<=q:
                    tot += n*(q-j)-q
            return
        for nu in range(0,q-r+1):
            rec(idx+1,r+nu,es+nu*eps[idx])
    rec(0,0,F(0))
    return tot

def find_rational_params(q,n,sopt,D=None):
    # choose offsets o_l = B^l with B=q+1 (dissociated for |coeff|<=q), eps_l=(base+o_l)/D
    B=q+1
    offs=[B**l for l in range(n-1)]
    if D is None:
        D=100000
        # ensure room
        while D < 20*max(offs)+1000:
            D*=2
    delta=F(1,D)
    target=[]
    for r in range(2,q):
        rs=r*sopt
        target.append(rs.numerator//rs.denominator)
    # choose base via interval intersection using crude bounds 0 <= sum nu o <= r*o_max
    omax=offs[-1]
    lo=-10**18; hi=10**18
    for r in range(2,q):
        tr=target[r-2]
        # floor(rsopt)*D - (r-1) <= r*base ; r*base <= (tr+1)*D - 1 - (r-1) - r*omax
        lo=max(lo, (tr*D - (r-1) + r-1)//r)
        hi=min(hi, (((tr+1)*D - 1 - (r-1) - r*omax))//r)
    if lo>hi: return None,None
    # pick base near center of [lo,hi] also within [0, D-1-omax]
    lo=max(lo,0); hi=min(hi, D-1-omax)
    if lo>hi: return None,None
    base=(lo+hi)//2
    eps=[F(base+o, D) for o in offs]
    return delta,eps

def build_witness(q,n,sopt,verbose=False):
    D=100000
    delta=eps=None
    while D<=3200000:
        delta,eps=find_rational_params(q,n,sopt,D)
        if delta is not None: break
        D*=2
    if delta is None: return None
    gv=generic_exact(q,n,delta,eps)
    D=delta.denominator
    # search M
    for M in range(1,6):
        m=D*M
        assert m%D==0
        rho=m - m//D  # alpha=1-1/D
        c=q*m-rho
        cls=[int(e*m) for e in eps]
        gens=[2*m-rho+cl for cl in cls]
        # quick check gens distinct/correct range
        if len(set(gens))<n-1: continue
        from verify_semigroup import verify_semigroup
        try:
            r=verify_semigroup(m,gens,c,verbose=False)
        except AssertionError as e:
            continue
        if r['W0rho']==gv and r['q']==q and r['n']==n:
            if verbose:
                print(f"q={q} n={n} sopt={sopt} delta={delta} eps={eps} m={m} c={c} gens={gens} W0rho={r['W0rho']}")
            return dict(q=q,n=n,m=m,c=c,rho=rho,gens=gens,delta=delta,eps=eps,W0rho=r['W0rho'],b=r['b'],Lp=r['Lp'])
    return None

if __name__=='__main__':
    cases=[(11,4,F(19,90)),(12,5,F(23,132)),(13,3,F(23,132)),(13,4,F(23,132)),(14,4,F(27,182)),(15,3,F(27,182)),(15,4,F(27,182)),(16,4,F(31,240)),(11,5,F(19,90)),(13,5,F(23,132)),(12,6,F(23,132)),(10,4,F(1,20))]
    for q,n,s in cases:
        res=build_witness(q,n,s,verbose=True)
        if res is None: print('NOT FOUND',q,n,s)

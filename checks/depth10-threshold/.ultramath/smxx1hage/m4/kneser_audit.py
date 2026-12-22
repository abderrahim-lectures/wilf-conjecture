from math import gcd
from collections import Counter

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def row_q4_new(line):
    vals=list(map(int,line.split()))
    keys=['n','p1','p2','p3','al1','al2','al3','A','P','H','delta','LT','L','m','e','rho','WT','W0T','cap4']
    return dict(zip(keys,vals))

def parse_generic(line,q):
    vals=list(map(int,line.split()))
    L0=vals[0]
    al=vals[1:q]           # alpha_1..alpha_{q-1}
    p=vals[q:2*q-2]        # p_2..p_{q-1}
    rest=vals[2*q-2:]
    n,D,delta,aq,pq,m,e,rho=rest[:8]
    # sanity
    p1=al[0]+1
    assert p1+sum(p)==n, (p1,p,n,vals)
    return dict(L0=L0,alpha=[0]+al,p2p=p,p1=p1,n=n,D=D,delta=delta,aq=aq,pq=pq,m=m,e=e,rho=rho)

def Lset_size(alpha,r):
    # |L_r| = 1 + sum_{j<=r} alpha_j (alpha indexed 1..q-1)
    return 1+sum(alpha[1:min(r,len(alpha)-1)+1])

def multiset_fail(m,rho,q,alpha,lam):
    k=len(lam)
    r=sum(lam)+k-1
    if r>q-1: return False,None
    Lr=Lset_size(alpha,r)
    Ls=[Lset_size(alpha,a) for a in lam]
    rstar=m-1-rho
    allowed=[d for d in divisors(m) if d<m and rstar % (m//d)!=0]
    rhs={d: d*(sum((Ls[i]+d-1)//d for i in range(k))-(k-1)) for d in allowed}
    fails=all(Lr < rhs[d] for d in allowed)
    return fails, (r,Lr,Ls,allowed,rhs)

def screen_q4(fn):
    from collections import Counter
    lines=[l for l in open(fn).read().splitlines()[1:] if l.strip()]
    bad=0; bad_lines=[]; sig=set()
    for idx,l in enumerate(lines,start=2):
        r=row_q4_new(l)
        alpha=[0,r['al1'],r['al2'],r['al3'],r['A']]
        m=r['m']; rho=r['rho']
        f,_=multiset_fail(m,rho,4,alpha,(1,1))
        if f:
            bad+=1; bad_lines.append(idx)
            sig.add(tuple(alpha[1:5])+tuple([r['p2'],r['p3'],r['P']])+(r['m'],r['rho']))
    return len(lines),bad,len(sig),set(bad_lines)

def screen_generic(fn,q,multisets):
    lines=[l for l in open(fn).read().splitlines() if l.strip()]
    bad=0; sig=set(); badrow=set()
    for idx,l in enumerate(lines,start=1):
        row=parse_generic(l,q)
        for lam in multisets:
            f,_=multiset_fail(row['m'],row['rho'],q,row['alpha'],lam)
            if f:
                bad+=1; badrow.add(idx)
                # signature key: alpha vector + p2..p_{q-1}? report says distinct signatures
                sig.add(tuple(row['alpha'][1:q])+tuple(row['p2p']))
                break
    return len(lines),bad,len(sig),badrow

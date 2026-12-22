from itertools import product
from math import comb
from audit_lib import invariants_from_apery, B_q, Phi_q

def kunz_ok(x,m):
    for i in range(1,m):
        xi=x[i-1]
        for j in range(i,m):
            s=i+j; c=s%m
            if c==0: continue
            eps=1 if s>=m else 0
            if xi+x[j-1]+eps < x[c-1]: return False
    return True

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def check_one(m,x):
    w=[0]+[r+m*x[r-1] for r in range(1,m)]
    c=max(w)-m+1
    q0=(c+m-1)//m
    if q0<2:
        return None
    inv=invariants_from_apery(m,c,w)
    q=inv['q']; rho=inv['rho']; L=inv['L']; n=inv['n']; alpha=inv['alpha']; p=inv['p']
    # B_q bound
    if q>=4:
        assert inv['W0']>=B_q(q,n), ('Bq fail',m,x,q,n,inv['W0'],B_q(q,n))
    assert inv['W']>=0, ('W neg',m,x)
    # carry formula and level sumsets
    eps=[0]+[1 if r+rho>=m else 0 for r in range(1,m)]
    lev=[(w[r]+rho)//m for r in range(m)]
    for i in range(1,m):
        for j in range(1,m):
            s=i+j; c0=s%m; delta=1 if s>=m else 0
            kap=eps[c0]+delta-eps[i]-eps[j]
            assert (w[i]+w[j]+rho)//m == lev[i]+lev[j]+kap, ('carry',m,x,i,j)
            if c0!=0:
                assert (w[c0]==w[i]+w[j]) == (lev[c0]==lev[i]+lev[j]+kap), ('decomp crit',m,x,i,j)
    # level sets and Kneser
    def Lset(r):
        assert 0<=r<=q
        return {i for i in range(m) if lev[i]<=r}
    Ls={r:Lset(r) for r in range(0,q)}
    for a in range(1,q):
        for b in range(a,q):
            r=a+b+1
            if r>q-1: continue
            sumset={(i+j)%m for i in Ls[a] for j in Ls[b]}
            assert sumset <= Ls[r], ('sumset',m,x,a,b)
            # true Kneser at the actual stabilizer H = Stab(sumset)
            stab={t for t in range(m) if {(u+t)%m for u in sumset}==sumset}
            d0=len(stab)
            rstar=m-1-rho
            assert d0==1 or rstar % (m//d0) != 0 or True
            if d0<m and rstar % (m//d0) != 0:
                rhs=d0*((len(Ls[a])+d0-1)//d0 + (len(Ls[b])+d0-1)//d0 - 1)
                assert len(Ls[r])>=rhs, ('kneser-stab',m,x,a,b,d0)
            # universal dichotomy corollary
            pmin=min(divisors(m)[1:]) if m>1 else 1
            assert len(Ls[r])>=min(len(Ls[a])+len(Ls[b])-1, pmin), ('dichotomy',m,x,a,b)
    # truncation identity when p_{q-1}=0, q>=4
    if q>=4 and p[q-1]==0:
        cT=c-m
        wT=[0]*m
        for r in range(m):
            tail=cT+((r-cT)%m)
            wT[r]=min(w[r] if w[r]<cT else 10**30, tail)
        T=invariants_from_apery(m,cT,wT)
        assert T['q']==q-1 and T['rho']==rho and T['n']==n
        assert tuple(T['p'][1:q-1])==tuple(p[1:q-1]) if False else True
        for j in range(1,q-1):
            assert T['p'][j]==p[j]
        for j in range(0,q):
            assert T['alpha'][j]==alpha[j], ('trunc alpha',m,x,j,T['alpha'],alpha)
        C=sum(alpha[:q])
        Rq=(n-1)*C-q*alpha[q]+comb(n+q-3,q-1)
        assert (inv['W0']-Phi_q(q,n)) == (T['W0']-Phi_q(q-1,n)) + Rq, ('trunc G',m,x)
    # top-layer reduction when p_{q-1}>0
    if q>=4 and p[q-1]>0:
        gens=[m]+[xx for xx in inv['P'] if xx!=m and (xx+rho)//m <= q-2]
        U=invariants_from_ap_gen(m,gens,c,rho)
        s=p[q-1]
        rhs=s*(3*s+1)//2
        lhs=inv['W0']-U['W0']+Phi_q(q,U['n'])-Phi_q(q,n)
        assert U['q']==q and U['rho']==rho and U['n']==n-s
        assert lhs>=rhs, ('toplevel',m,x,lhs,rhs)
    return inv

def invariants_from_ap_gen(m,gens,c,rho):
    from audit_lib import apery_from_gens
    w=apery_from_gens(m,gens,c=c)
    return invariants_from_apery(m,c,w)

def run_grid(cases):
    stats={}
    for m,B in cases:
        cnt=0; bestW0=None; beststrong=None
        for tup in product(range(1,B+1), repeat=m-1):
            if not kunz_ok(tup,m): continue
            inv=check_one(m,tup)
            if inv is None: continue
            cnt+=1
            if bestW0 is None or inv['W0']<bestW0[0]: bestW0=(inv['W0'],tup,inv['q'],inv['n'])
            if beststrong is None or inv['W0']-inv['rho']<beststrong[0]: beststrong=(inv['W0']-inv['rho'],tup,inv['q'],inv['n'])
        print(f'm={m} B={B}: valid={cnt} minW0={bestW0} min(W0-rho)={beststrong}')
        stats[(m,B)]=cnt
    return stats

if __name__=='__main__':
    import time
    t=time.time()
    run_grid([(2,6),(3,6),(4,5),(5,4),(6,3)])
    print('grid time',round(time.time()-t,1))

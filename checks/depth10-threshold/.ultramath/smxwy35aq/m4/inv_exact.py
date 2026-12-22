"""Independent exact invariants of numerical semigroups from definitions."""
from math import comb

def invariants_from_w(m, w):
    # w[0..m-1], w[0]=0, w[r]≡r mod m minimal Apéry
    assert w[0]==0 and len(w)==m
    for r in range(1,m):
        assert w[r]>0 and w[r]%m==r
    c=max(w)-m+1
    q=-(-c//m); rho=q*m-c
    assert 0<=rho<m and q>=1
    # check Apéry conditions: w_r+w_l >= w_{(r+l)%m} (with equality allowed? >=)
    for j in range(1,m):
        for l in range(j,m):
            s=w[j]+w[l]
            r=(j+l)%m
            assert s >= (0 if r==0 else w[r]), (m,j,l,s,r)
    inX=set(w)
    dec=[False]*m
    for j in range(1,m):
        for l in range(j,m):
            s=w[j]+w[l]
            if s<=max(w):
                r=s%m
                if r>0 and w[r]==s: dec[r]=True
    P=[m]+[w[r] for r in range(1,m) if not dec[r]]
    n=0; pq=0; pj=[0]*(q-1)
    for pp in P:
        if pp<c:
            n+=1
            lvl=(pp+rho)//m
            assert 1<=lvl<=q-1, (m,c,q,rho,pp,lvl)
            pj[lvl-1]+=1
        else:
            pq+=1
    # |L|: count v in [0,c) belonging to S
    L=0
    for v in range(c):
        r=v%m
        if r==0 or v>=w[r]: L+=1
    W0=n*L-q*(m-pq)+rho
    W0r=W0-rho
    Lp=sum(j*pj[j] for j in range(q-1))  # j=0..q-2 is (level-1)
    W=len(P)*L-c
    return dict(m=m,c=c,q=q,rho=rho,n=n,pq=pq,L=L,W0=W0,W0r=W0r,Lp=Lp,W=W,P=P,p=tuple(pj),w=w)

def invariants_from_kunz(m, x):
    # x[1..m-1] Kunz coords
    w=[0]+[r+m*x[r] for r in range(1,m)]
    return invariants_from_w(m,w)

def invariants_from_gens(gens, c):
    gens=sorted(set(gens))
    m=gens[0]
    lim=c+m
    rep=bytearray(lim); rep[0]=1
    for v in range(lim):
        if rep[v]:
            for g in gens:
                nv=v+g
                if nv<lim: rep[nv]=1
    assert not rep[c-1], "c is not the conductor"
    w=[None]*m
    for v in range(lim):
        if rep[v] or v>=c:
            r=v%m
            if w[r] is None: w[r]=v
    assert all(z is not None for z in w)
    assert max(w)==c+m-1
    return invariants_from_w(m,w)

if __name__=='__main__':
    # quick sanity checks on known witnesses
    for gens,c in [([13,66,69,71,133,139,141],130), ([13,42,43,122,131,132],120), ([9,11,59,61],58)]:
        z=invariants_from_gens(gens,c)
        print(gens,c,{k:z[k] for k in ['q','n','rho','W0','W0r','p','Lp']})

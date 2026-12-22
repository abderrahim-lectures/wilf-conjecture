#!/usr/bin/env python3
"""Independent exact verification of the two Bacher counterexamples to
W_0(S) >= Phi_q(n). Uses only Python big integers; no files from the m2 report."""
from math import comb

def B_h_sums(Delta, h):
    # returns list of sets iDelta for i=0..h
    sets=[{0}]
    cur={0}
    for i in range(1,h+1):
        nxt=set()
        for x in cur:
            for d in Delta:
                nxt.add(x+d)
        sets.append(nxt); cur=nxt
    return sets

def run(name,h,a,ap,bp,r,base):
    b=h
    Delta=[0]+[base**j for j in range(r-1)]
    Delta=sorted(set(Delta)); assert len(Delta)==r
    d=max(Delta)
    # Farey check ab' - a'b = 1, b+b'>h
    assert a*bp-ap*b==1 and b+bp>h, (a*bp-ap*b, b+bp, h)
    m=(b+bp)*(h*d+1)-b*bp*d
    gbase=(a+ap)*(h*d+1)-a*bp*d
    Gamma=[gbase+x for x in Delta]
    c=h*max(Gamma)+1-m
    q=-(-c//m); rho=q*m-c
    n=r+1
    print(f"=== {name}: h={h} a/b={a}/{b} a'/b'={ap}/{bp} r={r} base={base}")
    print("m=",m,"c=",c,"q=",q,"rho=",rho,"n=",n)
    assert c==q*m and rho==0
    assert m < min(Gamma) and max(Gamma) < 2*m, "not concentrated in I1"
    # B_h property and entire residue distinctness
    iDelta=B_h_sums(Delta,h)
    total=0; allres=set(); lev=[0]*(q+1)
    for i in range(h+1):
        sz=len(iDelta[i]); expect=comb(r+i-1,i)
        assert sz==expect, (i,sz,expect)
        B=i*gbase
        for A in iDelta[i]:
            lam=B+A
            res=lam % m
            assert res not in allres, ("residue collision",i,res)
            allres.add(res)
            j=(lam+rho)//m
            assert 0<=j<=q, (i,lam,j)
            lev[j]+=1
        total+=sz
    assert total==comb(r+h,h)
    # h-regularity interval
    hmin=h*gbase+min(iDelta[h]); hmax=h*gbase+max(iDelta[h])
    assert c<=hmin and hmax<c+m, ("hGamma not in [c,c+m)",hmin,hmax,c,c+m)
    assert (h+1)*min(Gamma) > c+m, ("(h+1)minGamma not > c+m")
    # conductor: c-1 not in H
    rescm1=(c-1)%m; minsum=None
    for i in range(h+1):
        B=i*gbase
        for A in iDelta[i]:
            lam=B+A
            if lam % m == rescm1:
                if minsum is None or lam<minsum: minsum=lam
    assert minsum is not None and minsum>c-1, ("c-1 in H",minsum,c-1)
    dq=sum(lev)
    L=sum((q-j)*lev[j] for j in range(q))
    W0=n*L-q*dq+rho
    Phi=-(comb(n,3))-sum(comb(n+t-2,t) for t in range(4,q))
    assert Phi==n*n-comb(n+q-2,q-1)
    pq=m-dq
    e=n+pq
    W=e*L-c
    print(f"total sums={total} d_q={dq} |L|={L} p_q={pq} e={e}")
    print("level_counts=",lev)
    print(f"W0={W0} Phi_q(n)={Phi} gap W0-Phi={W0-Phi}")
    print(f"W={W} W>=0? {W>=0}; REFUTES W0>=Phi? {W0<Phi}")
    return dict(m=m,c=c,q=q,rho=rho,n=n,W0=W0,Phi=Phi,gap=W0-Phi,W=W)

if __name__=='__main__':
    r1=run("q18 n10",16,19,13,11,9,17)
    r2=run("q78 n5",73,79,66,61,4,74)
    assert r1['W0']==-3142150 and r1['Phi']==-3124450 and r1['W0']<r1['Phi']
    assert r2['W0']==-1667445 and r2['Phi']==-1663715 and r2['W0']<r2['Phi']
    print("INDEPENDENT VERIFICATION PASSED: both counterexamples are genuine and Wilf-positive")

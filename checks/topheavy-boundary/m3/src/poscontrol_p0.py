import sys
from math import comb
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/general-q4')
import verify_general_q4 as vg

def mac_raise(mm, rr):
    if mm==0: return 0
    rem=mm; prev=10**9; res=0
    for i in range(rr,0,-1):
        lo=i; hi=prev-1
        if hi<lo: continue
        while lo<hi:
            mid=(lo+hi+1)//2
            if comb(mid,i)<=rem: lo=mid
            else: hi=mid-1
        if comb(lo,i)<=rem:
            rem-=comb(lo,i); res+=comb(lo+1,i+1); prev=lo
    return res

def check(S):
    m=S.m; rho=S.rho; c=S.c; tau=m-rho
    p1,p2,p3=S.p
    if p3!=0 or p1<2: return None
    n=S.n; k=p1-1; A=S.alpha[4]
    Pset=S.Pset; Alev=set(S.P)&set(S.L); B=Alev-{m}
    X=[set(S.X[j]) for j in range(5)]; Y=X[4]-Pset
    sums={0:{0}}; cur={0}
    for j in range(1,5):
        cur={v+b for v in cur for b in B if v+b<=c+m}; sums[j]=cur
    s2,s3,s4=sums[2],sums[3],sums[4]
    a=len(X[2]&s2); u=len(X[3]&s2); r=len((X[3]&s3)-s2)
    b2=len(Y&s2); b3=len((Y&s3)-s2); tilde3={0}|B|s2|s3; b4=len((Y&s4)-tilde3)
    ov3=len(X[3]&s2&s3); o=len(Y&s2&s3)
    v=r+ov3; w=b3+o; h2=a+u+b2; h3=v+w; z=len(Y&s4)
    assert S.alpha[2]==p2+a
    assert S.alpha[3]==u+r
    assert A==b2+b3+b4
    assert u <= comb(k+1,2)+k*p2+comb(p2+1,2), ('upair',m,S.rho,S.p,u)
    assert b2 <= k*p2+comb(p2+1,2), ('b2pair',m,S.rho,S.p,b2)
    assert 0<=ov3<=u and 0<=o<=b2, ('ov3o',m,S.rho,S.p,u,r,ov3,b2,b3,o)
    # H2
    assert a <= comb(p1,2)
    assert r <= mac_raise(a,2)
    assert 3*r <= (p1+1)*a
    assert b4 <= mac_raise(r,3)
    assert 4*b4 <= p1*(a+r)
    # H1
    assert h2 <= comb(n,2)
    assert h3 <= mac_raise(h2,2)
    assert 3*h3 <= (n+1)*h2
    assert z <= mac_raise(h3,3)
    assert 4*z <= n*(h2+h3)
    # H1'
    assert h3 <= mac_raise(a+u,2)
    assert 3*h3 <= (n+1)*(a+u)
    assert 4*z <= n*((a+u)+h3)
    # H1''
    assert v <= mac_raise(a+u,2)
    assert 3*v <= (n+1)*(a+u)
    assert z <= mac_raise(v,3)
    assert 4*z <= n*((a+u)+v)
    assert b4<=z<=A
    U=comb(n,2); Sbud=U-u-b2
    assert Sbud>=0
    return (m,S.rho,S.p,a,u,r,ov3,b2,b3,b4,o,z,Sbud)

tot=0;chk=0;bad=0
for m in range(2,10):
    for x in vg.gen_kunz(m):
        w=[0]+[r+m*x[r] for r in range(1,m)]
        S=vg.Semigroup(m,w)
        if S.p[2]!=0 or S.p[0]<2: continue
        tot+=1
        try:
            res=check(S); chk+=1
        except AssertionError as e:
            print('FAIL',m,x,S.rho,S.p,e); bad+=1
            if bad>5: sys.exit(1)
print('p3=0 p1>=2 total',tot,'checked',chk,'bad',bad)

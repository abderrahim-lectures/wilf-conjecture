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
    assert rem==0
    return res

def check_semigroup(S):
    m=S.m; rho=S.rho; c=S.c; tau=m-rho
    pj=S.p; p1,p2,p3=pj[0],pj[1],pj[2]
    if p3==0: return None
    if m <= 3*rho: return None
    n=S.n; k=p1-1; A=S.alpha[4]
    Pset=S.Pset
    Alev = set(S.P)&set(S.L)  # P∩L
    assert len(Alev)==n
    B = Alev - {m}
    X=[set(S.X[j]) for j in range(5)]
    X2p = X[2]-Pset; X3p=X[3]-Pset; Y=X[4]-Pset
    assert len(Y)==A
    sums={}
    sums[0]={0}
    cur={0}
    for j in range(1,5):
        cur={x+b for x in cur for b in B if x+b<=c+m}
        sums[j]=set(cur)
    def S_j(j): return sums[j]
    a=len(X[2]&S_j(2))
    u=len(X[3]&S_j(2))
    r=len(X[3]&(S_j(3)-S_j(2)))
    b2=len(Y&S_j(2))
    b3=len(Y&(S_j(3)-S_j(2)))
    tilde3 = {0}|B|S_j(2)|S_j(3)
    b4=len((Y&S_j(4))-tilde3)
    ov3=len(X[3]&S_j(2)&S_j(3))
    o=len(Y&S_j(2)&S_j(3))
    v=r+ov3; w=b3+o
    z=len(Y&S_j(4))
    assert S.alpha[2]==p2+a, (S.alpha[2],p2,a)
    assert S.alpha[3]==p3+u+r, (S.alpha[3],p3,u,r)
    assert A==b2+b3+b4, (A,b2,b3,b4)
    # structural pair bounds
    assert u <= comb(k+1,2)+k*p2+comb(p2+1,2), (m,'u_pair')
    assert b2 <= k*(p2+p3)+comb(p2+1,2)+p2*p3, (m,"b2_pair")
    # H2
    assert a <= comb(p1,2)
    assert r <= mac_raise(a,2)
    assert 3*r <= (p1+1)*a
    assert b4 <= mac_raise(r,3)
    assert 4*b4 <= p1*(a+r)
    # H1
    h2=a+u+b2; h3=v+w
    assert h2 <= comb(n,2)
    assert h3 <= mac_raise(h2,2)
    assert 3*h3 <= (n+1)*h2
    assert z <= mac_raise(h3,3)
    assert 4*z <= n*(h2+h3)
    # H1'
    assert h3 <= mac_raise(a+u,2)
    assert 3*h3 <= (n+1)*(a+u)
    assert z <= mac_raise(h3,3)
    assert 4*z <= n*((a+u)+h3)
    # H1''
    assert v <= mac_raise(a+u,2)
    assert 3*v <= (n+1)*(a+u)
    assert z <= mac_raise(v,3)
    assert 4*z <= n*((a+u)+v)
    assert 0<=ov3<=u and 0<=o<=b2
    assert b4<=z<=A
    U=comb(n,2); Sbud=U-u-b2
    return (m,n,p1,p2,p3,a,u,r,ov3,b2,o,b3,b4,z,Sbud)

def main(M=9):
    total=0; p3=0; checked=0; maxm=0
    examples=[]
    for m in range(2,M+1):
        vecs=vg.gen_kunz(m)
        for x in vecs:
            w=[0]+[r+m*x[r] for r in range(1,m)]
            S=vg.Semigroup(m,w)
            total+=1
            if S.p[2]==0: continue
            p3+=1
            try:
                res=check_semigroup(S)
                checked+=1
                
                if res is not None: examples.append(res)
            except AssertionError as e:
                print('FAIL m=',m,'x=',x[1:],'err=',e)
                return
    print('m up to',M,'total',total,'p3>0',p3,'checked',checked)
    from collections import Counter
    print('profiles p3>0:',Counter((e[1],e[2],e[3],e[4]) for e in examples).most_common(10))
    print('Sbud range',min(e[-1] for e in examples),max(e[-1] for e in examples))
    print('sample',examples[:3])

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 9)

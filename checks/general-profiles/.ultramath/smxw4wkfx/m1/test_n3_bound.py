from math import comb, ceil
from fractions import Fraction

def Phi(q,n): return n*n-comb(n+q-2,q-1)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def Hbound(q,u,v,rho,m):
    # n=3 two generators levels u<=v; rho/m fraction exact via Fraction maybe rho,m ints
    n=3
    Lp=(u-1)+(v-1)
    s=Fraction(rho,m)
    # ceil((r+(r-1)rho)/m) = ceil((r+(r-1)*rho)/m)
    tot=K(q,n)-n*Lp
    for r in range(2,q+1):
        ce=ceil(Fraction(r+(r-1)*rho,m))
        fl=Fraction((r-1)*rho,m).__floor__()
        for s_idx in range(r+1):
            U=(r-s_idx)*u+s_idx*v
            Jmin=U-fl
            if Jmin>q: continue
            J=U+r-ce
            if J<2: continue
            J=min(q,J)
            c=n*(q-J)-q
            if c<0: tot+=c
    return tot

# test all q 8..16, u<=v<=q-1, sample s=rho/m on grid with m varying maybe m=1? ceil depends on m and rho; approximate using large m grid
bad=[]
for q in range(8,17):
    worst=None
    for u in range(1,q):
        for v in range(u,q):
            # sample s grid 0, 1/20..19/20 and near breakpoints; use m=100, rho=a*5 (so <=100)
            for a in range(0,100):
                m=100; rho=a
                hb=Hbound(q,u,v,rho,m)
                # need ordinary G=H+rho >=0? Hbound vs -rho
                val=hb+rho
                if worst is None or val<worst[0]:
                    worst=(val,q,u,v,rho,hb)
    print('q',q,'worst Gbound+rho approx',worst)
    if worst[0]<0: bad.append(worst)
print('bad count',len(bad))

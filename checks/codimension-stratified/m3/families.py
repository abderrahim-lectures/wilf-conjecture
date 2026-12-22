import sys, os, heapq
sys.path.insert(0, os.path.abspath('../../../research/structured-d/coordinator'))
from semigroup_lib import invariants_from_apery

def build_inv(h,tau,a,b,q,g=2):
    m=g*h; rho=g*tau; u=g*a; v=g*b; c=q*m-rho
    INF=10**18
    z=[INF]*m; z[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=z[r]: continue
        for w in (m,u,v):
            nr=(r+w)%m; nd=d+w
            if nd<z[nr]: z[nr]=nd; heapq.heappush(pq,(nd,nr))
    X=[min(z[r], c+((r-c)%m)) for r in range(m)]
    return invariants_from_apery(m,X,rho=rho)

def fam_D4(q):
    k,r=divmod(q,6)
    if r==0: return (8,3,8*(2*k-1)+7,8*(3*k)+2)
    if r==1: return (8,0,8*(2*k)+5,8*(3*k)+6)
    if r==2: return (8,2,8*(2*k)+7,8*(3*k+1)+2)
    if r==3: return (8,1,8*(2*k+1)+1,8*(3*k+1)+6)
    if r==4: return (8,3,8*(2*k+1)+3,8*(3*k+2)+2)
    if r==5: return (10,7,10*(2*k+1)+7,10*(3*k+2)+6)

def fam_D5(q):
    if q<12:
        tab={4:(9,5,11,17),5:(8,6,13,14),6:(11,9,19,29),7:(9,5,17,32),
             8:(8,6,21,22),9:(11,9,30,40),10:(11,9,30,51),11:(8,6,29,30)}
        return tab[q]
    m,r=divmod(q,4)  # q=4m+r
    if r==0: A,B=m,2*m-2
    elif r==1: A,B=m,2*m-1
    elif r==2: A,B=m,2*m
    else: A,B=m+1,2*m-1
    return (11,9,11*A+8,11*B+7)

def fam_D6(q):
    t,r=divmod(q,12)
    if r==0: return (10,4,10*(4*t-1)+9,10*(4*t)+3)
    if r==1: return (10,4,10*(4*t)+3,10*(4*t)+4)
    if r==2: return (10,6,10*(4*t)+7,10*(4*t)+8)
    if r==3: return (11,7,11*(3*t)+9,11*(6*t+1)+6)
    if r==4: return (10,4,10*(4*t+1)+3,10*(4*t+1)+4)
    if r==5: return (10,6,10*(4*t+1)+7,10*(4*t+1)+8)
    if r==6: return (10,4,10*(4*t+1)+9,10*(4*t+2)+3)
    if r==7: return (11,7,11*(3*t+1)+9,11*(6*t+3)+6)
    if r==8: return (10,6,10*(4*t+2)+7,10*(4*t+2)+8)
    if r==9: return (10,4,10*(4*t+2)+9,10*(4*t+3)+3)
    if r==10: return (10,4,10*(4*t+3)+3,10*(4*t+3)+4)
    if r==11: return (10,6,10*(4*t+3)+7,10*(4*t+3)+8)

def fam_D7(q):
    k,r=divmod(q,3)
    if r==0: return (13,0,13*k+1,13*k+4)
    if r==1: return (13,1,13*k+6,13*k+8)
    if r==2: return (13,8,13*k+9,13*k+10)

Eform={
 4: lambda q: 3*(q//6)+(1 if q%6>=3 else 0),
 5: lambda q: {4:2,5:3,6:3,7:5,8:6,9:6,10:7,11:9}.get(q, q-3),
 6: lambda q: q + [-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2][q%12],
 7: lambda q: 3*(q//3),
}
FAM={4:fam_D4,5:fam_D5,6:fam_D6,7:fam_D7}

if __name__=='__main__':
    for D in [4,5,6,7]:
        bad=[]
        for q in range(4,101):
            h,tau,a,b=FAM[D](q)
            inv=build_inv(h,tau,a,b,q)
            E=q*inv['D']-inv['J']
            if inv['n']!=3 or inv['D']!=D or E!=Eform[D](q) or inv['q']!=q:
                bad.append((q,h,tau,a,b,inv['n'],inv['D'],inv['q'],E,Eform[D](q)))
        print('D',D,'bad',len(bad),bad[:5])

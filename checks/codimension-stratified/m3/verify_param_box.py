import sys, os
from math import gcd
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from semigroup_lib import gen_kunz, analyse_kunz

def apery_T(h,a,b):
    INF=10**9
    # minimal elements of <a,b> mod h by Dijkstra
    import heapq
    z=[INF]*h; z[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=z[r]: continue
        for w in (a,b):
            nr=(r+w)%h; nd=d+w
            if nd<z[nr]: z[nr]=nd; heapq.heappush(pq,(nd,nr))
    return z

cnt=0; bad=[]
for m in range(4,9):
    for k in gen_kunz(m,7):
        a=analyse_kunz(k)
        if a is None or a['q']<4 or a['n']!=3: continue
        cnt+=1
        q=a['q']; rho=a['rho']; P=a['P']
        L=[p for p in P if p<a['c']]
        assert len(L)==3 and L[0]==m
        u,v=L[1],L[2]
        g=gcd(gcd(m,u),v)
        h=m//g; aa=u//g; bb=v//g
        tau=Fraction(rho,g)
        z=apery_T(h,aa,bb)
        if any(x>=10**9 for x in z): bad.append(('unreached',m,k)); continue
        if z[aa%h]!=aa or z[bb%h]!=bb: bad.append(('gen not min',m,k)); continue
        Dec=[]
        for r in range(1,h):
            if r==aa%h or r==bb%h: continue
            if Fraction(z[r])+tau < (q+1)*h:
                Dec.append(r)
        D=len(Dec)
        # level in S: floor((g z[r]+rho)/(g h)) = floor((z[r]+tau)/h)
        E=sum(q - ((Fraction(z[r])+tau)//h) for r in Dec)
        if D!=a['D'] or E!=q*a['D']-a['J']:
            bad.append(('mismatch',m,k,D,a['D'],E,q*a['D']-a['J']))
        # floor reduction tau -> n=floor(tau)
        n0=tau.numerator//tau.denominator
        z2=z
        Dec2=[r for r in range(1,h) if r!=aa%h and r!=bb%h and z[r]+n0 < (q+1)*h]
        E2=sum(q - ((z[r]+n0)//h) for r in Dec2)
        if len(Dec2)!=D or E2!=E:
            bad.append(('floor reduction',m,k))
print('n=3 box semigroups checked',cnt,'bad',len(bad),bad[:5])

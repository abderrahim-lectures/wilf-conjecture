import random, heapq, math, sys
from core import stats

def apery(gens):
    m=min(gens); INF=10**18
    d=[INF]*m; d[0]=0; pq=[(0,0)]
    while pq:
        du,r=heapq.heappop(pq)
        if du!=d[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=du+g
            if nd<d[nr]: d[nr]=nd; heapq.heappush(pq,(nd,nr))
    return m,d

random.seed(12345)
cnt=0; bad=0; worst=None; badW=0
for trial in range(2000):
    m=random.randint(6,60)
    e=random.randint(4,min(m-1,12))
    # enforce e>m/2 sometimes
    if random.random()<0.7: e=max(4, (m+1)//2 + random.randint(0,min(4,m-1-(m+1)//2)))
    e=min(e,m-1)
    gens=[m]
    tries=0
    while len(gens)<e and tries<100:
        tries+=1
        g=random.choice([m+random.randint(1,3*m), random.randint(m+1,5*m)])
        if math.gcd(g,m)==1 or True:
            # check not duplicate and gcd overall 1 later
            if g not in gens: gens.append(g)
    g0=0
    for x in gens: g0=math.gcd(g0,x)
    if g0!=1: continue
    m2,w=apery(gens)
    if m2!=m: continue
    k=[0]+[(w[r]-r)//m for r in range(1,m)]
    st=stats(k)
    if st is None: continue
    if st['e']>=m: continue
    u=sum(1 for r in range(1,m) if k[r]==1)
    if u>st['s']:
        cnt+=1
        G=st['g']; ell=st['ell']; e_=st['e']; W=st['W']
        Hm=e_+1+2*W-(e_-1)*ell
        if 2*G > (e_-1)*(ell+1):
            bad+=1
            if worst is None or Hm<worst[0]: worst=(Hm,m,k,e_,st['s'],u,G,ell,W)
            print('VIOL',m,e_,st['s'],u,G,ell,W,Hm)
        if W<0: badW+=1
print('u>s cases',cnt,'bad',bad,'Wneg',badW,'worst',worst)

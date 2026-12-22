#!/usr/bin/env python3
import random, heapq, math

def apery(m, gens):
    INF=10**18
    dist=[INF]*m; dist[0]=0
    h=[(0,0)]
    # use all gens (including m irrelevant)
    gs=[g for g in gens if g % m != 0]
    while h:
        d,r=heapq.heappop(h)
        if d!=dist[r]: continue
        for g in gs:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(h,(nd,nr))
    if any(x>=INF for x in dist): return None
    return dist

def row_from_gens(m, gens):
    dist=apery(m, gens)
    if dist is None: return None
    c=max(dist)-m+1
    q=(c+m-1)//m
    if q!=5: return None
    rho=q*m-c
    def inS(n): return n>=0 and dist[n%m]<=n
    # minimal generators up to c+m
    P=[]
    for n in range(1,c+m+1):
        if not inS(n): continue
        if all(not inS(a) or not inS(n-a) for a in range(1,n)):
            P.append(n)
    def level(v): return (v+rho)//m
    alpha=[0]*(q+1)
    for v in dist:
        j=level(v)
        if 0<=j<=q: alpha[j]+=1
    pj=[0]*(q+1)
    for v in P:
        j=level(v)
        if 0<=j<=q: pj[j]+=1
    aq=alpha[q]-pj[q]
    a=tuple(alpha[1:q]); p2=tuple(pj[2:q])
    n=sum(pj[1:q]); e=n+pj[q]
    L=sum((q-i)*alpha[i] for i in range(0,q))
    D=sum(a[i-1]-pj[i] for i in range(2,q))
    delta=sum((q-1-i)*alpha[i] for i in range(1,q-1))
    row=[L]+list(a)+list(p2)+[n,D,delta,aq,pj[q],m,e,rho,0,0]
    return row

if __name__=='__main__':
    random.seed(987654)
    rows=[]; seen=set(); attempts=0
    while len(rows)<25 and attempts<2000000:
        attempts+=1
        m=random.randint(40,140)
        k=random.randint(4,8)
        gens=[m]+[random.randint(m+1,5*m) for _ in range(k)]
        if math.gcd(*gens)!=1: continue
        row=row_from_gens(m,gens)
        if row is None: continue
        # optionally require q=5 only; keep all L
        key=tuple(row)
        if key in seen: continue
        # skip if m >= MAXM
        if m>=250: continue
        seen.add(key); rows.append(row)
    print('generated unique q5 rows',len(rows),'attempts',attempts)
    with open('research/topheavy-beyond-6/d5_q5_L36/cells/q5_L36/positive_large_m.txt','w') as f:
        for r in rows: f.write(' '.join(map(str,r))+'\n')

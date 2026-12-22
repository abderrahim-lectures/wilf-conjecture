import sys, itertools, time
from math import gcd, ceil, comb
from fractions import Fraction as F
from collections import defaultdict
import heapq
from q9base import cell_list
from model5 import build5

def apery(m, gens):
    INF=10**18; dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d>dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]: dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def semigroup_data(m, gens):
    gens=sorted(set(g for g in gens if g!=m))
    ap=apery(m,gens)
    c=max(ap)-m+1; q=ceil(c/m); rho=q*m-c
    if q!=9: return None
    reach=[False]*(c+1); reach[0]=True; allg=[m]+gens
    for i in range(c+1):
        if reach[i]:
            for g in allg:
                if i+g<=c: reach[i+g]=True
    P=[i for i in range(1,c) if reach[i] and not any(reach[i-g] for g in allg if 1<=g<i)]
    p=[0]*10
    for x in P: p[(x+rho)//m]+=1
    n=len(P)
    if n!=sum(p[:8]) or p[8]!=0: return None
    ap_set=set(ap)
    BB=sorted(set(P)-{m})
    exact={}
    def rec(start, r, total):
        if r>=2 and total in ap_set and total not in exact:
            exact[total]=r
        if r==9: return
        for idx in range(start, len(BB)):
            nt=total+BB[idx]
            if nt < c+m:
                rec(idx, r+1, nt)
    rec(0,0,0)
    beta=defaultdict(int)
    for val,r in exact.items():
        beta[(r,(val+rho)//m)]+=1
    return dict(m=m,c=c,q=q,rho=rho,p=p[1:8],n=n,P=P,beta=beta)

cache={}
def check(mdl, data):
    n=mdl['n']; rho=data['rho']
    N=mdl['N']; P=mdl['P']; Ridx=mdl['Ridx']; zoff=mdl['zoff']; soff=mdl['soff']
    beta=dict(data['beta'])
    val={Ridx:F(rho)}
    for k,(r,j) in enumerate(mdl['pairs']):
        b=beta.get((r,j),0); val[N+k]=F(b)
        val[zoff+k]=F(1 if b>0 else 0)
        val[soff+k]=F(1 if b==comb(n+r-2,r) else 0)
    bad=[]
    for ri,(d,ub) in enumerate(mdl['rows']):
        if any(k < N for k in d): continue
        lhs=sum(v*val.get(k,0) for k,v in d.items())
        if lhs > ub: bad.append((ri,lhs,ub,dict(d)))
    return bad

if __name__=='__main__':
    t0=time.time(); tested=0; bads=0
    cells=cell_list(q=9)
    for m in range(5,22):
        pool=list(range(m+1, 3*m+1))
        for gs in itertools.combinations(pool,2):
            if gcd(gcd(m,gs[0]),gs[1])!=1: continue
            data=semigroup_data(m,gs)
            if not data or data['n']<3: continue
            p=tuple(data['p'][:7])
            alpha=F(data['rho'],m)
            for lam,mu,op in cells:
                if (op and lam<alpha<mu) or ((not op) and alpha==lam):
                    key=(p,lam,mu,op)
                    if key not in cache: cache[key]=build5(p,lam,mu,op)
                    bad=check(cache[key],data)
                    tested+=1
                    if bad:
                        print('VIOL',m,gs,p,alpha,lam,mu,op,bad[:2]); bads+=1
                        if bads>15: raise SystemExit
        print('m',m,'tested',tested,'time %.1f'%(time.time()-t0),flush=True)
    print('DONE tested',tested,'bads',bads,'time %.1f'%(time.time()-t0))

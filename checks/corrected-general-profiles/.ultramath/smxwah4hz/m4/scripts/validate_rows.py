import sys, itertools
from math import gcd, ceil, comb
from fractions import Fraction as F
from collections import Counter, defaultdict
import heapq
from q9base import build_model, all_profiles, cell_list, Kfun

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
    reach=[False]*(c+1); reach[0]=True; allg=[m]+gens
    for i in range(c+1):
        if reach[i]:
            for g in allg:
                if i+g<=c: reach[i+g]=True
    P=[i for i in range(1,c) if reach[i] and not any(reach[i-g] for g in allg if 1<=g<i)]
    p=[0]*(q+1)
    for x in P: p[(x+rho)//m]+=1
    n=len(P); L=sum(reach[:c]); dq=m-p[q]
    W0=n*L-q*dq+rho
    ap_set=set(ap)
    # B elements (P cap L minus m)
    B=[x for x in P if x!=m]  # P includes below c; top primitives too? P list only <c; add top
    # find all primitive generators >= c up to c+m
    Pbig=[]
    for p0 in range(c, c+m):
        if not any(reach[p0-g] if 0<=p0-g<=c else False for g in allg if g<=p0):
            Pbig.append(p0)
    # exact length of Apéry elements wrt B (all primitives)
    BB=sorted(set(B+Pbig))
    # BFS in multiset degree over sums < c+m
    exact={}  # value -> min r
    # enumerate multisets up to r=q
    def rec(start, r, total, counts):
        if r>=2:
            if total in ap_set and total not in P and total not in exact:
                exact[total]=r
        if r==q: return
        for idx in range(start, len(BB)):
            nt=total+BB[idx]
            if nt < c+m:
                rec(idx, r+1, nt, counts)
    rec(0,0,0,None)
    # beta_{j,r}
    beta=defaultdict(int)
    for val,r in exact.items():
        j=(val+rho)//m
        beta[(r,j)]+=1
    # x_{tau,j}: for each multiset type (tuple of levels counts) count multisets of B with that level profile whose sum is Apéry exact length r at level j
    # Map value -> its multiset's type level-count
    # enumerate all multisets and if sum in exact with matching r
    tau_counts=defaultdict(int)
    # need unique multiset per Apéry element? exact counts elements not multisets. Different multisets may same sum; count each Apéry value once per representing type? In LP type capacity counts multisets; x counts distinct sums of type tau. For validation of rows, use beta aggregated and check rows in beta form (model4 rows are in beta,z,s variables).
    return dict(m=m,c=c,q=q,rho=rho,p=p[1:q],n=n,L=L,dq=dq,W0=W0,Phi=n*n-comb(n+q-2,q-1),
                P=P,Pbig=Pbig,ap=ap,beta=beta,exact=exact,BB=BB)

def check_row_model(mdl, data):
    """Check all rows in model4 on actual beta (with z,s set from saturation/violations)."""
    n=mdl['n']; rho=data['rho']; m=data['m']; lam=mdl['lam']; mu=mdl['mu']
    # determine cell containing alpha=rho/m
    # construct variable values: x? model4 rows are in x? base rows are x; extra rows beta.
    # We'll just check extra rows (those with beta vars indices >= N)
    N=mdl['N']; P=mdl['P']; Ridx=mdl['Ridx']; zoff=mdl['zoff']; soff=mdl['soff']
    beta=dict(data['beta'])
    # z: 1 if beta>0 else 0 ; s_level: 1 if beta==B_r else 0
    val={}
    val[Ridx]=F(rho)
    for k,(r,j) in enumerate(mdl['pairs']):
        b=beta.get((r,j),0)
        val[N+k]=F(b)
        val[zoff+k]=F(1 if b>0 else 0)
        Br=comb(n+r-2,r)
        val[soff+k]=F(1 if b==Br else 0)
    # x vars: unknown; base rows not checked here
    bad=[]
    for ri,(d,ub) in enumerate(mdl['rows']):
        # skip rows involving x vars (indices < N) except R constraints that also involve x (D)
        if any(k < N for k in d): continue
        lhs=sum(v*val.get(k,0) for k,v in d.items())
        if lhs > ub:
            bad.append((ri,lhs,ub,dict(list(d.items())[:8])))
    return bad

if __name__=='__main__':
    # enumerate q=9 semigroups for m small with 2 or 3 generators
    tested=0; bads=0
    for m in range(5,30):
        gens_pool=list(range(m+1, 4*m))
        for k in (2,3):
            for gs in itertools.combinations(gens_pool,k):
                if gcd(gcd(m,gs[0]),gs[1] if k>1 else 1)!=1: continue
                if k==2 and gcd(m,gs[0])!=1: continue
                data=semigroup_data(m,list(gs))
                if data['q']!=9: continue
                p=tuple(data['p']+[0]*7)[:7]
                if sum(p)!=data['n']: continue
                # find cell: Farey b<=8
                if data['n']<3: continue
                alpha=F(data['rho'],m)
                cells=cell_list(q=9)
                sel=[]
                for lam,mu,op in cells:
                    if op:
                        if lam < alpha < mu: sel.append((lam,mu,True))
                    else:
                        if alpha==lam: sel.append((lam,mu,False))
                for lam,mu,op in sel:
                    mdl=build_model(p,lam,mu,op,with_C=False)
                    # need model4 with same p/lam/mu
                    from model5 import build5
                    m4=build5(p,lam,mu,op)
                    bad=check_row_model(m4,data)
                    tested+=1
                    if bad:
                        print('VIOL',m,gs,p,alpha,lam,mu,op,bad[:3])
                        bads+=1
                        if bads>10: raise SystemExit
    print('tested',tested,'bads',bads)

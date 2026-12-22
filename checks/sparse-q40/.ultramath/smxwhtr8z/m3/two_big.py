from collections import Counter
from functools import lru_cache
from math import comb

def feas(a,b,c,q,selfpair=False):
    # generic when all values <= q-2; eta must be in {-1,0,1} (feasible with some delta bits)
    eta=a+b-c-q
    if eta not in (-1,0,1): return False
    def deltas(d): return (0,) if d==q-1 else (0,1)
    for da in deltas(a):
        dbs=(da,) if (selfpair and da in deltas(b)) else (() if selfpair else deltas(b))
        for db in dbs:
            for dc in deltas(c):
                for eps in (0,1):
                    if eta != eps+dc-da-db: continue
                    if eps==0 and da+db>=1 and dc!=1: continue
                    if eps==1 and not(da==1 and db==1) and dc!=0: continue
                    return True
    return False

def maxflow(n, edges, s, t):
    from collections import deque
    g=[[] for _ in range(n)]
    def add(u,v,c):
        g[u].append([v,c,len(g[v])]); g[v].append([u,0,len(g[u])-1])
    for u,v,c in edges: add(u,v,c)
    flow=0
    while True:
        lev=[-1]*n; lev[s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for v,c,r in g[u]:
                if c>0 and lev[v]<0: lev[v]=lev[u]+1; q.append(v)
        if lev[t]<0: break
        it=[0]*n
        def dfs(u,f):
            if u==t: return f
            while it[u]<len(g[u]):
                e=g[u][it[u]]; v,c,r=e
                if c>0 and lev[v]==lev[u]+1:
                    d=dfs(v,min(f,c))
                    if d>0: e[1]-=d; g[v][r][1]+=d; return d
                it[u]+=1
            return 0
        while True:
            f=dfs(s,10**9)
            if f==0: break
            flow+=f
    return flow

@lru_cache(None)
def match_bound_tuple(p,q,m):
    # p sorted tuple of parts, all values generic (<=q-1)
    h=len(p)
    if h>m-2: return -1
    z=m-1-h
    cnt=Counter(p); vals=sorted(cnt)
    pgroups=[]
    for ai,a in enumerate(vals):
        na=cnt[a]
        pgroups.append((a,a,True,na))
        if na>=2: pgroups.append((a,a,False,na*(na-1)//2))
        for b in vals[ai+1:]:
            pgroups.append((a,b,False,na*cnt[b]))
    info=[]
    for a,b,sp,cap in pgroups:
        pos=tuple(c for c in vals if feas(a,b,c,q,sp))
        zer=feas(a,b,0,q,sp)
        info.append((cap,pos,zer))
    tgroups=list(vals); caps=[cnt[c] for c in tgroups]
    if z>0: tgroups.append(0); caps.append(z)
    P=len(info); T=len(tgroups); S=0; base=1+P; sink=1+P+T
    edges=[]
    for i,(cap,pos,zer) in enumerate(info):
        edges.append((S,1+i,cap))
        ps=set(pos)
        for j,c in enumerate(tgroups):
            ok=zer if c==0 else (c in ps)
            if ok: edges.append((1+i,base+j,cap))
    for j,cap in enumerate(caps): edges.append((base+j,sink,cap))
    return maxflow(sink+1,edges,S,sink)

def gen_parts(n,maxp):
    if n==0:
        yield ()
        return
    for x in range(min(n,maxp),0,-1):
        for rest in gen_parts(n-x,x):
            yield (x,)+rest

def check(q,m,A,a2range,smax):
    a1=q-A
    fails=[]
    for a2 in a2range:
        remmax=2*q-1-a1-a2
        if remmax<0: continue
        for small in gen_parts(remmax,min(a2,remmax)):
            # small is any partition of sum <= remmax with parts <= a2: need generate all sums <= remmax
            pass
    return fails

def all_partitions_upto(N,maxp):
    # all partitions with sum <= N and parts <= maxp, including empty
    res=[()]
    def rec(rem, maxp_cur, cur):
        if cur: yield tuple(cur)
        for x in range(min(rem,maxp_cur),0,-1):
            cur.append(x)
            yield from rec(rem-x, x, cur)
            cur.pop()
    return list(rec(N,maxp,[]))

def run(qlist, Amax=5, mmax=26, mmin=20):
    bad=[]
    for q in qlist:
        for A in range(2,Amax+1):
            a1=q-A
            lo=max(1,q-2*A-2)
            for a2 in range(lo,a1+1):
                remmax=2*q-1-a1-a2
                if remmax<0: continue
                for small in all_partitions_upto(remmax,a2):
                    p=tuple(sorted((a1,a2)+small,reverse=True))
                    h=len(p)
                    for m in range(mmin,mmax+1):
                        if h>m-2: continue
                        D=sum(p)
                        floor=(m*D)//(q+D)
                        M=match_bound_tuple(p,q,m)
                        if M>floor:
                            bad.append((q,A,a2,m,D,floor,M,p))
    return bad

if __name__=='__main__':
    import sys,time
    q0=int(sys.argv[1]); q1=int(sys.argv[2]); Amax=int(sys.argv[3]) if len(sys.argv)>3 else 5
    t=time.time()
    bad=run(range(q0,q1+1),Amax)
    print('elapsed',time.time()-t,'num bad',len(bad))
    for x in bad[:40]: print(x)

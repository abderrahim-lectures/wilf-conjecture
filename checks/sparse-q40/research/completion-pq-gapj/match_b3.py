#!/usr/bin/env python3
"""Exact B3 and bipartite matching bound B_match for a deficit partition.
All arithmetic is Python int; max flow via Dinic on a tiny graph."""
from collections import Counter, deque

def partitions(n, mx=None):
    if n == 0:
        yield (); return
    if mx is None or mx > n: mx = n
    for x in range(mx, 0, -1):
        for rest in partitions(n - x, min(x, n - x)):
            yield (x,) + rest

def adm(a, b, c, q):
    s0 = a + b - q
    if c == 0:
        if s0 not in (-1, 0, 1): return False
        return not (s0 == -1 and (a > q-2 or b > q-2))
    if c not in (s0-1, s0, s0+1) or c < 0: return False
    if c == s0+1 and (a > q-2 or b > q-2): return False
    return True

class Dinic:
    def __init__(self, n):
        self.n=n; self.g=[[] for _ in range(n)]
    def add(self,u,v,c):
        self.g[u].append([v,c,len(self.g[v])])
        self.g[v].append([u,0,len(self.g[u])-1])
    def flow(self,s,t):
        ans=0
        while True:
            lv=[-1]*self.n; lv[s]=0; dq=deque([s])
            while dq:
                u=dq.popleft()
                for v,c,r in self.g[u]:
                    if c>0 and lv[v]<0:
                        lv[v]=lv[u]+1; dq.append(v)
            if lv[t]<0: return ans
            it=[0]*self.n
            def dfs(u,f):
                if u==t: return f
                while it[u]<len(self.g[u]):
                    e=self.g[u][it[u]]; v,c,r=e
                    if c>0 and lv[v]==lv[u]+1:
                        d=dfs(v,min(f,c))
                        if d:
                            e[1]-=d; self.g[v][r][1]+=d; return d
                    it[u]+=1
                return 0
            while True:
                f=dfs(s,10**9)
                if not f: break
                ans+=f

def b_counts_and_match(lam, q, m):
    """Returns (Ppos, Pany, Bmatch, h)."""
    mult = Counter(lam); vals = sorted(mult)
    h = len(lam); z = m - 1 - h
    pairs = []
    for i,a in enumerate(vals):
        na = mult[a]
        pairs.append((a,a,na))
        if na >= 2: pairs.append((a,a,na*(na-1)//2))
        for b in vals[i+1:]:
            pairs.append((a,b,na*mult[b]))
    Ppos = Pany = 0
    targets = vals + [0]
    for a,b,mlt in pairs:
        pos = any(adm(a,b,c,q) for c in vals)
        zer = adm(a,b,0,q)
        if pos: Ppos += mlt
        if pos or zer: Pany += mlt
    # max flow
    S=0; T=1+len(pairs)+len(targets)
    din=Dinic(T+1)
    for i,(a,b,mlt) in enumerate(pairs):
        node=1+i; din.add(S,node,mlt)
        for j,c in enumerate(targets):
            if adm(a,b,c,q):
                din.add(node,1+len(pairs)+j,mlt)
    for j,c in enumerate(targets):
        cap = z if c==0 else mult[c]
        din.add(1+len(pairs)+j,T,cap)
    Bm=din.flow(S,T)
    return Ppos,Pany,Bm,h

if __name__ == '__main__':
    # quick test
    for q,m,lam in [(17,20,(15,2,2,2,2,2,2,2,2,2,2,1,1,1,1))]:
        print(q,m,lam,b_counts_and_match(lam,q,m))

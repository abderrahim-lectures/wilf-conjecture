#!/usr/bin/env python3
"""Independent exhaustive partition scan of the p_q=1 necessary conditions
(Theorem 3.5.3 of results/counterexample-construction-2.md), listing *all*
formal hits at a fixed (q,Delta) instead of stopping at the first.

Exact integer arithmetic only.
"""
from collections import Counter, deque
from functools import lru_cache
import sys

class Dinic:
    def __init__(self,n):
        self.n=n; self.g=[[] for _ in range(n)]
    def add(self,u,v,c):
        self.g[u].append([v,c,len(self.g[v])])
        self.g[v].append([u,0,len(self.g[u])-1])
    def flow(self,s,t):
        ans=0; n=self.n
        while True:
            lv=[-1]*n; lv[s]=0; q=deque([s])
            while q:
                u=q.popleft()
                for v,c,r in self.g[u]:
                    if c>0 and lv[v]<0:
                        lv[v]=lv[u]+1; q.append(v)
            if lv[t]<0: return ans
            it=[0]*n
            def dfs(u,f):
                if u==t: return f
                while it[u]<len(self.g[u]):
                    e=self.g[u][it[u]]; v,c,r=e
                    if c>0 and lv[v]==lv[u]+1:
                        d=dfs(v, min(f,c))
                        if d:
                            e[1]-=d; self.g[v][r][1]+=d; return d
                    it[u]+=1
                return 0
            while True:
                f=dfs(s,10**18)
                if not f: break
                ans+=f

def admissible(a,b,c,Q):
    s0=a+b-Q
    if c==0:
        if s0 not in (-1,0,1): return False
        return not (s0==-1 and (a>Q-2 or b>Q-2))
    if c<0 or c not in (s0-1,s0,s0+1): return False
    if c==s0+1 and (a>Q-2 or b>Q-2): return False
    return True

def maxflow_caps(pairs, poscaps, zerocap, Q):
    targets=[c for c,cap in poscaps if cap>0]
    caps=[cap for c,cap in poscaps if cap>0]
    if zerocap>0:
        targets.append(0); caps.append(zerocap)
    S=0; T=1+len(pairs)+len(targets)
    din=Dinic(T+1)
    for i,(a,b,mult) in enumerate(pairs):
        din.add(S,1+i,mult)
        for j,c in enumerate(targets):
            if admissible(a,b,c,Q):
                din.add(1+i,1+len(pairs)+j,mult)
    for j,cap in enumerate(caps):
        din.add(1+len(pairs)+j,T,cap)
    return din.flow(S,T)

def partition_hits(Q, Delta, verbose=False):
    d0=Q//2-1
    multv=Counter()
    hits=[]
    part_count=0
    def rec(rem, maxpart, h):
        nonlocal part_count
        if h>Delta-d0: return
        if rem==0:
            if h<4 or h>Delta-d0: return
            part_count+=1
            vals=sorted(multv.items())
            pairs=[]
            for i,(a,na) in enumerate(vals):
                pairs.append((a,a,na))
                if na>=2:
                    pairs.append((a,a,na*(na-1)//2))
                for b,nb in vals[i+1:]:
                    pairs.append((a,b,na*nb))
            poscaps=[(c,mult) for c,mult in vals if c<=Q-2]
            # diagnostic pair counts
            Ppos=0; Pany=0
            post=[c for c,_ in poscaps]
            for a,b,mult in pairs:
                pos=any(admissible(a,b,c,Q) for c in post)
                zer=admissible(a,b,0,Q)
                if pos: Ppos+=mult
                if pos or zer: Pany+=mult
            B0=maxflow_caps(pairs,poscaps,0,Q)
            Binf=maxflow_caps(pairs,poscaps,Pany+1,Q)
            nmin=max(5, multv[Q-1]+1)
            if nmin>h+1: return
            ell=Q+Delta
            for n in range(nmin,h+2):
                if B0 < h+1-n: continue
                amax=Binf - h - 1 + n
                if amax<1: continue
                e=n+1
                for alpha in range(1,amax+1):
                    m=h+alpha+2
                    if m<20 or 3*e>=m: continue
                    # 3e<m strict
                    if 3*e>=m: continue
                    A=Q*m - e*ell
                    B=(Q-1)*m - (e+alpha)*(ell-h-1)
                    lo=max(0,B); hi=min(A-1,m-2)
                    delta=Delta-h
                    if lo<=hi and delta>=d0:
                        hits.append(dict(q=Q,Delta=Delta,lam=dict(sorted(multv.items())),
                                         h=h,n=n,alpha_q=alpha,m=m,e=e,D=m-e,
                                         B0=B0,Binf=Binf,Ppos=Ppos,Pany=Pany,
                                         A=A,B=B,rho=(lo,hi),
                                         prof_p1=multv.get(1,0)+1))
        else:
            mx=min(rem,maxpart)
            for v in range(mx,0,-1):
                if h+1>Delta-d0: break
                multv[v]+=1
                rec(rem-v,v,h+1)
                multv[v]-=1
                if multv[v]==0: del multv[v]
    rec(Delta,Q-1,0)
    return part_count,hits

if __name__=='__main__':
    Q=int(sys.argv[1]); D=int(sys.argv[2])
    cnt,hits=partition_hits(Q,D)
    print(f"q={Q} Delta={D} partitions_checked={cnt} hits={len(hits)}")
    for h in hits:
        print(h)

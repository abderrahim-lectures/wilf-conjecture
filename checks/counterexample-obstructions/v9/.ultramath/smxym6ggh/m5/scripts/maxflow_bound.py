from collections import Counter, deque

def admissible(q, a, b, c):
    if c < 0 or c > q - 1: return False
    s0 = a + b - q
    if c not in (s0-1, s0, s0+1): return False
    if c == s0+1 and (a == q-1 or b == q-1): return False
    return True

class Dinic:
    def __init__(self,n):
        self.n=n; self.g=[[] for _ in range(n)]
    def add(self,u,v,c):
        self.g[u].append([v,c,len(self.g[v])])
        self.g[v].append([u,0,len(self.g[u])-1])
    def flow(self,s,t):
        ans=0; n=self.n
        while True:
            lv=[-1]*n; lv[s]=0; dq=deque([s])
            while dq:
                u=dq.popleft()
                for v,c,r in self.g[u]:
                    if c>0 and lv[v]<0:
                        lv[v]=lv[u]+1; dq.append(v)
            if lv[t]<0: return ans
            it=[0]*n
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
                f=dfs(s,10**18)
                if not f: break
                ans+=f

def match_bound(lam, q, m):
    mult=Counter(lam); supp=sorted(mult)
    # pair types with occurrence multiplicity
    pairs=[]
    for i,a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a]*(mult[a]+1)//2 if a==b else mult[a]*mult[b]
            pairs.append((a,b,occ))
    poscaps=[(c,mult[c]) for c in supp]
    zerocap = m-1-len(lam)
    targets=[c for c,_ in poscaps]
    caps=[cap for _,cap in poscaps]
    if zerocap>0:
        targets.append(0); caps.append(zerocap)
    S=0; T=1+len(pairs)+len(targets)
    din=Dinic(T+1)
    for i,(a,b,occ) in enumerate(pairs):
        din.add(S,1+i,occ)
        for j,c in enumerate(targets):
            if admissible(q,a,b,c):
                din.add(1+i,1+len(pairs)+j,occ)
    for j,cap in enumerate(caps):
        din.add(1+len(pairs)+j,T,cap)
    flow=din.flow(S,T)
    # details
    detail=[]
    for a,b,occ in pairs:
        targs=[c for c in targets if admissible(q,a,b,c)]
        detail.append((a,b,occ,targs))
    return flow, detail

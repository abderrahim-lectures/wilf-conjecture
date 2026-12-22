import heapq
from collections import Counter,defaultdict

def apery(m,gens,c):
 INF=10**18
 dist=[INF]*m; dist[0]=0; pq=[(0,0)]
 gs=sorted(set(g for g in gens if g%m))
 while pq:
  d,u=heapq.heappop(pq)
  if d!=dist[u]: continue
  for g in gs:
   v=(u+g)%m; nd=d+g
   if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
 return [min(dist[i], c+((i-c)%m)) for i in range(m)]

def analyze(m,gens,c,label):
 X=apery(m,gens,c)
 def inS(x): return x>=0 and x>=X[x%m]
 q=(c+m-1)//m; rho=q*m-c; Lset=[x for x in range(c) if inS(x)]
 Spos=set(Lset); Spos.discard(0); Spos|=set(range(c,c+m))
 def prim(x): return not any((x-y) in Spos for y in Spos if 0<y<=x//2)
 P=[x for x in Lset if x>0 and prim(x)]
 p=[0]*(q+1)
 for x in P: p[(x+rho)//m]+=1
 pq=sum(1 for x in range(c,c+m) if prim(x)); p[q]=pq
 alpha=Counter((x+rho)//m for x in X)
 # exact beta by minimal length in B=P\{m}
 B=[x for x in P if x!=m]
 # BFS sums min length per residue value? compute minimal number of B summands for each x in X
 INF=99
 dist_len=[INF]*m; dist_len[0]=0; val=[10**18]*m; val[0]=0
 # Dijkstra by value, track min length among min value sums
 pq=[(0,0,0)]
 best_val=[10**18]*m; best_len=[INF]*m; best_val[0]=0; best_len[0]=0
 while pq:
  d,u,l=heapq.heappop(pq)
  if d!=best_val[u] or l!=best_len[u]: continue
  for b in B:
   v=(u+b)%m; nd=d+b; nl=l+1
   if nd<best_val[v] or (nd==best_val[v] and nl<best_len[v]):
    best_val[v]=nd; best_len[v]=nl; heapq.heappush(pq,(nd,v,nl))
 # top fill values not reachable below max? X=min(best_val, top). For those top fill len=1? primitive top
 beta=defaultdict(int)
 for i in range(m):
  if i==0: continue
  x=X[i]
  if x==best_val[i]:
   r=best_len[i]
   if r>=2: beta[((x+rho)//m,r)]+=1
  else:
   # top-fill primitive
   pass
 print(label,'m',m,'c',c,'q',q,'rho',rho,'p',p[1:],'n',sum(p[1:q]),'alpha',[alpha[j] for j in range(q+1)],'pq',pq)
 print('  beta',dict(sorted(beta.items())))
 print('  X',X)

analyze(14,[36,37],98,'q7b2')
analyze(26,[66,69],182,'q7b2m26')
analyze(98,[246,249,261],686,'q7b3')
analyze(80,[215,216],800,'q10')
analyze(36,[85,86],396,'q11')
analyze(41,[103,106],492,'q12')
analyze(44,[106,107],600,'q14')

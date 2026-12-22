import random
from math import comb
def Phi6(n): return -comb(n,3)-comb(n+2,4)-comb(n+3,5)

def eval_two(m,rho,q,gens):
    c=q*m-rho; limit=c+m
    best={0:0}
    L=len(gens)
    def dfs(start,total):
        for i in range(start,L):
            nt=total+gens[i]
            if nt>=limit: continue
            r=nt%m
            if r not in best or nt<best[r]: best[r]=nt
            dfs(i,nt)
    dfs(0,0)
    alpha=[0]*(q+1); alpha[0]=1
    for r,w in best.items():
        if w==0: continue
        j=(w+rho)//m
        if j<q: alpha[j]+=1
        elif j==q: alpha[q]+=1
        else: return None
    def inS(x):
        if x<0: return False
        if x%m==0: return True
        rr=x%m
        return rr in best and x>=best[rr] or x>=c
    P=[m]
    for g in gens:
        dec=False
        for s in range(m,g):
            if inS(s) and inS(g-s): dec=True;break
        if not dec and inS(g): P.append(g)
    PcapL=[p for p in P if p<c]
    prof=[0]*(q-1)
    for p in PcapL:
        j=(p+rho)//m
        if 1<=j<q: prof[j-1]+=1
    n=len(PcapL); dq=sum(alpha)
    Lsize=sum((q-j)*alpha[j] for j in range(q))
    W0=n*Lsize-q*dq+rho
    return dict(W0=W0,gap=W0-Phi6(n),n=n,prof=tuple(prof),alpha=alpha,L=Lsize,dq=dq)

if __name__=='__main__':
 random.seed(7)
 for prof_target in [(1,2,0,0,0),(2,1,0,0,0),(1,3,0,0,0),(2,2,0,0,0)]:
  best=(10**9,None); cnt=0
  for trial in range(100000):
    m=random.randint(10,200)
    if prof_target[1]==2 and prof_target[0]==1: rho=random.randint((m+3)//4,(m-1)//3)
    else: rho=random.randint(0,max(0,m//6))
    gens=[]
    for l,num in enumerate(prof_target,start=1):
        num -= (1 if l==1 else 0)
        for _ in range(num):
            lo=max(m,l*m-rho); hi=(l+1)*m-rho
            z=random.random()
            if z<.33: x=lo+random.randrange(min(20,hi-lo))
            elif z<.66: x=lo+random.randrange(hi-lo)
            else: x=max(lo,min(hi-1,int((l+random.random())*m-rho)))
            gens.append(x)
    if len(set(gens))<len(gens): continue
    r=eval_two(m,rho,6,gens)
    if not r or r['n']!=sum(prof_target) or r['prof']!=prof_target: continue
    cnt+=1
    if r['gap']<best[0]:
      best=(r['gap'],(m,rho,gens,r)); print('best',prof_target,best,flush=True)
    if r['gap']<0:
      print('HIT',prof_target,m,rho,gens,r); raise SystemExit
  print('done',prof_target,cnt,best[0],best[1] if best[1] else None,flush=True)

from math import comb
# independent Dijkstra Apéry + definition-based check for S=<339,379,380> U [6502,inf)
import heapq
m=339; gens=[339,379,380]; c=6502
rho=20*m-c
assert rho==278
W=[None]*m; W[0]=0; pq=[(0,0)]
while pq:
    d,r=heapq.heappop(pq)
    if d!=W[r]: continue
    for g in gens[1:]:
        nr=(r+g)%m; nd=d+g
        if W[nr] is None or nd<W[nr]:
            W[nr]=nd; heapq.heappush(pq,(nd,nr))
assert all(w is not None for w in W)
def inH(x): return x>=0 and x>=W[x%m]
def inS(x): return x>=c or inH(x)
assert W[(c-1)%m] > c-1
P=[x for x in range(1,c) if inH(x) and not any(inS(y) and inS(x-y) for y in range(1,x))]
print("P below c:",P)
assert P==gens
n=len(P); q=-(-c//m); assert q==20
X=[min(W[r], c+((r-c)%m)) for r in range(m)]
def level(x): return (x+rho)//m
# decomposable in S: x = a+b nonzero
def decomposable(x): return any(inS(a) and inS(x-a) for a in range(1,x//2+1))
alpha=[0]*(q+1)
D=[]
for x in X:
    if x==0:
        alpha[0]+=1; continue
    j=level(x)
    if j<=q-1: alpha[j]+=1
    elif decomposable(x): alpha[q]+=1
    if decomposable(x): D.append(x)
dq=sum(alpha)
L=sum(inS(x) for x in range(c))
assert L==sum((q-j)*alpha[j] for j in range(q))
W0=n*L-q*dq+rho
Phi=-(comb(n,3))-sum(comb(n+t-2,t) for t in range(4,q))
W=(n+(m-dq))*L-c
print("m,c,q,rho,n",m,c,q,rho,n)
print("alpha",alpha,"d_q",dq,"|L|",L,"W0",W0,"Phi",Phi,"defect",W0-rho-Phi,"G",W0-Phi,"W",W)
assert W0-rho-Phi==-5 and W0>=Phi and W>0
print("INDEPENDENT (20,3) CHECK PASSED")

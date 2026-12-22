import random, sys

def evalB(m, rho, Delta):
    D=set(Delta)
    two=set(a+b for a in D for b in D)
    mset={m}|{m+d for d in D}
    Sig=two-mset
    a3=len(Sig)
    T=set()
    for d in D:
        for s in Sig:
            tau=d+s
            if m-rho<=tau<2*m-rho and tau not in two and tau not in mset:
                T.add(tau)
    a4=len(T)
    K=len(D)
    W0=rho+3*K*(K+1)+(K-3)*a3-4*a4
    return a3,a4,W0

random.seed(12345)
best={}
N=int(sys.argv[1]) if len(sys.argv)>1 else 20000
for it in range(N):
    m=random.randint(10,300)
    K=random.randint(2,min(20,m//4))
    lo=(m+1)//2
    if lo+K-1>=m: continue
    alpha=random.randint(lo, m-K)
    # choose K-1 from alpha+1..m-1, bias to spread
    Delta=tuple(sorted([alpha]+random.sample(range(alpha+1,m), K-1)))
    a=Delta[0]; b=Delta[-1]
    if 2*b < m+a: continue
    rho=random.randint(0, max(0, min(m-1, m-b-2)))
    a3,a4,W0=evalB(m,rho,Delta)
    if W0<0:
        print("NEG",m,rho,Delta,a3,a4,W0); break
    key=K
    if key not in best or W0<best[key][0]:
        best[key]=(W0,m,rho,Delta,a3,a4)
else:
    print("no negative in",N,"trials")
for k in sorted(best):
    W0,m,rho,Delta,a3,a4=best[k]
    print(f"K={k}: minW0={W0} m={m} rho={rho} a3={a3} a4={a4} K(K+1)={k*(k+1)} 4a4={4*a4} Delta={Delta if k<=6 else '...'}")

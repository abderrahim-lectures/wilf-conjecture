import collections,itertools,math,sys,time

def parse_wild():
    rows=[]
    for line in open('../m3/wild_d4_canon.txt'):
        t=line.split()
        if not t: continue
        m,D,nc,nV,vm,mm=map(int,t[:6])
        X=[tuple(map(int,x.split(','))) for x in t[6:]]
        rows.append((m,D,nc,nV,vm,X))
    return rows
rows=parse_wild()
# target power sums mod m
def targets(m,K):
    T=[]
    for k in range(1,K+1):
        T.append(sum(pow(r,k,m) for r in range(m))%m)
    return T
def moment_ok(X,m,a,K,T):
    # compute values
    vals=[sum(a[i]*u[i] for i in range(3))%m for u in X]
    for k in range(1,K+1):
        s=sum(pow(v,k,m) for v in vals)%m
        if s!=T[k-1]: return False
    return True

for K in [1,2,3,4]:
    killed=0; alive=0; examples=[]
    # sample all rows with m<=25 maybe
    t0=time.time()
    for m,D,nc,nV,vm,X in rows:
        if m>25: continue
        T=targets(m,K)
        found=False
        for a in itertools.product(range(m),repeat=3):
            if moment_ok(X,m,a,K,T): found=True; break
        if found: alive+=1; examples.append((m,X))
        else: killed+=1
    print('K',K,'m<=25 killed',killed,'alive',alive,'time',time.time()-t0)
    print(' alive ex',[(m,len(X)) for m,X in examples[:10]])

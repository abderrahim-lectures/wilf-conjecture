import random, math, sys
from functools import reduce
from ns import apery_from_generators
def fast_w0(w):
    m=len(w); maxw=max(w); c=maxw-m+1
    q=(c+m-1)//m; rho=q*m-c
    nz=[x for x in w if x>0]
    sums=set()
    # only need mark decomposable Ap elements: sums of two nz <=maxw
    nzs=set(nz)
    for i,x in enumerate(nz):
        for y in nz[i:]:
            s=x+y
            if s>maxw: break
            sums.add(s)
    P=set([m]) | (nzs-sums)
    n=sum(1 for x in P if x<c)
    # alpha levels: X=Ap elements including 0; alpha_j j<=q-1 count; alpha_q count nonP in level q
    # d_q = sum alpha = 1 + #{Ap nonzero in levels<=q-1} + #{Ap\P in level q}
    # but all Ap nonzero either P or decomposable? P includes m not in Ap; Ap decomposable are X\P.
    alpha=[0]*(q+1)
    alpha[0]=1
    for x in w:
        if x==0: continue
        j=(x+rho)//m
        if j<=q-1: alpha[j]+=1
        elif j==q and x not in P: alpha[q]+=1
    # |L|=sum_{i=0}^{q-1}(q-i)alpha_i
    nL=sum((q-i)*alpha[i] for i in range(q))
    dq=sum(alpha)
    W0=n*nL-q*dq+rho
    return q,rho,n,W0,c,P,nL,dq

if __name__=="__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    qtargets=set(int(x) for x in sys.argv[2].split(',')) if len(sys.argv)>2 else {6,7}
    best={}; cnt={}; ex={}
    for it in range(15000):
        m=random.randint(5,120)
        ngen=random.randint(1,min(8,m-1))
        gens={m}
        while len(gens)<ngen+1: gens.add(m+random.randint(1,6*m))
        if reduce(math.gcd,gens)!=1: gens.add(m+1)
        gens=sorted(gens)
        w=apery_from_generators(gens)
        q,rho,n,W0,c,P,nL,dq=fast_w0(w)
        if q not in qtargets: continue
        cnt[q]=cnt.get(q,0)+1
        if q not in best or W0<best[q]:
            best[q]=W0; ex[q]=(gens,m,c,rho,n,nL,dq)
    print("counts",cnt)
    print("best W0",best)
    for q in ex: print(q,ex[q])

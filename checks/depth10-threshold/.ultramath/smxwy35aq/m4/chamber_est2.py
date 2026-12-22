import random, math, sys

def obj_b2(q,u,lam,y1,y2):
    n=3; Lp=(u-1)*2
    total=n*(n-1)*(q-1)-n*Lp
    for r in range(2,q+1):
        # alpha copies of y1, r-alpha of y2 (alpha=0..r)
        base=r*u-(r-1)*lam
        for a in range(r+1):
            j=math.floor(base + a*y1+(r-a)*y2)
            if 2<=j<=q: total += 3*(q-j)-q
    return total

def sample_b2(q,u,N=20000):
    best=10**9; bestpt=None
    for _ in range(N):
        lam=random.random(); y1=random.random(); y2=random.random()
        v=obj_b2(q,u,lam,y1,y2)
        if v<best: best=v; bestpt=(lam,y1,y2)
    return best,bestpt

if __name__=='__main__':
    random.seed(1)
    for q in [10,11,12]:
        for u in range(2,q):
            best,pt=sample_b2(q,u,30000)
            print(f"q={q} u={u} sample_min={best} pt={tuple(round(x,4) for x in pt)}")

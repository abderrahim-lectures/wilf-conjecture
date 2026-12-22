import random, math

def bound_b2(q,u,lam,y1,y2):
    n=3; Lp=(u-1)*2
    const=n*(n-1)*(q-1)-n*Lp
    tot=0
    # c_j<0 iff 3(q-j)-q<0 -> j> 2q/3
    jmin=2
    for r in range(2,q+1):
        base=r*u-(r-1)*lam
        for a in range(r+1):
            j=math.floor(base+a*y1+(r-a)*y2)
            if 2<=j<=q and 3*(q-j)-q<0:
                tot += 3*(q-j)-q
    return const+tot

if __name__=='__main__':
    random.seed(2)
    for q in [10,11,12]:
        for u in range(2,q):
            best=10**9;pt=None
            for _ in range(20000):
                lam=random.random(); y1=random.random(); y2=random.random()
                v=bound_b2(q,u,lam,y1,y2)
                if v<best: best=v;pt=(lam,y1,y2)
            print(f"q={q} u={u} bound_sample_min={best} pt={tuple(round(x,3) for x in pt)}")

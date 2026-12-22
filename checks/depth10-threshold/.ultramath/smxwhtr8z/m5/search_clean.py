import sys, random
sys.path.insert(0,'.')
from clean_tools import clean_ok

def feasible_rhos(m, r, Delta):
    a,b=Delta[0],Delta[-1]
    L=0
    U=m-1
    for s in range(1,r+1):
        L=max(L,(s-1)*m - s*a)
        U=min(U,s*m - s*b -1)
    L=max(L,(r-1)*m - (r+1)*a)
    U=min(U,r*m - (r+1)*b -1)
    if L>U: return None
    return L,U

def scan(Delta, r, mmax=300, sample_all=True):
    found=[]
    for m in range(max(Delta)+2, mmax+1):
        fr=feasible_rhos(m,r,Delta)
        if fr is None: continue
        L,U=fr
        if L>U: continue
        rhos=[L,U] if U-L>5 else range(L,U+1)
        for rho in set(rhos):
            res=clean_ok(m,rho,Delta,r)
            if res: found.append(res)
    return found

if __name__=='__main__':
    random.seed(123)
    best=(9,None)
    cnt=0
    # structured families
    for r in range(2,7):
        for K in range(1,5):
            for d in range(1,5):
                # AP with step d and various starts
                for a in range(1,40):
                    D=tuple(a+d*i for i in range(K))
                    for res in scan(D,r,mmax=250):
                        cnt+=1
                        ratio=res['e']/res['m']
                        if ratio<best[0]: best=(ratio,res)
    print('structured cnt',cnt,'best e/m',best[0],best[1])
    # random D
    for it in range(300):
        r=random.randint(2,5)
        K=random.randint(1,5)
        a=random.randint(1,60)
        w=random.randint(max(1,K-1),30)
        D=tuple(sorted(random.sample(range(a,a+w+1),min(K,w+1))))
        if len(D)<1: continue
        for res in scan(D,r,mmax=300):
            cnt+=1
            ratio=res['e']/res['m']
            if ratio<best[0]: best=(ratio,res)
    print('total cnt',cnt,'best e/m',best[0],best[1])

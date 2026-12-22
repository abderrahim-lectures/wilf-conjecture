import random, sys
from search_profile41 import analyze

def search(mmax=120, trials=200000, lo_frac=0.5, hi_frac=1.0):
    best=None; cnt=0
    for tr in range(trials):
        m=random.randint(10,mmax)
        rmax=(m-1)//7
        if rmax<1: continue
        rho=random.randint(1,rmax)
        L=m-rho-1
        if L<2: continue
        lo=max(1,int(lo_frac*L)); hi=L
        t=[random.randint(lo,hi) for _ in range(3)]
        s=random.randint(lo,hi)
        res=analyze(m,rho,*t,s)
        if res is not None:
            cnt+=1
            if best is None or res['G']<best['G']:
                best=res; print('best',res,flush=True)
            if res['G']<0:
                print('COUNTEREXAMPLE',res,flush=True); return res
    print('done valid',cnt,'best',best)
    return best

if __name__=='__main__':
    search(int(sys.argv[1]) if len(sys.argv)>1 else 80, int(sys.argv[2]) if len(sys.argv)>2 else 30000, float(sys.argv[3]) if len(sys.argv)>3 else 0.5)

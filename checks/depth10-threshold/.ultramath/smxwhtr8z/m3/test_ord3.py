from ord3solve import dp_ord3
from functools import lru_cache

def gen_parts(n,maxp):
    if n==0:
        yield ()
        return
    for x in range(min(n,maxp),0,-1):
        for rest in gen_parts(n-x,x):
            yield (x,)+rest

def max_s_ord3(q,m,A,A2,small):
    # try both i=m/3 and 2m/3, all rho
    best=None; arg=None
    for i in [m//3, 2*(m//3)]:
        if (3*i)%m!=0 or i==0: continue
        for rho in range(0,m-1):
            v=dp_ord3(q,m,rho,i,q-A,q-A2,list(small))
            if v is not None and (best is None or v>best):
                best=v; arg=(i,rho)
    return best,arg

if __name__=='__main__':
    import sys,time
    m=int(sys.argv[1]) if len(sys.argv)>1 else 21
    qmax=int(sys.argv[2]) if len(sys.argv)>2 else 60
    t=time.time()
    worst=-999; worstinfo=None; bad=[]
    for q in range(26,qmax+1,2):
        for A in range(1,(q-4)//6+1):
            for A2 in range(A,2*A+3):
                rest_hi=A+A2-1
                if rest_hi<0: continue
                for small in gen_parts(rest_hi, max(1,A+A2)):
                    D=q-A+q-A2+sum(small)
                    if D>2*q-1: continue
                    floorv=(m*D)//(q+D)
                    ms,arg=max_s_ord3(q,m,A,A2,small)
                    if ms is not None:
                        margin=ms-floorv
                        if margin>worst: worst=margin; worstinfo=(q,A,A2,small,D,floorv,ms,arg)
                        if ms>floorv: bad.append((q,A,A2,small,D,floorv,ms,arg))
        print('q',q,'done worst',worst,worstinfo,'bad',len(bad),'t=%.1f'%(time.time()-t),flush=True)
    print('BAD',bad[:10])

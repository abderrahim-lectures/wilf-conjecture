from search_counter import inv_from_generators, Phi
import math

def candidates(q,t,m,rho):
    # d1 for r<=t, d2 for t<r<=s=q-2
    s=q-2
    # lower d2 at r=t+1: (t+1)*K + rho >= 2m
    Kmin=(2*m-rho + (t+1)-1)//(t+1)
    # upper d1 at r=t: t*(K+1)+rho <2m
    # K+1 <= (2m-rho-1)//t => K <= ... -1
    Kup=(2*m-rho-1)//t - 1
    # upper d2 at s: s*(K+1)+rho <3m
    Kup=min(Kup,(3*m-rho-1)//s - 1)
    # generator <m-rho: K+1 < m-rho
    Kup=min(Kup,m-rho-2)
    # lower d1 at r=2: 2*K+rho >= m (probably)
    # upper? max at t handled; min at2 lower
    Kmin=max(Kmin,(m-rho +1)//2) # 2K+rho>=m
    # lower d2 at s also automatic if t+1; upper d1 at2 automatic if u<K?
    # generator u>=0
    Kmin=max(Kmin,0)
    return range(Kmin,Kup+1)

if __name__=='__main__':
    q=30; t=14
    hits=[]; best=(10**9,None); cnt=0
    for m in range(29,500):
        for rho in range(0,m):
            for K in candidates(q,t,m,rho):
                cnt+=1
                us=[K,K+1]
                r=inv_from_generators(m,rho,q,us)
                if not r or r['n']!=3 or r['profile']!=(3,)+(0,)*(q-2): continue
                g=r['gap']
                if g<best[0]: best=(g,r); print('new best',g,m,rho,K,r['F'],r['top'],r['alpha'])
                if g<0:
                    print('HIT',r); raise SystemExit
    print('done cnt',cnt,'best',best[0],best[1])

import random, math, sys
from semigroup_tools import *
from math import comb

def rand_semigroup(maxm=80, maxgens=6):
    m=random.randint(2,maxm)
    # choose q 4..12 and rho
    q=random.randint(4,12)
    c=(q-1)*m+random.randint(1,m)  # (q-1)m < c <= qm
    # random n-1 generators in [m+1, c-1] with residues
    n=random.randint(1,maxgens)
    gens=[m]
    for _ in range(n-1):
        x=random.randint(m+1,c-1)
        gens.append(x)
    w=apery_truncated(gens,c)
    # check actual conductor is c: need c-1 not in S, i.e. c-1 < w[(c-1)%m]
    if c-1 >= w[(c-1)%m]:
        return None
    return compute_from_apery(w)

if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    N=int(sys.argv[2]) if len(sys.argv)>2 else 20000
    mins={}
    bad1=bad2=bad3=0; bad2ex=None; bad1ex=None
    for it in range(N):
        try:
            r=rand_semigroup()
        except Exception as e:
            continue
        if r is None: continue
        q=r['q']; n=r['n']
        if q<4: continue
        if n<1: continue
        if r['W0'] < -comb(n,2):
            bad1+=1
            if bad1ex is None: bad1ex=(q,n,r['W0'],r['prof'],r['m'],r['c'],r['rho'],r['Lsize'],r['dq'])
        if r['dq'] > r['Lsize']-n+1:
            bad2+=1
            if bad2ex is None: bad2ex=(q,n,r['Lsize'],r['dq'],r['prof'],r['m'],r['c'],r['rho'])
        if r['slack']<0:
            bad3+=1; print('TARGET VIOLATION',r)
        key=(q,n)
        if key not in mins or r['W0']<mins[key][0]:
            mins[key]=(r['W0'],r['slack'],r['prof'],r['m'],r['c'],r['rho'],r['Lsize'],r['dq'])
    print('N',N,'bad1(W0<-C(n,2))',bad1,bad1ex)
    print('bad2(dq>|L|-n+1)',bad2,bad2ex)
    print('bad3 target',bad3)
    for k in sorted(mins):
        if k[1]<=6:
            print(k,mins[k])

import itertools, random
from semigroup_tools import *
from rand_search import rand_semigroup
from math import comb

def delta_of(r):
    q=r['q']; n=r['n']; prof=r['prof']; Lp=sum((j+1-1)*prof[j] for j in range(len(prof)))  # j index 0 -> level1 coeff0
    # wait L_p=sum_{j=1}^{q-1}(j-1)p_j; prof[k]=p_{k+1}
    Lp=sum(k*prof[k] for k in range(len(prof)))
    return r['W0']-r['rho']-r['phi']+n*Lp, Lp

if __name__=='__main__':
    random.seed(11)
    badD=0; mins={}; ex=[]
    for it in range(200000):
        try: r=rand_semigroup(maxm=120,maxgens=6)
        except Exception: continue
        if r is None or r['q']<6: continue
        q=r['q']; n=r['n']; D,Lp=delta_of(r)
        key=(q,n)
        if key not in mins or D<mins[key][0]:
            mins[key]=(D,Lp,r['rho'],r['prof'],r['m'],r['c'],r['W0'],r['phi'])
        if D<0:
            badD+=1
            if len(ex)<10: ex.append((q,n,D,Lp,r['rho'],r['prof'],r['m'],r['c'],r['W0'],r['phi']))
            if D < -r['rho']:
                print('DELTA+rho<0!',q,n,D,r['rho'],r['prof'],r['m'],r['c'])
    print('badD (Delta<0)',badD,'examples',len(ex))
    for e in ex: print(e)
    print('min Delta by (q,n):')
    for k in sorted(mins):
        if k[1]<=7: print(k,mins[k])

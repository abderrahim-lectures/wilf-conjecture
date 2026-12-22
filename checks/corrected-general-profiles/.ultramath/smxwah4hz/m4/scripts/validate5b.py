import sys, itertools, time, random
from math import gcd
from fractions import Fraction as F
from collections import Counter
from data_sg import semigroup_data
from q9base import cell_list
from model5 import build5
from validate5 import check

cam=cell_list(q=9)
cache={}
def test_semigroup(m, gens):
    data=semigroup_data(m,gens)
    if not data or data['n']<3: return None
    p=tuple(data['p'][:7]); alpha=F(data['rho'],m)
    res=[]
    for lam,mu,op in cam:
        if (op and lam<alpha<mu) or ((not op) and alpha==lam):
            key=(p,lam,mu,op)
            if key not in cache: cache[key]=build5(p,lam,mu,op)
            bad=check(cache[key],data)
            res.append((lam,mu,op,bad))
    return p,alpha,res

if __name__=='__main__':
    random.seed(1)
    profcnt=Counter(); badlist=[]
    # random 3 and 4 generator semigroups
    trials=0
    for it in range(4000):
        m=random.randint(10,80)
        k=random.choice([2,3,4])
        gens=random.sample(range(m+1, 4*m), k)
        if gcd(gcd(m,gens[0]), gens[1])!=1: continue
        r=test_semigroup(m,gens)
        if r is None: continue
        p,alpha,res=r
        profcnt[p]+=1; trials+=1
        for lam,mu,op,bad in res:
            if bad:
                badlist.append((m,gens,p,alpha,lam,mu,op,bad[:2]))
                print('VIOL',badlist[-1]); 
                if len(badlist)>10: sys.exit()
    print('trials',trials,'profiles',len(profcnt))
    print(profcnt.most_common(15))
    print('bads',len(badlist))

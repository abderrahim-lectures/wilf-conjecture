from fractions import Fraction as F
from itertools import product
from math import comb

# multiset elements (a,b) with a+b<=q and a+b>=2
q=7
elems=[(a,b) for a in range(q+1) for b in range(q+1-a) if a+b>=2]
elems.sort(key=lambda x:(x[0]+x[1],x[0],x[1]))
idx={e:i for i,e in enumerate(elems)}
N=len(elems)
# submultiset relation: e <= f if coords <=
subs=[] # bitset of proper submultisets in elems (size>=2)
for a,b in elems:
    mask=0
    for c,d in elems:
        if (c,d)!=(a,b) and c<=a and d<=b:
            mask |= 1<<idx[(c,d)]
    subs.append(mask)

# enumerate all downsets (order ideals) of poset; generate by recursion over elements in topological order?
# A downset is set S s.t. if e in S then subs[e] subset S.
# enumerate via recursion include/exclude in order of increasing size? simple DFS over elements with feasibility
ideals=[]
def gen(i, mask):
    # process elements sorted by sum; when decide include e, need subs already decided (all have <= coords, sum<=, and if equal sum then equal; proper subs smaller sum) yes sorted by sum ensures subs index lower?
    if i==N:
        ideals.append(mask); return
    # exclude e: cannot include any future f that has e as sub? We'll just check include condition
    gen(i+1, mask)
    # include e allowed if all subs in mask
    if (subs[i] & mask)==subs[i]:
        gen(i+1, mask | (1<<i))
gen(0,0)
print('elems',N,'ideals',len(ideals))
# precompute ideal element lists
ideal_lists=[[i for i in range(N) if (m>>i)&1] for m in ideals]

def min_downset(weights):
    # min over ideals sum weights
    best=0  # empty ideal
    for lst in ideal_lists:
        s=0
        for i in lst: s+=weights[i]
        if s<best: best=s
    return best

# test rough uniform box coarse for u1,u2
def bound_box(u1,u2,al,ar,b1l,b1r,b2l,b2r):
    # compute weights lower bounds; handle consistency constraints: β_i >= -α etc already restricted? We'll assess feasible intersection later
    Lp=(u1-1)+(u2-1)
    K=55
    wts=[]
    for a,b in elems:
        # max linear form a*b1+b*b2+alpha over box
        mx=a*b1r+b*b2r+ar
        # floor max = floor(mx)
        fl=mx.numerator//mx.denominator
        tmax=a*u1+b*u2+fl
        # min form
        mn=a*b1l+b*b2l+al
        flmin=mn.numerator//mn.denominator
        tmin=a*u1+b*u2+flmin
        if tmin>q:
            # cannot be selected; set huge positive weight
            wts.append(F(10**6)); continue
        teff=min(tmax,q)
        wts.append(F(14-3*teff)+al)
    md=min_downset(wts)
    return F(K)+3*al-3*Lp+md

# quick test sample boxes partitions
def test_dyadic(maxdepth=6):
    # cover alpha in [0,1], beta1,beta2 in [-1,1] with grid boxes; but constraints beta in [-alpha,1-alpha), b>m restrict; we can first intersect via simple subdivision
    from collections import deque
    boxes=[(F(0),F(1),F(-1),F(1),F(-1),F(1),0)]
    bad=[]
    cnt=0
    while boxes:
        box=boxes.pop(); cnt+=1
        al,ar,b1l,b1r,b2l,b2r,d=box
        # skip impossible: need exists alpha,beta with beta_i in [-alpha,1-alpha) and b_i>m: u_i+beta_i>1
        # crude: beta range intersects [-1,1), etc; skip if box clearly infeasible
        if b1r < -ar or b1l >= 1-al or b2r < -ar or b2l >= 1-al: continue
        # For certificate use u1,u2? Need outer loop; placeholder
        yield box

if __name__=='__main__':
    for u1 in range(1,q):
      for u2 in range(u1,q):
        # test only a couple fixed boxes? just print bound at coarse full box
        pass

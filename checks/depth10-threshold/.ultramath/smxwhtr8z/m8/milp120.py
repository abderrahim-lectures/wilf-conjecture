import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

# vars x=(m,u,v); conditions linear A x <= b depending on r
# embed r as constant in b
def cond(name,r):
    if name=='A3': return [([0,2,0], -r-1)]
    if name=='B3': return [([0,1,1], -r-1)]
    if name=='C3': return [([0,0,2], -r-1)]
    if name=='A4': return [([0,-2,0], r), ([-1,2,0], -r-1)]
    if name=='B4': return [([0,-1,-1], r), ([-1,1,1], -r-1)]
    if name=='C4': return [([0,0,-2], r), ([-1,0,2], -r-1)]
    if name=='D3a': return [([1,3,0], -r-1)]
    if name=='D2ab': return [([1,2,1], -r-1)]
    if name=='Dab2': return [([1,1,2], -r-1)]
    if name=='D3b': return [([1,0,3], -r-1)]

names3=['A3','B3','C3']
names4=['A4','B4','C4','D3a','D2ab','Dab2','D3b']

def feas(r,names,extra_bounds=None):
    A=[];b=[]
    # m>=r+2, u,v>=-r, <=m-r-1
    base=[([-1,0,0], -(r+2)), ([0,-1,0],r), ([0,0,-1],r), ([-1,1,0],-r-1), ([-1,0,1],-r-1)]
    for c,rhs in base: A.append(c);b.append(rhs)
    for nm in names:
        for c,rhs in cond(nm,r): A.append(c);b.append(rhs)
    if extra_bounds:
        for c,rhs in extra_bounds: A.append(c);b.append(rhs)
    res=milp(c=np.array([0,0,0]), integrality=np.ones(3), bounds=Bounds([0,-10000,-10000],[100000]*3),
             constraints=LinearConstraint(np.array(A,float), np.array([-np.inf]*len(b)), np.array(b,float)),
             options={'time_limit':1})
    if res.success and res.x is not None:
        return tuple(int(round(z)) for z in res.x)
    return None

for r in range(0,8):
    found=[]
    # find feasible combinations with val>12+r; c3 count i 0..3, c4 count j such that i+4j>12+r
    for j in range(0,8):
      for i in range(0,4):
        if i+4*j<=12+r: continue
        # only need check exact j,i combos (could be more but subset works)
        for comb4 in itertools.combinations(names4,j):
            for comb3 in itertools.combinations(names3,i):
                x=feas(r,list(comb4)+list(comb3))
                if x:
                    found.append((i,j,comb3,comb4,x))
                    break
            if found and found[-1][1]==j: 
                # don't overbreak
                pass
    print('r=',r,'viol combos',len(found))
    for z in found[:20]: print(' ',z)
    if not found and r>=0:
        pass

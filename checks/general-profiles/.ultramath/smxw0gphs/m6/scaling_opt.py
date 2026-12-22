import random, math
from math import comb
def Phi6(n): return -comb(n,3)-comb(n+2,4)-comb(n+3,5)

def eval_profile(profile,R,offset_fracs):
    # profile p1..p5=0; generators levels list: p1-1 level1, p_j level j
    levels=[]
    for j,num in enumerate(profile,start=1):
        num -= (1 if j==1 else 0)
        levels += [j]*num
    # offsets normalized:
    # element in I_j is j*m-rho + w = j*m + (w-rho), w in [0,m)
    # For j=1 additionally element >=m means w>=rho, so normalize t=w/m in [R,1); for simplicity offset_fracs are w in [0,1), enforce >=R for level1? x=m-rho+w>=m => w>=R.
    # sum of composition counts c_j: actual = sum j*c_j*m + sum c_i(w_i-rho)
    # level=sum j*c_j + floor((sum c_i w_i - (r-1)*rho)/m) where r=sum c_i
    L=len(levels)
    # enumerate count vectors c up to total maybe 10
    alpha=[0]*7; alpha[0]=1
    # include m? alpha0=1; generators themselves compositions length1 levels j -> X levels? P_j generators included α_j for j≥2, α1 p1-1.
    # all nonzero count vectors with level<=6
    def rec(i,rem_counts,total_level,sumw,r):
        pass
    counts=[0]*L
    def dfs(i):
        if i==L:
            r=sum(counts)
            if r==0: return
            base=sum(counts[k]*levels[k] for k in range(L))
            # can prune rough >8
            if base>12: return
            val=(sum(counts[k]*offset_fracs[k] for k in range(L)) - (r-1)*R)
            import math
            lev=base+math.floor(val+1e-12)
            if 1<=lev<=6:
                # ensure actual sum positive and <limit yes level<=6
                alpha[lev]+=1
            return
        # bound counts by base<=? 10
        maxc=10
        for c in range(maxc+1):
            counts[i]=c
            if sum(counts[k]*levels[k] for k in range(i+1))>12:
                break
            dfs(i+1)
        counts[i]=0
    dfs(0)
    # alpha1 includes x? Composition length1 level1 gives α1; but X_1 contains P1 elements except m, yes α1=p1-1; our composition includes all generators and sums in α_j; for j=1, only level1 generators possible (sums min level? sum two positive S level≥2) okay.
    n=sum(profile)
    W0=sum((n*(6-j)-6)*alpha[j] for j in range(7))
    # Wait const formula includes alpha0 coefficient n*6-6? Earlier c_alpha[0]=n*(6-0)-6=6n-6. Our sum range includes j=0 with alpha0=1, good. For j=6 coeff -6.
    return W0,W0-Phi6(n),alpha

def opt_profile(profile,bounds_R,steps=100000):
    random.seed(2)
    L=sum(profile)-1
    best=(10**9,None)
    for _ in range(steps):
        R=random.uniform(*bounds_R)
        # sample w_i in [0,1), enforce level1 w>=R
        ws=[]
        ok=True
        levs=[]
        for j,num in enumerate(profile,start=1):
            k=num-(1 if j==1 else 0)
            levs += [j]*k
        for j in levs:
            lo=R if j==1 else 0.0
            ws.append(random.uniform(lo,1.0))
        val,gap,alpha=eval_profile(profile,R,ws)
        if gap<best[0]: best=(gap,(R,ws,val,alpha))
    return best

if __name__=='__main__':
 for prof,bnd in [((2,1,0,0,0),(0,1/6)),((1,2,0,0,0),(1/4,1/3)),((1,3,0,0,0),(1/4,1/3)),((2,2,0,0,0),(0,1/6)),((3,1,0,0,0),(0,1/6))]:
  b=opt_profile(prof,bnd,20000)
  print(prof,b[0],b[1])

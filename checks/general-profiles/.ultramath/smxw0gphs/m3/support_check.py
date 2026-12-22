from math import comb
from fractions import Fraction
from boolean_lemma import feas,index
from explore import Phi

def sat_levels(mask):
    # for each r=2..6, if lambda jumps 0->1 at some width w, then beta at j=r+w-1 = B_r
    out={}
    for r in range(2,7):
        W=7-r
        lams=[(mask>>index[(r,w)])&1 for w in range(1,W+1)]
        # monotone nondecreasing
        # jump 0->1 at first 1
        if 1 in lams:
            w=lams.index(1)+1
            # must remain1
            j=r+w-1
            out[r]=j
    return out

def compositions_fixed_sum(vec_counts, r):
    # yields tuples n_l for levels1..4 summing r, n_l>=0, n_l=0 if cnt=0
    cnt=vec_counts
    def rec(level,rem,cur):
        if level==4:
            if (cnt[3]>0 or rem==0):
                cur.append(rem); yield tuple(cur); cur.pop()
            return
        if cnt[level]==0:
            cur.append(0); yield from rec(level+1,rem,cur); cur.pop()
        else:
            for v in range(rem+1):
                cur.append(v); yield from rec(level+1,rem-v,cur); cur.pop()
    yield from rec(0,r,[])

def feasible_sat(mask, cnt, R):
    # cnt tuple levels1..4 counts of B generators (excluding m? level1 count p1-1)
    levels=sat_levels(mask)
    for r,j in levels.items():
        # every r-multiset of B must have sum in I_j
        for comp in compositions_fixed_sum(cnt,r):
            # comp n1..n4, sum r
            # lower: level1 positive generator >=m=1; level l>=2 >= l-R
            lower=comp[0]*1.0
            for idx_l in range(1,4):
                lower += comp[idx_l]*(idx_l+1 - R)
            # upper each generator < l+1-R => sum < sum (l+1-R)
            upper=sum(comp[i]*(i+1 +1 - R) for i in range(4)) # level l=i+1 upper l+1-R = i+2-R
            lo=j-R; hi=j+1-R
            # need lower >= lo and upper <= hi (strict upper but use <= tolerance; feasibility real)
            if lower < lo - 1e-12 or upper > hi + 1e-12:
                return False,(r,j,comp,lower,upper,lo,hi)
    return True,None

def profile_counts(n):
    # p1>=1, p2,p3,p4>=0 sum n
    for p1 in range(1,n+1):
        for p2 in range(n-p1+1):
            for p3 in range(n-p1-p2+1):
                p4=n-p1-p2-p3
                cnt=(p1-1,p2,p3,p4)
                yield (p1,p2,p3,p4),cnt

def F_num(mask,n):
    def hv(r,w):
        if w<=0:return 0
        W=7-r
        if w>W:w=W
        return comb(n+r-2,r) if (mask>>index[(r,w)])&1 else 0
    alpha6=sum(hv(r,7-r)-hv(r,6-r) for r in range(2,7))
    Cvar=sum(hv(r,6-r) for r in range(2,6))
    return 6*alpha6-(n-1)*(n+Cvar)-comb(n+3,5)

if __name__=='__main__':
    for n in range(2,7):
        pos=[m for m in feas if F_num(m,n)>0]
        print('==== n',n,'positive masks',len(pos))
        for mask in pos:
            # test if there exists a real R in [0,1) and profile feasible
            # sample breakpoints where inequalities change; simply grid + exact intervals maybe
            possible=[]
            for prof,cnt in profile_counts(n):
                # find feasible R by scanning linear inequalities: sample R grid 0..0.999 step .001 then refine
                ok=False
                for k in range(1001):
                    R=k/1000
                    good,why=feasible_sat(mask,cnt,R)
                    if good: ok=True; break
                if ok: possible.append((prof,cnt))
            levels=sat_levels(mask)
            print(' mask',mask,'levels',levels,'possible profiles',possible)

from itertools import combinations
from bisect import bisect_left

def offset_max():
    # A = 4-subset of [1,46]; level-5 decomposable sums of B=m+u
    best=-1; arg=None
    for A in combinations(range(1,47),4):
        # 3-sums in [118,138]
        s3=set()
        a,b,c,d=A
        for x in (a,b,c,d):
            for y in (a,b,c,d):
                if y<x: continue
                for z in (a,b,c,d):
                    if z<y: continue
                    s=x+y+z
                    if 118<=s<=138: s3.add(s)
        s4=set()
        # 4-sums using sorted indices
        for i in range(4):
            for j in range(i,4):
                for k in range(j,4):
                    for l in range(k,4):
                        s=A[i]+A[j]+A[k]+A[l]
                        if 47<=s<=117: s4.add(s)
        s5=set()
        # 5-sums = sum of 5 elements with rep; precompute via 2+3 or direct
        # use nested combos_with_replacement
        from itertools import combinations_with_replacement
        for tup in combinations_with_replacement(A,5):
            s=sum(tup)
            if 1<=s<=46: s5.add(s)
        cnt=len(s3)+len(s4)+len(s5)
        if cnt>best:
            best=cnt; arg=A
    return best,arg

def closure_check():
    bad=0; minforced=10**9; argmin=None
    for A in combinations(range(1,47),4):
        S=set(A)
        forced=set()
        ok=True
        for i in range(4):
            a=A[i]
            for j in range(i,4):
                b=A[j]
                s=a+b
                if s<71:
                    if s<=46:
                        if s not in S: ok=False; break
                    else:
                        forced.add(s)  # residue s (47..70)
                elif s>71:
                    c=s-71
                    if c not in S:
                        forced.add(c)
                # s==71 residue 0 no constraint
            if not ok: break
        if ok:
            if len(forced)<minforced:
                minforced=len(forced); argmin=A
            if len(forced)<4: bad+=1
    return bad,minforced,argmin

if __name__=='__main__':
    import time
    t=time.time(); print('offset',offset_max(),'time',round(time.time()-t,1))
    t=time.time(); print('closure',closure_check(),'time',round(time.time()-t,1))

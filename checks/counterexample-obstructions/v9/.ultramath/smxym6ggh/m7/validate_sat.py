import sys, itertools, time
from collections import Counter
sys.path.insert(0,'.')
from sat_kunz import solve_feasible

def partitions_fixed(n, maxpart, k, maxparts):
    # all multisets of <=maxparts parts from 1..maxpart summing n? easier generate all multisets of values 1..maxpart with len<=maxparts
    res=[]
    vals=list(range(1,maxpart+1))
    def rec(idx,left,cur,maxlen):
        if left==n:
            res.append(tuple(cur)); return
        if len(cur)>=maxlen or idx>=len(vals): return
        v=vals[idx]
        for cnt in range(0, min((n-left)//v, maxlen-len(cur))+1):
            rec(idx+1,left+cnt*v,cur+[v]*cnt,maxlen)
    for nval in range(0, 2*maxparts*maxpart+1):
        pass
    return res

def all_lams(q,m):
    maxpart=q-1
    lamset=set()
    def rec(v,left_len,cur):
        lamset.add(tuple(cur))
        if left_len==0: return
        for x in range(v,maxpart+1):
            rec(x,left_len-1,cur+[x])
    rec(1,m-1,[])
    return sorted(lamset)

def brute_feasible(q,lam,m,rho):
    mult=Counter(lam); supp=sorted(mult); vals=[0]+supp
    rstar=m-1-rho
    # enumerate assignments via permutations of multiset with domain caps
    items=[0]*(m-1-len(lam))+list(lam)
    # unique permutations of items for residues 1..m-1
    # filter rstar zero and caps
    seen=set()
    # generate unique permutations via recursion
    cnt=Counter(items)
    assign=[None]*(m)
    def rec(r):
        if r==m:
            # check Kunz
            for i in range(1,m):
                for j in range(i,m):
                    rr=(i+j)%m
                    if rr==0: continue
                    eps=(i+j)//m
                    k_i=(q if i<=rstar else q-1)-assign[i]
                    k_j=(q if j<=rstar else q-1)-assign[j]
                    k_r=(q if rr<=rstar else q-1)-assign[rr]
                    if k_r > k_i+k_j+eps:
                        return False
            return True
        for v in list(cnt):
            if cnt[v]<=0: continue
            if r==rstar and v!=0: continue
            b=q if r<=rstar else q-1
            if v>0 and v>b-1: continue
            cnt[v]-=1; assign[r]=v
            if rec(r+1): return True
            cnt[v]+=1
        return False
    return rec(1)

if __name__=='__main__':
    t0=time.time(); tested=0; mism=0
    for m in [3,4,5]:
        for q in [2,3]:
            for rho in range(m-1):
                # restrict λ length <= min(m-1,4) and Δ manageable
                for lam in all_lams(q,m):
                    if len(lam)>m-1: continue
                    if sum(lam) > 7: continue
                    bf=brute_feasible(q,lam,m,rho)
                    sat,res,info=solve_feasible(q,lam,m,rho)
                    tested+=1
                    if bf!=sat:
                        mism+=1
                        print("MISMATCH",q,m,rho,lam,"brute",bf,"sat",sat)
                        if mism>10: raise SystemExit
    print(f"SAT encoder validation: tested {tested} cases, mismatches {mism}, time {round(time.time()-t0,1)}s")

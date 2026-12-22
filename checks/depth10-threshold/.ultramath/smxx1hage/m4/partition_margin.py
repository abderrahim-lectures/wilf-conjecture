from math import comb

def partitions_with_maxpart(n, maxpart):
    # yield partitions of n with parts <= maxpart (nonincreasing tuple)
    def rec(rem, mp, cur):
        if rem==0:
            yield tuple(cur); return
        for p in range(min(rem,mp),0,-1):
            cur.append(p)
            yield from rec(rem-p,p,cur)
            cur.pop()
    yield from rec(n,maxpart,[])

def admissible_pair(a,b,c,q):
    s0=a+b-q
    if c==s0-1 or c==s0:
        return c>=0
    if c==s0+1:
        return a<=q-2 and b<=q-2
    return False

def P_counts(lam,q):
    from collections import Counter
    cnt=Counter(lam)
    supp=sorted(cnt)
    Ppos=0; Pany=0
    # self-pairs a=a
    for a in supp:
        occ=cnt[a]*(cnt[a]+1)//2
        any_pos=any(admissible_pair(a,a,c,q) for c in supp if c>0)
        any_any=any(admissible_pair(a,a,c,q) for c in supp if c>0) or admissible_pair(a,a,0,q)
        if any_pos: Ppos+=occ
        if any_any: Pany+=occ
    for i,a in enumerate(supp):
        for b in supp[i+1:]:
            occ=cnt[a]*cnt[b]
            any_pos=any(admissible_pair(a,b,c,q) for c in supp if c>0)
            any_any=any_pos or admissible_pair(a,b,0,q)
            if any_pos: Ppos+=occ
            if any_any: Pany+=occ
    return Ppos,Pany

def check_theorem25(q, Dmax):
    # delta=1..q+13
    best=(10**18,None)
    neg=[]
    cnt=0
    for D in range(1,Dmax+1):
        for lam in partitions_with_maxpart(D,q-1):
            cnt+=1
            h=len(lam)
            Ppos,Pany=P_counts(lam,q)
            msat=Pany-Ppos+h+1
            m=max(20,h+1,msat)
            B3=min(Pany,Ppos+m-1-h)
            margin=m*D - B3*(q+D)
            if margin<best[0]: best=(margin,(D,m,lam,Ppos,Pany,B3))
            if margin<0: neg.append((D,m,lam,margin))
    return cnt,best,neg

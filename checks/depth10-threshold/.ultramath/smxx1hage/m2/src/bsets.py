from itertools import combinations_with_replacement

def true_Bk(A, k):
    """True iff all multiset sums of exactly k elements of A (repetition
    allowed) are pairwise distinct.  With 0 in A this is equivalent to all
    multiset sums of size <= k being pairwise distinct."""
    S=set()
    for t in combinations_with_replacement(A,k):
        s=sum(t)
        if s in S: return False, (t,s)
        S.add(s)
    return True, None

def greedy_Bk(k, n):
    A=[0]
    while len(A)<n:
        cand=(1 if len(A)==1 else A[-1]+1)
        while True:
            ok,_=true_Bk(A+[cand],k)
            if ok:
                A.append(cand); break
            cand+=1
    return A

if __name__=="__main__":
    for k,n in [(3,9),(3,11),(4,5),(4,6),(3,12)]:
        A=greedy_Bk(k,n)
        print(k,n,A, "maxsum", max(sum(t) for t in combinations_with_replacement(A,k)))

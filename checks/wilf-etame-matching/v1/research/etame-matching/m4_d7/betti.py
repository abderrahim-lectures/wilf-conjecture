from functools import lru_cache

def factorizations(z, gens):
    gens=sorted(gens)
    res=[]
    def rec(rem, start, cur):
        if rem==0: res.append(tuple(cur)); return
        for k in range(start,len(gens)):
            g=gens[k]
            if g>rem: break
            rec(rem-g,k,cur+[g])
    rec(z,0,[])
    return res

def betti_of(P, bound):
    P=sorted(P)
    multi=[]
    for s in range(2, bound+1):
        fs=factorizations(s,P)
        if len(fs)>=2:
            multi.append((s,fs))
    # Betti: minimal under S-division among elements with disconnected factorization graph?
    # standard: b is Betti if factorization graph disconnected; and minimal? let's just report disconnected ones.
    betti=[]
    for s,fs in multi:
        # graph on factorizations, edge if share a generator (as multiset? standard: intersect support)
        n=len(fs); parent=list(range(n))
        def find(x):
            while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
            return x
        def uni(a,b):
            a,b=find(a),find(b)
            if a!=b: parent[a]=b
        for i in range(n):
            si=set(fs[i])
            for j in range(i+1,n):
                if si & set(fs[j]): uni(i,j)
        comps=len({find(i) for i in range(n)})
        if comps>1:
            betti.append((s,fs,comps))
    return betti, multi

for name,P,bound in [
    ("near-miss",[14,22,23,57,61,62,63],220),
    ("star8",[8,9,20,30],140),
    ("star10",[10,11,24,26,38],160),
    ("two-gen8",[8,9],120),
]:
    betti,multi=betti_of(P,bound)
    print("====",name,"P",P)
    print("  multi count",len(multi),"first few",[(s,len(fs)) for s,fs in multi[:8]])
    print("  betti count",len(betti))
    for b in betti[:10]: print("   betti",b[0],"factorizations",b[1],"components",b[2])

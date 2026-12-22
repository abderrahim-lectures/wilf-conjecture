from csp_m21 import solve_for

def build(i0,rho,q,d):
    M=21
    rstar=M-1-rho
    b={r:(q if r<=rstar else q-1) for r in range(1,M)}
    k={}
    for r in range(1,M):
        if r==i0:
            # d_{i0}=q-2
            k[r]=b[r]-(q-2)
        else:
            k[r]=b[r]-d[r]
    w={0:0}
    for r in range(1,M):
        w[r]=r+M*k[r]
    return w,k,b

def check_kunz(w,M=21):
    bad=[]
    for i in range(1,M):
        for j in range(i,M):
            r=(i+j)%M
            if w[i]+w[j] < w[r]:
                bad.append((i,j,r,w[i]+w[j],w[r]))
    return bad

def ap_stats(w,M=21):
    # decomposable nonzero apery: w_r in S*+S* <=> exists i,j in 1..M-1 with w_i+w_j=w_r
    dec=set()
    for i in range(1,M):
        for j in range(i,M):
            s=w[i]+w[j]
            r=s%M
            if r!=0 and s==w[r]:
                dec.add(r)
    # primitive elements P = m plus nonzero Apéry elements not decomposable
    P=[M]+[w[r] for r in range(1,M) if r not in dec]
    c=max(P) # ? compute conductor directly
    # compute S up to bound
    return dec,P

if __name__=='__main__':
    sols=solve_for(6,15)
    d=sols[0]
    q=121; rho=15
    w,k,b=build(6,rho,q,d)
    print("w",[w[r] for r in range(21)])
    print("k",[k[r] for r in range(1,21)])
    bad=check_kunz(w)
    print("kunz bad:",len(bad), bad[:5])
    dec,P=ap_stats(w)
    print("D",len(dec),"e",len(P))
    print("decomposable residues",sorted(dec))
    # compute S conductor and W
    S=set()
    gens=[21]+[w[r] for r in range(1,21)]
    import heapq
    # closure up to 3*c
    bound=4000
    reach=[False]*(bound+1); reach[0]=True
    for x in range(bound+1):
        if reach[x]:
            for g in gens:
                if x+g<=bound: reach[x+g]=True
    c=next(x for x in range(1,bound+1) if all(reach[y] for y in range(x,min(bound+1,x+25))))
    # exact conductor: check window of length m=21
    c=None
    for x in range(1,bound-21):
        if not reach[x] and all(reach[y] for y in range(x,x+21)):
            c=x; break
    print("conductor from BFS:",c, "expected", q*21-rho)
    L=[x for x in range(c) if reach[x]]
    ell=len(L)
    # primitives P: elements of S not sum of two nonzero S elements
    Pset=set()
    for x in range(1,c):
        if reach[x]:
            decomposable=any(reach[y] and reach[x-y] for y in range(1,x))
            if not decomposable: Pset.add(x)
    # also elements >=c: all? primitive elements above c can exist? No, all >=c decomposable as m + (x-m) if x-m>=c? for x>=c+m yes; for x in [c,c+m) check
    for x in range(c,c+21):
        if reach[x]:
            decomposable=any(reach[y] and reach[x-y] for y in range(1,x))
            if not decomposable: Pset.add(x)
    e=len(Pset)
    W=e*ell-c
    print("ell",ell,"e",e,"W",W, "W formula", 21*(q+12)+rho-11*(q+12))
    print("first P", sorted(Pset)[:20])

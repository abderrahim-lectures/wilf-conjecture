from collections import defaultdict

def apery_alpha(m, rho, gens):
    # gens list of primitive values (not m), all >0; compute minimal element per residue mod m among sums of gens (unbounded), but bound <5m
    # Use Dijkstra residues with edge weights gen; starting 0. Minimal actual value per residue.
    import heapq
    INF=10**9
    dist=[INF]*m
    dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        # We only care if d huge; edges gens can generate forever. Stop when d>=5*m maybe but need conductor guarantee; minimal Apéry max<5m.
        for g in gens:
            nr=(r+g)%m
            nd=d+g
            if nd<dist[nr] and nd < 6*m:
                dist[nr]=nd
                heapq.heappush(pq,(nd,nr))
    # alpha levels
    # levels I_j = [j*m-rho,(j+1)m-rho)
    alpha=[0]*5
    ap=[]
    for r,x in enumerate(dist):
        if x>=INF: continue
        j=(x+rho)//m
        if 0<=j<=4:
            alpha[j]+=1
            ap.append((x,j,r))
    # alpha0 should 1 (0)
    alpha0=alpha[0]
    # alpha4 should exclude primitive elements of level4: our gens all in levels1/2, so all level4 sums are decomposable, except if dist value equals? none generator. Good.
    return tuple(alpha), dist

def valid_profile_210(m,rho,u,v):
    tau=m-rho
    if not (1<=u<tau): return False
    if not (-rho<=v<tau): return False
    # primitives: b=2m+v not m, m+a,2a,2m
    a=m+u; b=2*m+v
    forbidden={m, 2*m, m+a, 2*a} # also sums? below b: positive S< b; only m, a, 2? m+m=2m, m+a, 2a; maybe
    if b in forbidden: return False
    # conductor exact: 4m-rho-1 not in generated semigroup, and all >=c in S by truncation. Need check c-1 gap; also c=4m-rho >? yes.
    c=4*m-rho
    # determine if c-1 in <m,a,b>; since c-1<5m, check r,s combos
    target=c-1
    for s in range(target//b+1):
        rem=target-s*b
        # need rem = r*a + k*m, r>=0
        # just brute r up to rem//a
        for r in range(rem//a+1):
            if (rem-r*a)%m==0:
                return False
    return True

def valid_profile_120(m,rho,u,v):
    tau=m-rho
    if u==v: return False
    for z in (u,v):
        if not (-rho<=z<tau) or z==0: return False
    a=2*m+u; b=2*m+v
    # primitive (nonzero, distinct, not 2m): okay
    # Need both a,b primitive; no sums <3m-rho except 2m; z!=0 handles.
    # conductor c-1 gap
    c=4*m-rho; target=c-1
    for s in range(target//b+1):
        rem=target-s*b
        for r in range(rem//a+1):
            if (rem-r*a)%m==0:
                return False
    return True

def explore_210(M=30):
    patterns=defaultdict(list); mins={}; allneg=[]
    for m in range(3,M+1):
        for rho in range(m):
            tau=m-rho
            for u in range(1,tau):
                for v in range(-rho,tau):
                    if not valid_profile_210(m,rho,u,v): continue
                    a=m+u; b=2*m+v
                    alpha,_=apery_alpha(m,rho,[a,b])
                    # verify alpha1=1, alpha2>=1 etc
                    W0=13+rho+2*alpha[2]-alpha[3]-4*alpha[4]
                    # alternatively general formula with alpha1
                    # store
                    patterns[alpha].append((m,rho,u,v,W0))
                    key=alpha
                    if key not in mins or W0<mins[key][0]: mins[key]=(W0,m,rho,u,v)
                    if W0<0: allneg.append((W0,m,rho,u,v,alpha))
    print("profile 210 patterns",len(patterns))
    for al,vals in sorted(patterns.items()):
        wmin=min(x[4] for x in vals)
        print(al, "count",len(vals),"minW0",wmin,"ex",mins[al])
    print("neg count",len(allneg),"examples",allneg[:10])
    return patterns

def explore_120(M=25):
    patterns=defaultdict(list); mins={}; allneg=[]
    for m in range(3,M+1):
        for rho in range(m):
            tau=m-rho
            offs=range(-rho,tau)
            for u in offs:
                if u==0: continue
                for v in offs:
                    if v==u or v==0: continue
                    if not valid_profile_120(m,rho,u,v): continue
                    a=2*m+u; b=2*m+v
                    alpha,_=apery_alpha(m,rho,[a,b])
                    W0=12+rho-alpha[3]-4*alpha[4]
                    # general: 8+0+2*alpha2-alpha3-4alpha4+rho; alpha2=2
                    patterns[alpha].append((m,rho,u,v,W0))
                    if alpha not in mins or W0<mins[alpha][0]: mins[alpha]=(W0,m,rho,u,v)
                    if W0<0: allneg.append((W0,m,rho,u,v,alpha))
    print("profile 120 patterns",len(patterns))
    for al,vals in sorted(patterns.items()):
        wmin=min(x[4] for x in vals)
        print(al, "count",len(vals),"minW0",wmin,"ex",mins[al])
    print("neg count",len(allneg),"examples",allneg[:10])
    return patterns

if __name__=='__main__':
    explore_210(int(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else 25)
    explore_120(int(__import__('sys').argv[2]) if len(__import__('sys').argv)>2 else 18)

import random,itertools,sys,time

def box_vol_from_bounds(l,u):
    v=1
    for i in range(3):
        a=max(0,l[i]); b=u[i]
        if b<a: return 0
        v*=b-a+1
    return v

def intersect_boxes(boxes):
    # boxes list of (l,u), return (l,u) or None
    l=[max(b[0][i] for b in boxes) for i in range(3)]
    u=[min(b[1][i] for b in boxes) for i in range(3)]
    if any(l[i]>u[i] for i in range(3)): return None
    return (tuple(l),tuple(u))

def union_vol(boxes):
    # boxes list (l,u) with l coords maybe negative but point sets in N^3 clipped; use l=max(l,0)
    bs=[(tuple(max(0,x) for x in l),u) for l,u in boxes]
    n=len(bs); tot=0
    for mask in range(1,1<<n):
        sub=[bs[i] for i in range(n) if mask>>i&1]
        inter=intersect_boxes(sub)
        if inter is None: continue
        v=box_vol_from_bounds(*inter)
        tot += v if len(sub)%2==1 else -v
    return tot

def B(w): return ((0,0,0),tuple(w))
def shift_reflect(v,w):
    # v - B_w = product [v_i-w_i, v_i]
    l=tuple(v[i]-w[i] for i in range(3)); u=tuple(v[i] for i in range(3))
    return (l,u)

def eval_LB2(cs):
    cs=list(cs); c=len(cs)
    m=union_vol([B(w) for w in cs])
    halves=[tuple(x//2 for x in w) for w in cs]
    Yvol=union_vol([B(h) for h in halves])
    best=-10**18; bestpair=None
    for i,w in enumerate(cs):
        Bi=B(w)
        YinterBi=union_vol([B(h) for h in halves]+[Bi]) # intersection? need volume of union∩Bi not union including Bi!
        # compute union of intersections B(h)∩B(w)
        Ycap=union_vol([intersect_boxes([B(h),Bi]) for h in halves if intersect_boxes([B(h),Bi])])
        Lout=Yvol-Ycap
        base=(w[0]+1)*(w[1]+1)*(w[2]+1)-2+Lout
        for j,v in enumerate(cs):
            if i==j: continue
            Bv=B(v)
            obs=[Bi, shift_reflect(v,w)]+[B(h) for h in halves]
            # intersection Bv with each obs; E = vol(Bv) - union(obs∩Bv)
            ints=[]
            for ob in obs:
                it=intersect_boxes([Bv,ob])
                if it is not None: ints.append(it)
            Uvol=union_vol(ints)
            E=box_vol_from_bounds(*Bv)-Uvol
            val=base+E
            if val>best: best=val; bestpair=(i,j,base,E)
    return m,best,bestpair

def rand_antichain(c,N):
    pts=set(); tries=0
    while len(pts)<c and tries<20000:
        tries+=1
        p=(random.randrange(N+1),random.randrange(N+1),random.randrange(N+1))
        if p==(0,0,0): continue
        if any(all(p[i]<=q[i] for i in range(3)) or all(q[i]<=p[i] for i in range(3)) for q in pts): continue
        pts.add(p)
    return sorted(pts) if len(pts)==c else None

if __name__=='__main__':
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 0
    iters=int(sys.argv[2]) if len(sys.argv)>2 else 2000
    random.seed(seed); t0=time.time(); neg=[]; minrec=(10**18,None)
    for it in range(iters):
        c=random.choice([4,5]); N=random.choice([3,5,8,12,20,30])
        cs=rand_antichain(c,N)
        if not cs: continue
        if not all(any(w[k]>=1 for w in cs) for k in range(3)): continue
        m,best,pair=eval_LB2(cs)
        deficit=2*best-(m-4)
        if deficit<minrec[0]: minrec=(deficit,(c,cs,m,best,pair))
        if deficit<0:
            neg.append((deficit,c,cs,m,best,pair))
            print('NEG DEFICIT',neg[-1]); break
    print('time',time.time()-t0,'neg',len(neg),'min',minrec)

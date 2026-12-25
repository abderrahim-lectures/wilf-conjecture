import random,itertools,sys,time

def vol(box): return (box[0]+1)*(box[1]+1)*(box[2]+1)
def mincoord(A):
    return tuple(min(w[i] for w in A) for i in range(3))
def union_vol(boxes): # boxes are corners (a,b,c) meaning B_w
    n=len(boxes); tot=0
    for mask in range(1,1<<n):
        A=[boxes[i] for i in range(n) if mask>>i&1]
        v=vol(mincoord(A))
        tot += v if len(A)%2==1 else -v
    return tot

def eval_corners(cs):
    cs=list(cs); c=len(cs)
    m=union_vol(cs)
    halves=[(w[0]//2,w[1]//2,w[2]//2) for w in cs]
    Y=union_vol(halves)
    L=Y-1
    # max LB
    best=-10**9; bw=None
    for idx,w in enumerate(cs):
        B=vol(w)
        # Y∩B_w = union_i B_{min(halves_i,w)}
        inter=union_vol([mincoord([halves[i],w]) for i in range(c)])
        LinB=inter-1
        lb=B-2+L-LinB
        if lb>best: best=lb; bw=w
    return m,best,2*best-(m-4),bw

def rand_antichain(c,N):
    pts=set(); tries=0
    while len(pts)<c and tries<10000:
        tries+=1
        p=(random.randrange(N+1),random.randrange(N+1),random.randrange(N+1))
        if p==(0,0,0): continue
        if any(all(p[i]<=q[i] for i in range(3)) or all(q[i]<=p[i] for i in range(3)) for q in pts): continue
        pts.add(p)
    return sorted(pts) if len(pts)==c else None

def main(seed,iters,Nmax):
    random.seed(seed); t0=time.time()
    worst=[]
    for it in range(iters):
        c=random.choice([4,5]); N=random.choice([5,10,20,30,50,Nmax])
        cs=rand_antichain(c,N)
        if not cs: continue
        if not all(any(w[i]>=1 for w in cs) for i in range(3)): continue
        m,best,sl,bw=eval_corners(cs)
        if sl<0:
            worst.append((sl,m,c,cs,best))
    worst.sort()
    print('time',time.time()-t0,'found negative',len(worst))
    for r in worst[:20]: print(r)
if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 0, int(sys.argv[2]) if len(sys.argv)>2 else 20000, int(sys.argv[3]) if len(sys.argv)>3 else 50)

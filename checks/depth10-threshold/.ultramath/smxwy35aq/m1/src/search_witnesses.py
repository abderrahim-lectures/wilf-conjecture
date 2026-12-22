#!/usr/bin/env python3
"""Search exact witnesses for support-{1,2} profile-cells at q=11,12.

Construction: scaled top-fill semigroup with base modulus h, remainder r,
subgroup generators chosen among the nonzero residues mod h at levels 1 and 2.
For scale d=2, m=2h, rho=2r, H'=2*(Z/h), and the top-fill theorem fills all
residues outside H' at the top level.  All arithmetic is integer.
"""
import heapq, random, math, json, sys, time, os
from functools import lru_cache
from multiprocessing import Pool

def farey_points(q):
    pts=set()
    for b in range(1,q):
        for a in range(b+1):
            g=math.gcd(a,b)
            pts.add((a//g,b//g))
    # sort by exact cross multiplication
    from functools import cmp_to_key
    def cmp(x,y):
        return x[0]*y[1]-y[0]*x[1]
    return sorted(pts,key=cmp_to_key(cmp))

@lru_cache(maxsize=None)
def cell_list(q):
    B=farey_points(q); out=[]
    for i in range(len(B)-1):
        a,b=B[i]; c,d=B[i+1]
        out.append((a,b,a,b,False))
        out.append((a,b,c,d,True))
    return tuple(out)

def classify_cell(q,num,den):
    """Exact cell containing num/den in [0,1)."""
    g=math.gcd(num,den); a=num//g; b=den//g
    # check breakpoint equality
    for x,y in farey_points(q):
        if a*y==x*b:
            return (x,y,x,y,False)
    for cell in cell_list(q):
        la,lb,ra,rb,op=cell
        if not op: continue
        if la*den < num*lb and num*rb < ra*den:
            return cell
    raise RuntimeError(('no cell',q,num,den))

def cell_candidates(q,cell,n,HMAX=260):
    la,lb,ra,rb,op=cell
    cands=[]
    if not op:
        k=1
        while lb*k<=HMAX:
            h=lb*k
            if h>=n: cands.append((h,la*k))
            k+=1
    else:
        # all fractions strictly inside with h<=HMAX, start with mediants/small h
        h0=max(n,1)
        for h in range(h0,HMAX+1):
            # la/lb < r/h < ra/rb
            # r > la*h/lb  => r_min=floor(la*h/lb)+1
            rmin=(la*h)//lb + 1
            # r < ra*h/rb => r_max=ceil(ra*h/rb)-1 = (ra*h-1)//rb
            rmax=(ra*h-1)//rb
            for r in range(rmin,rmax+1):
                cands.append((h,r))
        # sort by h then prefer central? keep h ascending (already)
    return cands

def base_profile(h,r,q,K1,K2):
    steps={}
    for k in K1:
        w=h-r+((k+r)%h)
        kk=k%h
        if kk==0: return None
        if kk not in steps or w<steps[kk]: steps[kk]=w
    for k in K2:
        w=2*h-r+((k+r)%h)
        kk=k%h
        if kk==0: return None
        if kk not in steps or w<steps[kk]: steps[kk]=w
    st=list(steps.items())
    if not st: return None
    dist=[10**18]*h; dist[0]=0; pq=[(0,0)]
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for rr,w in st:
            v=(u+rr)%h; nd=d+w
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    if max(dist)>=10**17: return None
    D=max(dist)
    if D > (q+1)*h-r-1: return None
    # decomposable Apéry reductions
    dec=[False]*h
    for a in range(1,h):
        da=dist[a]
        for b in range(a,h):
            s=da+dist[b]; rr=(a+b)%h
            if dist[rr]==s: dec[rr]=True
    p=[0]*(q+1)
    for i in range(1,h):
        if not dec[i]:
            lev=(dist[i]+r)//h
            if 1<=lev<=q: p[lev]+=1
    p[1]+=1  # m
    return p,D

def search_one(args):
    q,p1,p2,cell,seed=args
    n=p1+p2
    rng=random.Random(seed)
    HMAX=220
    cands=cell_candidates(q,cell,n,HMAX)
    for (h,r) in cands:
        if h<n or h<2: continue
        # quick feasibility of choosing n-1 distinct nonzero residues
        if h-1 < n-1: continue
        # random trials; increase trials for small h
        trials=200 if h<=30 else 400
        # deterministic first trials with simple patterns
        pats=[]
        if p1-1+p2 <= h-1:
            # contiguous blocks
            K2=list(range(1,p2+1))
            K1=list(range(p2+1,p2+p1))
            if all(1<=x<h for x in K1+K2):
                pats.append((K1,K2))
            K2=list(range(h-p2,h))
            K1=list(range(1,p1))
            if all(1<=x<h for x in K1+K2):
                pats.append((K1,K2))
        for K1,K2 in pats:
            res=base_profile(h,r,q,K1,K2)
            if res:
                p,D=res
                if p[1]==p1 and p[2]==p2 and sum(p[1:q])==n and all(p[j]==0 for j in range(3,q)):
                    return dict(q=q,p1=p1,p2=p2,n=n,cell=cell[:4]+(int(cell[4]),),
                                h=h,r=r,K1=sorted(K1),K2=sorted(K2),D=D,trials=0)
        for tr in range(1,trials+1):
            K1=rng.sample(range(1,h),p1-1)
            s1=set(K1)
            avail=[x for x in range(1,h) if x not in s1]
            if len(avail)<p2: break
            K2=rng.sample(avail,p2)
            res=base_profile(h,r,q,K1,K2)
            if res:
                p,D=res
                if p[1]==p1 and p[2]==p2 and sum(p[1:q])==n and all(p[j]==0 for j in range(3,q)):
                    return dict(q=q,p1=p1,p2=p2,n=n,cell=cell[:4]+(int(cell[4]),),
                                h=h,r=r,K1=sorted(K1),K2=sorted(K2),D=D,trials=tr)
    return dict(q=q,p1=p1,p2=p2,n=n,cell=cell[:4]+(int(cell[4]),),fail=True)

def targets(q):
    out=[]
    for n in range(7,q+1):
        for p1 in range(1,n):
            p2=n-p1
            for cell in cell_list(q):
                out.append((q,p1,p2,cell))
    return out

def main():
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--q',type=int,required=True)
    ap.add_argument('--procs',type=int,default=4)
    ap.add_argument('--out',required=True)
    ap.add_argument('--limit',type=int,default=0)
    a=ap.parse_args()
    ts=targets(a.q)
    if a.limit: ts=ts[:a.limit]
    args=[(q,p1,p2,cell,hash((q,p1,p2,cell)) & 0xffffffff) for (q,p1,p2,cell) in ts]
    t0=time.time(); found=0; fails=[]; records=[]
    with Pool(a.procs) as pool:
        for i,res in enumerate(pool.imap_unordered(search_one,args,chunksize=1)):
            if res.get('fail'): fails.append(res)
            else:
                records.append(res); found+=1
            if (i+1)%200==0 or i+1==len(args):
                print(f"q={a.q} {i+1}/{len(args)} found={found} fails={len(fails)} elapsed={time.time()-t0:.1f}s",flush=True)
    # sort records deterministically
    records.sort(key=lambda r:(r['q'],r['n'],r['p1'],r['cell']))
    with open(a.out,'w') as f:
        for rec in records:
            f.write(json.dumps(rec,separators=(',',':'))+'\n')
    print('DONE found',found,'fails',len(fails),'time',time.time()-t0,flush=True)
    if fails:
        print('FAILS sample',fails[:5],flush=True)

if __name__=='__main__': main()

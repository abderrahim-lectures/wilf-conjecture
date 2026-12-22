import sys, random
sys.path.insert(0,'../../../.ultramath/smxy17dm3/m7/baseline')
from classify_t8 import admissible
from collections import Counter

def full(lam,q):
    mult=Counter(lam); supp=sorted(mult)
    Pany=Ppos=0; admocc={c:0 for c in supp}
    for i,a in enumerate(supp):
        for b in supp[i:]:
            occ=mult[a]*(mult[a]+1)//2 if a==b else mult[a]*mult[b]
            any_ok=pos_ok=False
            for c in [0]+supp:
                if admissible(q,a,b,c):
                    any_ok=True
                    if c>0: pos_ok=True; admocc[c]+=occ
            if any_ok: Pany+=occ
            if pos_ok: Ppos+=occ
    zpos=sum(min(mult[c],admocc[c]) for c in supp if admocc[c]>0)
    return len(lam),Pany,Ppos,zpos

def b4_min(q,t,h,pa,pp,zp):
    D=2*q+t; m0=max(20,h+1); cand={m0}
    for base in (pa-pp+h+1, pa-zp+h+1):
        for m in (base-1,base,base+1):
            if m>=m0: cand.add(m)
    best=None
    for m in sorted(cand):
        B4=min(pa, pp+m-1-h, m-1-h+zp)
        val=m*D-B4*(q+D)
        if best is None or val<best[0]: best=(val,m,B4)
    return best

def test(t,A1,A2,parts):
    M=max(parts) if parts else 0; q0=max(41,2*M+2)
    # B4 min over q>=q0? f linear piecewise in q; check q0 and large; at q0 and q=100000 maybe
    best=None
    for q in [q0, q0+1, 1000, 10**9]:
        lam=[q-A1,q-A2]+list(parts)
        h,pa,pp,zp=full(lam,q)
        val=b4_min(q,t,h,pa,pp,zp)
        if best is None or val[0]<best[0]: best=(val[0],q,(h,pa,pp,zp),val)
    return best

random.seed(2)
for t in [27,30,40,100,200]:
    found=[]
    for trial in range(100000):
        A1=random.randint(7,30)
        A2=random.randint(A1,min(2*A1+2,50))
        R=t+A1+A2
        # biased random partition: choose random number of parts geometric/small values plus one max
        mode=random.randrange(3)
        if mode==0:
            # many small parts
            maxv=random.choice([2,3,4,5,6,8,10,15,19,20,25])
            if maxv>R: continue
            rem=R-maxv
            k=random.randint(1,max(1,rem))
            # random composition into k parts bounded maxv
            parts=[maxv]
            for _ in range(k-1):
                cap=min(maxv, rem-(k-len(parts))) if False else maxv
            # simpler random parts until sum
            s=0; arr=[]
            while s<rem:
                x=min(rem-s, random.randint(1,maxv))
                arr.append(x); s+=x
            parts+=arr
        else:
            # random composition
            k=random.randint(1,min(R,25))
            cuts=sorted(random.sample(range(1,R),k-1)) if k>1 else []
            parts=[]; prev=0
            for c in cuts+[R]: parts.append(c-prev); prev=c
        parts.sort(reverse=True)
        M=parts[0]; q0=max(41,2*M+2)
        if (q0-A1-A2-1>M and q0-2*A1-1>M): continue
        # check B4 negative somewhere
        val=test(t,A1,A2,parts)
        if val[0]<0:
            found.append((A1,A2,M,parts[:8],len(parts),val))
            if len(found)>=2: break
    print('t',t,'found',len(found),found[:1])

import random, sys
from explore_q2 import semigroup_from_A, red_count

def fast_info(m,A):
    # A set, q=2
    Aset=A
    R=set()
    Al=sorted(A)
    for i,a in enumerate(Al):
        for b in Al:
            sm=a+b
            if sm<m and sm not in Aset:
                R.add(sm)
    s=len(R); e=m-s
    B=[r for r in range(1,m) if r not in Aset]
    if not B: return None
    b=max(B); rho=m-1-b; u=len(A); v=u-rho
    return s,e,b,rho,u,v

def red_fast(q,A,m):
    red=0
    # direct criterion
    for x in range(m):
        qx=q[x]
        ok=False
        # witness y>x: qy-qx = k_{y-x} in {1,2}
        for y in range(x+1,m):
            d=q[y]-qx
            if d<=0: continue
            kk=1 if (y-x) in A else 2
            if d==kk:
                ok=True;break
        if not ok:
            # y<x: qy-qx = k_{m+y-x}+1 in {2,3}; d max2 so need d==2 and residue in A
            for y in range(x):
                if q[y]-qx==2 and (m+y-x) in A:
                    ok=True;break
        if ok: red+=1
    return red

random.seed(1)
for v in range(5,21):
    target_max=v*(v+1)//2
    found=0; best=None
    for trial in range(20000):
        # choose s close to max, rho,d small satisfying H2<=2 maybe
        # choose rho in 0..v-2, d in 0..v-1, s in [v+rho, max]
        rho=random.randrange(0,max(1,v-1))
        d=random.randrange(0,max(1,v))
        e=v+rho+d+1
        # need s >= ceil(( (e+1)*v +2+2rho)/4), <= max, s>=v+rho; eta2 H<=2
        lo=max(v+rho, ((e+1)*v+2+2*rho+3)//4)
        if lo>target_max: continue
        s=random.randint(lo,target_max)
        b=v+s+d; m=b+rho+1
        # choose A0 size v in [1,b], tail b+1..m-1 rho
        # To have large s, choose random subset maybe b up to v^2/2 ~200
        A0=set(random.sample(range(1,b+1),v))
        A=A0|set(range(b+1,m))
        inf=fast_info(m,A)
        if not inf: continue
        s2,e2,b2,rho2,u2,v2=inf
        if s2!=s or v2!=v or rho2!=rho or u2>s2: continue
        H2=(e2+1)*v+4-4*s2+2*rho
        if H2>2: continue
        found+=1
        # eta=2 P1-only choose 2 positions? eta max v. Try random P1 size eta2
        for eta in [2, max(2,v//2),v]:
            if eta>v: continue
            Y=set(random.sample(range(1,m),eta))
            q=[0]*m
            for y in Y:q[y]=1
            red=red_fast(q,A,m)
            if red>s2:
                print('FOUND VIOLATION',v,rho,d,s2,m,A,'eta',eta,'H',H2,'red',red,'Y',Y)
                sys.exit()
        if best is None or (b and s2>best[0]): best=(s2,m,A)
    print('v',v,'foundH',found,'best',best[0] if best else None)
print('done')

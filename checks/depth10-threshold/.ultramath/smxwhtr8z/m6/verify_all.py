#!/usr/bin/env python3
"""Independent checks for the q=5/q=6 top-heavy exclusion certificates.
Exact integer arithmetic only (Python ints)."""
from math import comb
import random, subprocess, hashlib, os, re, itertools, sys

def Phi(q,n):
    return n*n - comb(n+q-2, q-1)

def cap_levels(q, av, rho, m):
    """Upper bounds on decomposable Apéry counts d_i (2<=i<=q-1) and alpha_q.
    Derived from level-pair sumsets and carry intervals:
      kappa=-1: interval size rho (empty if a summand is level 1)
      kappa=0 : size m
      kappa=+1: size m-rho-1."""
    Lm, L0, Lp = rho, m, max(0, m-rho-1)
    def prod(j,k):
        a,b = av[j-1], av[k-1]
        return a*(a+1)//2 if j==k else a*b
    caps=[0]*(q+1)
    for lev in range(2,q+1):
        total=0
        for kappa in (-1,0,1):
            s=0
            for j in range(1,q):
                k=lev-kappa-j
                if k<j or k<1 or k>q-1: continue
                if kappa==-1 and (j==1 or k==1): continue
                s += prod(j,k)
            if s==0: continue
            ln = Lm if kappa==-1 else (L0 if kappa==0 else Lp)
            total += min(ln, s)
        caps[lev]=total
    return caps

def indep_signatures(q,L):
    """Brute integer enumeration of all tuples satisfying the necessary
    minimal-depth top-heavy counterexample conditions
    (exact p_q criterion + W0 bounds + caps + m>=20, n>=5, e<m/3, rho<=m-2)."""
    out=set()
    weights=list(range(q-1,0,-1))  # (q-i) for i=1..q-1
    # enumerate av[0..q-2] = alpha_1..alpha_{q-1}
    def gen_alpha(i, rem, cur):
        if i==q-1:
            if rem==0: yield tuple(cur)
            return
        w=q-1-i
        for v in range(rem//w+1):
            cur.append(v)
            yield from gen_alpha(i+1, rem-v*w, cur)
            cur.pop()
    for av in gen_alpha(0, L-q, []):
        H=1+sum(av)
        delta=sum((q-1-(i+1))*av[i] for i in range(0,q-2))  # sum_{i=1}^{q-2}(q-1-i) alpha_i
        # raw bound for alpha_q: sum over pairs j<=k with |j+k-q|<=1 of prod
        raw=0
        for j in range(1,q):
            for k in range(j,q):
                if abs(j+k-q)<=1:
                    raw += av[j-1]*(av[j-1]+1)//2 if j==k else av[j-1]*av[k-1]
        if raw==0: continue
        # enumerate p2..p_{q-1}
        ranges=[range(av[i-1]+1) for i in range(2,q)]
        for ptail in itertools.product(*ranges):
            pv=[0,0]+list(ptail)  # index 1..q-1; p1=alpha1+1 not stored
            n=av[0]+1+sum(ptail)
            if n<5: continue
            D=sum(av[i-1]-pv[i] for i in range(2,q))
            for alpha in range(1,raw+1):
                # necessary inequality alpha(q+delta)>(n-1)(H) + p_q(H-1) >= (n-1)H
                if alpha*(q+delta) <= (n-1)*H: continue
                A0=(q-n)*D + q*alpha - n*(n-1+delta)
                B0=(q-1)*D - (n+alpha)*delta
                # p_q bounds (using only necessary inequalities)
                if A0 < 1: continue
                pmax=min((A0-1)//(H+delta-1), (A0-B0-1)//(H-1))
                num=B0-H-alpha+1
                pmin=max(0, -((-num)//(delta+1)))
                pmax=min(pmax, (H+alpha-3*n-1)//2)  # 3e<m
                if pmin>pmax: continue
                for pq in range(pmin,pmax+1):
                    m=H+alpha+pq
                    if m<20: continue
                    A=A0-pq*(H+delta-1)
                    B=B0-pq*delta
                    lo=max(0,B); hi=min(A-1,m-1,m-2)
                    if lo>hi: continue
                    lo=max(lo, A0+Phi(q,n))
                    if lo>hi: continue
                    nT=n-pv[q-1]
                    if nT<2: continue
                    pT=pv[q-1]+pq+alpha
                    lo=max(lo, B+pT*delta+Phi(q-1,nT))
                    if lo>hi: continue
                    for rho in range(lo,hi+1):
                        rstar=m-1-rho
                        if av[0]>rstar: continue
                        caps=cap_levels(q,av,rho,m)
                        ok=True
                        for i in range(2,q):
                            if av[i-1]-pv[i] > caps[i]: ok=False; break
                        if not ok: continue
                        if alpha > caps[q]: continue
                        out.add((L, tuple(av), tuple(ptail), n,D,delta,alpha,pq,m,n+pq,rho))
    return out

def load_sigs(fn,q):
    rows=set()
    for line in open(fn):
        if not line.strip(): continue
        v=tuple(map(int,line.split()))
        # L, a1..a_{q-1}, p2..p_{q-1}, n,D,delta,alpha,pq,m,e,rho,lo,hi
        av=v[1:q]; pt=v[q:2*q-2]
        n,D,delta,alpha,pq,m,e,rho=v[2*q-2],v[2*q-1],v[2*q],v[2*q+1],v[2*q+2],v[2*q+3],v[2*q+4],v[2*q+5]
        rows.add((v[0],tuple(av),tuple(pt),n,D,delta,alpha,pq,m,e,rho))
    return rows

# ---------- random semigroup identities and caps ----------
def random_kunz(m,q,rho,rng):
    rstar=m-1-rho
    k=[0]*m
    for r in range(1,m):
        b=q if r<=rstar else q-1
        k[r]=rng.randint(1,b)
    for i in range(1,m):
        for j in range(1,m):
            s=i+j
            if s<m:
                if k[i]+k[j] < k[s]: return None
            elif s>m:
                if k[i]+k[j]+1 < k[s-m]: return None
    return k

def invariants_from_kunz(k,q,m,rho):
    c=q*m-rho
    w=[0]*m
    for r in range(1,m): w[r]=r+m*k[r]
    if w[m-1-rho]!=c+m-1: return None
    wset={w[r]:r for r in range(1,m)}
    isdec=[False]*m
    for i in range(1,m):
        for j in range(i,m):
            s=w[i]+w[j]
            if s in wset: isdec[wset[s]]=True
    # level counts: alpha_i for i<=q-1; alpha_q = decomposable at level q
    alpha=[0]*(q+1); p=[0]*(q+1); alpha[0]=1
    for r in range(1,m):
        lv=(w[r]+rho)//m
        if lv<=q-1: alpha[lv]+=1
        elif lv==q and isdec[r]: alpha[q]+=1
    for r in range(1,m):
        if not isdec[r]:
            lv=(w[r]+rho)//m
            p[lv]+=1
    p[1]+=1  # multiplicity m
    n=sum(p[1:q]); e=n+p[q]
    L=sum((q-i)*alpha[i] for i in range(0,q))
    dq=m-p[q]
    W0=n*L-q*dq+rho
    W=e*L-c
    return dict(alpha=alpha,p=p,n=n,e=e,L=L,W0=W0,W=W,c=c,dq=dq)

def check_semigroup(k,q,m,rho):
    I=invariants_from_kunz(k,q,m,rho)
    if I is None: return 0
    alpha=I['alpha']; p=I['p']; H=sum(alpha[:q])
    assert alpha[1]==p[1]-1
    assert all(alpha[i]>=p[i] for i in range(2,q))
    assert H==I['dq']-alpha[q]
    assert I['L']==q+sum((q-i)*alpha[i] for i in range(1,q))
    assert I['n']==sum(p[1:q])
    assert I['e']==I['n']+p[q]
    assert H==I['n']+sum(alpha[i]-p[i] for i in range(2,q))
    # A0/B0 identity where delta defined
    delta=I['L']-H-(q-1)
    D=H-I['n']
    A0=(q-I['n'])*D + q*alpha[q] - I['n']*(I['n']-1+delta)
    B0=(q-1)*D - (I['n']+alpha[q])*delta
    # A0 only equals rho-W0 when top-heavy lift parameters? check W0=rho-A0 requires alpha_q as top decomposable
    # W0=n|L|-q(m-pq)+rho and A0 computed with D=H-n:
    assert I['W0']==rho-A0, (q,m,rho,I,delta,D,A0)
    # caps
    av=alpha[1:q]
    caps=cap_levels(q,av,rho,m)
    for i in range(2,q):
        assert alpha[i]-p[i] <= caps[i], ("cap fail",q,m,rho,i,alpha,p,caps)
    assert alpha[q] <= caps[q], ("capq fail",q,m,rho,alpha[q],caps[q])
    return 1

def run_cmd(cmd):
    p=subprocess.run(cmd,shell=True,capture_output=True,text=True)
    return p.returncode,p.stdout+p.stderr

def sha(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for b in iter(lambda:f.read(65536),b''): h.update(b)
    return h.hexdigest()[:16]

def main():
    print("== 1. Independent signature enumeration comparison ==")
    cases=[(5,18,'sigs_L18.txt'),(5,19,'sigs_L19.txt'),(5,20,'sigs_L20.txt'),
           (6,18,'sigs_q6_L18.txt'),(6,19,'sigs_q6_L19.txt'),(6,20,'sigs_q6_L20.txt'),
           (6,21,'sigs_q6_L21.txt'),(6,22,'sigs_q6_L22.txt'),(6,23,'sigs_q6_L23.txt'),
           (6,24,'sigs_q6_L24.txt'),(6,25,'sigs_q6_L25.txt'),(6,26,'sigs_q6_L26.txt')]
    for q,L,fn in cases:
        A=indep_signatures(q,L)
        B=load_sigs(fn,q)
        if A!=B:
            print("MISMATCH",q,L,fn,"indep",len(A),"file",len(B),"diff",len(A^B))
            sys.exit(1)
        print(f"  q={q} L={L}: {len(A)} signatures match ({fn}, sha256 {sha(fn)})")
    print("== 2. Random Kunz semigroup identity/caps checks ==")
    rng=random.Random(20261221)
    cnt=0
    for _ in range(20000):
        q=rng.choice([4,5,6])
        m=rng.randint(q+1,11)
        rho=rng.randint(0,m-2)
        k=random_kunz(m,q,rho,rng)
        if k is None: continue
        if invariants_from_kunz(k,q,m,rho) is None: continue
        cnt+=check_semigroup(k,q,m,rho)
    print("  semigroups checked:",cnt)
    assert cnt>1000
    print("== 3. Positive controls for the primitive-search program ==")
    rc,out=run_cmd("OMP_NUM_THREADS=4 ./search_prim_q2 5 control19.txt")
    print(out.strip().splitlines()[-1])
    assert "valid=1" in out and "found=0" in out
    rc,out=run_cmd("OMP_NUM_THREADS=4 ./search_prim_q2 5 controls_big.txt")
    print(out.strip().splitlines()[-1])
    assert "valid=21" in out and "found=0" in out
    rc,out=run_cmd("OMP_NUM_THREADS=4 ./search_prim_q2 6 q6_one.txt")
    print(out.strip().splitlines()[-1])
    assert "valid=1" in out and "found=0" in out
    print("== 4. Saved search outputs ==")
    expected={
      'search_prim_L18.out':(996,0,0),
      'search_prim_L19.out':(2834,0,0),
      'search_q5_L20_p0.out':(1862,0,0),
      'search_q5_L20_p1.out':(1862,0,0),
      'search_q5_L20_p2.out':(1865,0,0),
      'search_q5_L20_m30.out':(676,0,0),
      'search_q6_L21.out':(50,0,0),
      'search_q6_L22.out':(593,0,0),
      'search_q6_L23.out':(1673,0,0),
      'search_q6_L24.out':(4074,0,0),
      'search_q6_L25.out':(8802,0,0),
      'search_q6_L26_p0.out':(6003,0,0),
      'search_q6_L26_p1.out':(6003,0,0),
      'search_q6_L26_p2.out':(6002,0,0),
    }
    for fn,(rows,valid,found) in expected.items():
        if not os.path.exists(fn):
            print("  MISSING",fn); sys.exit(1)
        txt=open(fn).read()
        m=re.search(r"DONE (?:q=\d+ )?rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)",txt)
        if not m:
            print("  no DONE in",fn); sys.exit(1)
        r=int(m.group(1)); v=int(m.group(4)); f=int(m.group(5))
        print(f"  {fn}: rows={r} valid={v} found={f} sha256 {sha(fn)}")
        assert (r,v,f)==(rows,valid,found), (fn,r,v,f)
    print("ALL VERIFICATION CHECKS PASSED")

if __name__=="__main__":
    main()

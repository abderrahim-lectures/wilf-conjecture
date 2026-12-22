import itertools, time, sys

def semigroup_from_gens(m, bs, c):
    lim=c+m
    rep=bytearray(lim); rep[0]=1
    gens=[m]+list(bs)
    for v in range(lim):
        if rep[v]:
            for g in gens:
                nv=v+g
                if nv<lim: rep[nv]=1
    if rep[c-1]: return None
    w=[None]*m
    for v in range(lim):
        if rep[v] or v>=c:
            r=v%m
            if w[r] is None: w[r]=v
    if any(z is None for z in w): return None
    if max(w)!=c+m-1: return None
    inX=set(w)
    dec=bytearray(m)
    for j in range(1,m):
        if dec[j]: pass
        wj=w[j]
        for l in range(j,m):
            s=wj+w[l]
            if s<=c+m and s in inX:
                r=s%m
                if r>0 and w[r]==s: dec[r]=1
    P=[m]+[w[r] for r in range(1,m) if not dec[r]]
    q=(c+m-1)//m; rho=q*m-c
    n=0;pq=0;pj=[0]*(q+1);ok=True
    for pp in P:
        if pp<c:
            n+=1; lvl=(pp+rho)//m
            if 1<=lvl<=q-1: pj[lvl]+=1
            else: return None
        else: pq+=1
    genus=sum((w[r]-r)//m for r in range(1,m))
    L=c-genus
    W0=n*L-q*(m-pq)+rho
    return dict(m=m,c=c,q=q,rho=rho,n=n,pq=pq,L=L,W0=W0,W0r=W0-rho,P=P,p=tuple(pj[1:q]),dec=tuple(dec))

def search_profile2(q,u,b,mmax=20,verbose=True):
    target=[0]*(q-1); target[0]=1; target[u-1]=b
    target=tuple(target)
    best=None; bestinfo=None; cnt=0; t0=time.time()
    for m in range(2+b, mmax+1):
        for rho in range(m):
            c=q*m-rho
            # values in I_u: u*m-rho+y, y in 0..m-1
            vals=[u*m-rho+y for y in range(m)]
            for ys in itertools.combinations_with_replacement(range(m), b):
                bs=tuple(u*m-rho+y for y in ys)
                # distinct residues
                rs=set()
                ok=True
                for x in bs:
                    r=x%m
                    if r==0 or r in rs: ok=False;break
                    rs.add(r)
                if not ok: continue
                # each pair sum must be < c+m to be Apery; if >=c+m ignore? Actually if sum>=c+m not in X; that's fine, just means fewer decomposables; still profile maybe.
                info=semigroup_from_gens(m,bs,c)
                if info is None: continue
                if info['q']!=q: continue
                if info['p']!=target: continue
                cnt+=1
                if best is None or info['W0r']<best:
                    best=info['W0r']; bestinfo=info
                    print(f"  new best W0r={best} m={m} rho={rho} P={info['P']} pq={info['pq']} W0={info['W0']}",flush=True)
    if verbose: print(f"q={q} u={u} b={b} searched m<={mmax}: found {cnt} semigroups with this profile, best={best} time={time.time()-t0:.1f}s",flush=True)
    return best,bestinfo,cnt

if __name__=='__main__':
    q=int(sys.argv[1]);u=int(sys.argv[2]);b=int(sys.argv[3]);mm=int(sys.argv[4])
    search_profile2(q,u,b,mm)

import itertools, time, sys
from math import comb

def semigroup_from_gens(m, bs, c):
    # S = <m,bs> union [c,inf); require c-1 not representable and all residues Apéry < c+m
    lim=c+m
    rep=[False]*lim
    rep[0]=True
    gens=[m]+list(bs)
    for v in range(lim):
        if rep[v]:
            for g in gens:
                if v+g<lim: rep[v+g]=True
    # must have no rep >=c needed? We force conductor c: require rep[c-1]==False and max Apery = c+m-1
    if rep[c-1]: return None
    # check every integer in [c,lim) is in S? By definition S includes all >=c; check consistency: need for all v>=c, v in <gens> or v>=c (trivially S). But Apéry w.r.t. m computed from S membership: v in S iff rep[v] or v>=c.
    w=[None]*m
    for v in range(lim):
        if rep[v] or v>=c:
            r=v%m
            if w[r] is None: w[r]=v
    if any(z is None for z in w): return None
    if max(w)!=c+m-1: return None
    # also need conductor exactly c: c-1 not in S
    # check semigroup property: since [c,inf) included and rep closed under <gens>, S is semigroup iff for v<c rep[v] enough; yes S = <gens> ∪ [c,∞) is semigroup iff for all a,b<c with a+b>=c trivially in; if <c need rep closed yes. Fine.
    inX=set(w)
    dec=[False]*m
    for j in range(1,m):
        for l in range(j,m):
            s=w[j]+w[l]
            if s<=c+m and s in inX:
                r=s%m
                if r>0 and w[r]==s: dec[r]=True
    P=[m]+[w[r] for r in range(1,m) if not dec[r]]
    q=(c + m -1)//m
    rho=q*m-c
    n=0;pq=0;pj=[0]*(q+1)
    for pp in P:
        if pp<c:
            n+=1; lvl=(pp+rho)//m
            if 1<=lvl<=q-1: pj[lvl]+=1
            else: return None
        else: pq+=1
    genus=sum((w[r]-r)//m for r in range(1,m))
    L=c-genus
    W0=n*L-q*(m-pq)+rho
    return dict(m=m,c=c,q=q,rho=rho,n=n,pq=pq,L=L,W0=W0,W0r=W0-rho,P=P,p=tuple(pj[1:q]))

def search_profile(q,u,b,mmax=30,verbose=True):
    # target profile p_1=1, p_u=b (n=1+b), others 0, all levels 1..q-1
    best=None; bestinfo=None; cnt=0
    t0=time.time()
    for m in range(1+1+b, mmax+1):  # m >= n
        for rho in range(m):
            c=q*m-rho
            lo=q*0  # b_i in I_u: [u*m-rho,(u+1)*m-rho)
            # b_i = u*m-rho+y, y in [0,m), require pair sums in I_q: rho <= y_i+y_j < m+rho
            cand=[]
            for y1 in range(0,m):
                if 2*y1<rho: continue
                for y2 in range(y1,m):
                    if y1+y2>=m+rho: break
                    for y3 in range(y2,m):
                        if y1+y3>=m+rho: break
                        if 2*y2<rho: continue
                        if 2*y3>=m+rho: break
                        ys=(y1,y2,y3)
                        bs=tuple(u*m-rho+y for y in ys)
                        # quick residue distinctness
                        rs={0}
                        ok=True
                        for x in bs:
                            r=x%m
                            if r==0 or r in rs: ok=False;break
                            rs.add(r)
                        if not ok: continue
                        # pair sums distinct and not colliding
                        ps=[]
                        for i in range(3):
                            for j in range(i,3):
                                s=bs[i]+bs[j]; r=s%m
                                if r==0 or r in rs: ok=False;break
                                rs.add(r); ps.append(s)
                            if not ok: break
                        if not ok: continue
                        # Also pair sums must be in I_q
                        if any(not (q*m-rho <= s < (q+1)*m-rho) for s in ps): continue
                        info=semigroup_from_gens(m,bs,c)
                        if info is None: continue
                        if info['q']!=q: continue
                        if info['p']!=tuple([1]+[0]*(u-2)+[b]+[0]*(q-1-u)): continue
                        cnt+=1
                        if best is None or info['W0r']<best:
                            best=info['W0r']; bestinfo=info
                            print(f"  new best W0r={best} m={m} rho={rho} P={info['P']} p={info['p']} pq={info['pq']} W0={info['W0']}",flush=True)
    if verbose: print(f"q={q} u={u} b={b} searched m<={mmax}: found {cnt} semigroups with this profile, best={best} time={time.time()-t0:.1f}s")
    return best,bestinfo,cnt

if __name__=='__main__':
    search_profile(10,5,3,mmax=25)

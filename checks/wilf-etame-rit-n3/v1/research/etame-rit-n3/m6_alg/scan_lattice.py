import sys, itertools, collections, math, time, json, hashlib
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp
from lattice_standard import standard_downset

def graph_stats(X):
    m=len(X); n1=sum(1 for u in X if sum(u)==1); D=m-1-n1
    if D==0: return m,n1,D,0,0,0,None,None
    cs=[u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]
    gd=graph_from_divset(X,3); loops=gd['loops']; L=set(loops); V=gd['V']
    el=[]
    for u,v in gd['edges']:
        if u==v: continue
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt>0: el.append((wt,u,v))
    el.sort(reverse=True); used=set(); g=0
    for wt,u,v in el:
        if u in used or v in used: continue
        used.add(u); used.add(v); g+=wt
    greedy=len(L)+g
    exact=None; margin=None
    if 4*greedy < 2*D:
        if len(V)<=20:
            exact=vm_dp(V,gd['edges'],loops)
        else:
            exact=vm_integral_from_graph(V,gd['edges'],loops)
        margin=4*exact-2*D
    return m,n1,D,len(cs),greedy,len(V),exact,margin

def run(mmax, mmin=1):
    t=time.time(); bad=[]; tight=[]; total_shapes=0; cand_count=0; min_margin=10**9
    for m in range(mmin,mmax+1):
        shapes=set()
        for a in itertools.product(range(m),repeat=3):
            if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
            X=standard_downset(a,m)
            if X is not None: shapes.add(X)
        total_shapes+=len(shapes)
        for X in shapes:
            m_,n1,D,c,greedy,nV,exact,marg=graph_stats(X)
            if exact is not None:
                cand_count+=1
                if marg<min_margin: min_margin=marg
                if marg<0: bad.append((m,X,greedy,exact,marg)); print('BAD!!',m,n1,D,c,greedy,exact,marg,sorted(X),flush=True)
                if marg==0: tight.append((m,n1,D,c,exact,X))
        print(f'm {m} shapes_m {len(shapes)} total {total_shapes} cand {cand_count} time {time.time()-t:.2f}',flush=True)
    print('DONE bad',len(bad),'cand',cand_count,'min_margin',min_margin,'tight',len(tight))
    with open('scan_summary.txt','w') as f:
        f.write(f'mmax={mmax} mmin={mmin} total_shapes={total_shapes} cand={cand_count} bad={len(bad)} min_margin={min_margin} tight={len(tight)}\n')
        for b in bad: f.write('BAD '+repr(b)+'\n')
        for t_ in tight[:50]: f.write('TIGHT '+repr(t_[:5])+' X='+repr(sorted(t_[5]))+'\n')
if __name__=='__main__':
    run(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else 1)

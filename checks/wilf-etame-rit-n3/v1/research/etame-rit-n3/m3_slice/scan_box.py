import itertools, sys, time, json
from collections import Counter
import networkx as nx
from boxgen import all_divsets_box_iter

def scan_box(dims, verbose=True):
    A,B,C=dims
    mons=[t for t in itertools.product(range(A),range(B),range(C))]
    mons.sort(key=lambda t:(sum(t),t))
    idx={t:i for i,t in enumerate(mons)}
    n=len(mons)
    succ=[[idx[tuple(t[j]+(1 if j==i else 0) for j in range(3))] for i in range(3)
           if t[i]+1<dims[i]] for t in mons]
    dec=[None]*n
    for w in mons:
        if sum(w)<2:
            dec[idx[w]]=[]; continue
        L=[]
        ranges=[range(w[i]+1) for i in range(3)]
        for u in itertools.product(*ranges):
            if not any(u): continue
            v=(w[0]-u[0],w[1]-u[1],w[2]-u[2])
            if not any(v): continue
            if u>v: continue
            L.append((idx[u],idx[v],u==v))
        dec[idx[w]]=L
    # e_i indices for s check
    eidx=[idx[tuple(1 if j==i else 0 for j in range(3))] for i in range(3)]
    wild=[]; ct=Counter(); total=0; amb=0; t0=time.time()
    for X in all_divsets_box_iter(dims):
        total+=1
        Xi={idx[u] for u in X}
        s=sum(1 for e in eidx if e in Xi)
        ct[('s',s)]+=1
        if s!=3: continue
        m=len(X)
        D=m-4
        # corners: no immediate successor in Xi
        corners=[u for u in Xi if not any(v in Xi for v in succ[u])]
        Vmask=0; loopmask=0; edges=set()
        for w in Xi:
            for a,b,isl in dec[w]:
                Vmask |= (1<<a)|(1<<b)
                if isl: loopmask |= 1<<a
                else: edges.add((a,b))
        c=len(corners); nV=Vmask.bit_count()
        # identity check
        assert nV==m-1-c, (m,c,nV,dims)
        # greedy weighted matching
        base=loopmask.bit_count()
        # edges weights
        e2=[]; e1=[]
        for a,b in edges:
            wa=0 if (loopmask>>a)&1 else 1
            wb=0 if (loopmask>>b)&1 else 1
            wt=wa+wb
            if wt==2: e2.append((a,b))
            elif wt==1: e1.append((a,b))
        used=loopmask  # loop vertices cannot be used? In weighted matching formulation, matching edges can use looped vertices with weight for other endpoint; so used should NOT pre-include loop vertices! Wait greedy earlier used `used` set not including loops? I set used=set() in greedy earlier. Correct base loops independent; matching M edges must be vertex-disjoint including loop vertices, but looped vertex used in M still keeps loop contribution. So used starts empty and we count loop base regardless.
        used=0; g=base
        for a,b in e2:
            if not ((used>>a)&1 or (used>>b)&1):
                used |= (1<<a)|(1<<b); g+=2
        for a,b in e1:
            if not ((used>>a)&1 or (used>>b)&1):
                used |= (1<<a)|(1<<b); g+=1
        vm=g
        if 2*g < D:  # margin 4g-2D<0
            amb+=1
            # exact via networkx
            verts=[i for i in range(n) if (Vmask>>i)&1]
            pos={v:k for k,v in enumerate(verts)}
            G=nx.Graph(); G.add_nodes_from(range(len(verts)))
            for a,b,wt in [(a,b,(0 if (loopmask>>a)&1 else 1)+(0 if (loopmask>>b)&1 else 1)) for a,b in edges]:
                if wt>0: G.add_edge(pos[a],pos[b],weight=wt)
            mw=0
            if G.number_of_edges():
                M=nx.max_weight_matching(G,maxcardinality=False)
                mw=sum(G[u][v]['weight'] for u,v in M)
            vm=base+mw
        if 2*vm < D:
            wild.append((m,c,nV,vm,tuple(sorted(X))))
        # else tame
    if verbose:
        print('dims',dims,'total',total,'time %.1f'%(time.time()-t0),'amb',amb,'wild',len(wild),'s counts',{k[1]:v for k,v in ct.items() if k[0]=='s'},flush=True)
    return wild,ct

if __name__=='__main__':
    import itertools
    dims=tuple(map(int,sys.argv[1:4])) if len(sys.argv)>3 else (3,3,3)
    wild,ct=scan_box(dims)
    from collections import Counter
    print('wild by m',dict(sorted(Counter(w[0] for w in wild).items())))
    if len(sys.argv)>4:
        def canon(X):
            X=tuple(sorted(X)); best=None
            for p in itertools.permutations(range(3)):
                Y=tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X))
                if best is None or Y<best: best=Y
            return best
        seen={}
        for m,c,nV,vm,X in wild:
            k=canon(X)
            if k not in seen: seen[k]=(m,c,nV,vm)
        with open(sys.argv[4],'w') as f:
            for X in sorted(seen,key=lambda z:(seen[z][0],z)):
                m,c,nV,vm=seen[X]
                f.write(f"{m} 0 {c} {nV} {vm} {len(X)} "+' '.join(f"{a},{b},{c0}" for a,b,c0 in X)+"\n")
        print('canonical wild written',len(seen),sys.argv[4])

import sys

def gen_ideals(D):
    res=[]
    def rec(i, prev_f, size, rows):
        if size==D:
            res.append(tuple(rows)); return
        if i>D+1: return
        minj = max(0,2-i)
        maxf = prev_f if i>=1 else D
        if maxf < minj-1: return
        for f in range(minj-1, maxf+1):
            cnt = max(0, f-minj+1)
            if size+cnt<=D:
                rec(i+1, f, size+cnt, rows+[f])
    rec(0, D, 0, [])
    out=set()
    for rows in res:
        cells=[]
        for i,f in enumerate(rows):
            minj=max(0,2-i)
            for j in range(minj,f+1):
                if i+j>=2: cells.append((i,j))
        if len(cells)==D: out.add(tuple(sorted(cells)))
    return sorted(out)

def minE_abstract(D,q):
    best=10**9; bestdata=None
    for W in gen_ideals(D):
        Wset=set(W)
        Ws=sorted(W,key=lambda x:(x[0]+x[1],x))
        idx={w:k for k,w in enumerate(Ws)}
        constraints=[]; ok=True
        for kk,w in enumerate(Ws):
            i,j=w
            for (pi,pj,letter) in ((i-1,j,0),(i,j-1,1)):
                if pi<0 or pj<0: continue
                if pi+pj<2:
                    constraints.append((kk,None,letter))
                else:
                    if (pi,pj) not in Wset: ok=False; break
                    constraints.append((kk,idx[(pi,pj)],letter))
            if not ok: break
        if not ok: continue
        for ju in range(1,q):
            for jv in range(1,q):
                lev=[None]*D
                def bt(kk):
                    nonlocal best,bestdata
                    if kk==D:
                        E=sum(q-x for x in lev)
                        if E<best:
                            best=E; bestdata=(W,ju,jv,tuple(lev))
                        return
                    cand=None
                    for (c,p,letter) in constraints:
                        if c!=kk: continue
                        jb=ju if letter==0 else jv
                        base=jb if p is None else lev[p]
                        vals={base+jb-1,base+jb,base+jb+1}
                        vals={v for v in vals if v>=base+1 and 2<=v<=q}
                        cand=vals if cand is None else (cand & vals)
                    if not cand: return
                    for v in sorted(cand, reverse=True):
                        lev[kk]=v
                        cur=sum(q-x for x in lev[:kk+1])
                        if cur>=best: continue
                        bt(kk+1)
                bt(0)
    return best,bestdata

if __name__=='__main__':
    D=int(sys.argv[1]); qmax=int(sys.argv[2])
    print('ideals',len(gen_ideals(D)))
    for q in range(4,qmax+1):
        e,b=minE_abstract(D,q)
        print('q',q,'E',e)

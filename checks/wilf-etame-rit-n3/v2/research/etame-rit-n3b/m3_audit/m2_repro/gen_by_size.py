def gen_downsets_n3(Nmax):
    cur={frozenset([(0,0,0)])}
    yield 1, cur
    for n in range(1,Nmax):
        nxt=set()
        for X in cur:
            cand=set()
            for u in X:
                for i in range(3):
                    v=list(u); v[i]+=1; v=tuple(v)
                    if v not in X: cand.add(v)
            for v in cand:
                ok=True
                for i in range(3):
                    if v[i]>0:
                        w=list(v); w[i]-=1
                        if tuple(w) not in X: ok=False; break
                if ok: nxt.add(X|{v})
        cur=nxt
        yield n+1, cur

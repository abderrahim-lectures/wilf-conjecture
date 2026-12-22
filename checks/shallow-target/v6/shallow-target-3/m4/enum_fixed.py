from enum_small import valid_kunz, decomposable

def run(m,q,Dmax):
    results={}
    for rho in range(0,m-1):
        rstar=m-1-rho
        b=[None]+[q if r<=rstar else q-1 for r in range(1,m)]
        if any(b[r]<1 for r in range(1,m)): continue
        for Delta in range(0,Dmax-rho+1):
            Dq=Delta+rho
            if Dq>Dmax: break
            caps=[b[r]-1 for r in range(1,m)]
            # d_{rstar}=0 forced
            def rec(r,left,cur):
                if r==m:
                    if left==0: yield tuple(cur)
                    return
                cap=caps[r-1]
                if r==rstar:
                    if left<=sum(caps[r:]): # remaining after this
                        cur.append(0)
                        yield from rec(r+1,left,cur)
                        cur.pop()
                    return
                remcap=sum(caps[r:])
                lo=max(0,left-remcap); hi=min(cap,left)
                for v in range(lo,hi+1):
                    cur.append(v)
                    yield from rec(r+1,left-v,cur)
                    cur.pop()
            for d in rec(1,Delta,[]):
                k=[b[r]-d[r-1] for r in range(1,m)]
                if not valid_kunz(k,m): continue
                dec=decomposable(m,k)
                s=len(dec); e=m-s
                slack=e*Dq-s*q
                key=(m,q,rho,Dq,e,s)
                if key not in results or slack<results[key][0]:
                    results[key]=(slack,d,k)
    return results

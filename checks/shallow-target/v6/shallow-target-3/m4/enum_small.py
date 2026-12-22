from itertools import product
from math import gcd

def valid_kunz(k,m):
    # k list length m-1 indexed residue1..m-1
    w=[0]+[r+m*k[r-1] for r in range(1,m)]
    for r in range(1,m):
        for s in range(r,m):
            t=r+s
            if t<m:
                if w[t]>w[r]+w[s]: return False
            else:
                if w[t-m]>w[r]+w[s]: return False
    return True

def decomposable(m,k):
    w=[0]+[r+m*k[r-1] for r in range(1,m)]
    ws=set(w)
    # nonzero Apéry decomposable iff w_r = w_i + w_j for some i,j nonzero? check sums in ws
    dec=set()
    for r in range(1,m):
        for i in range(1,m):
            for j in range(i,m):
                if i+j>0 and w[i]+w[j]==w[r]:
                    dec.add(r); break
            if r in dec: break
    return dec

def comps(total,n,prefix=()):
    # nonnegative n-tuples sum total
    if n==1:
        yield prefix+(total,)
        return
    for x in range(total+1):
        yield from comps(total-x,n-1,prefix+(x,))

def run(m,q,Dmax):
    results={}
    # loop rho, Delta from 0..Dmax
    for rho in range(0,m-1):
        rstar=m-1-rho
        b=[None]+[q if r<=rstar else q-1 for r in range(1,m)]
        for Delta in range(0,Dmax-rho+1):
            Dq=Delta+rho
            if Dq>Dmax: break
            if any(bb<1 for bb in b[1:]): continue
            # enumerate d_r with sum Delta, each 0..b_r-1
            caps=[b[r]-1 for r in range(1,m)]
            def rec(r,left,cur):
                if r==m:
                    if left==0: yield tuple(cur)
                    return
                cap=caps[r-1]
                # pruning remaining cap
                remcap=sum(caps[r:])
                lo=max(0,left-remcap)
                hi=min(cap,left)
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

if __name__=='__main__':
    import sys
    Dmax=int(sys.argv[1]) if len(sys.argv)>1 else 8
    for m in range(3,10):
        for q in range(2,6):
            res=run(m,q,Dmax)
            bad=[(k,v[0]) for k,v in res.items() if v[0]<0]
            if bad: print("VIOL",m,q,bad[:5])
        print("done m",m, flush=True)

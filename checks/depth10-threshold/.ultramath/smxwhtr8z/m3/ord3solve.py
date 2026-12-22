from collections import Counter
from functools import lru_cache

def dp_ord3(q,m,rho,i,big1,big2,small):
    """i has order 3 mod m (3i=0 mod m), d_i=big1=q-A, d_{2i}=big2.
       small: list of positive deficits at other residues; zeros fill the rest.
       Returns max s (number of decomposable targets) or None if infeasible."""
    if (3*i)%m!=0 or i%m==0: return None
    j=(2*i)%m
    rstar=m-1-rho
    b=[0]*(m)
    for r in range(1,m):
        b[r]=q if r<=rstar else q-1
    # bound checks
    for r,val in [(i,big1),(j,big2)]:
        if val > b[r]-1: return None
    if big1<1 or big2<1: return None
    k=[None]*m
    k[i]=b[i]-big1; k[j]=b[j]-big2
    if k[i]<1 or k[j]<1: return None
    # remaining residues: 1..m-1 except i,j, partition into 3-cycles under +i
    # build cycles
    seen=set([i,j])
    cycles=[]
    for x in range(1,m):
        if x in seen: continue
        cyc=[x,(x+i)%m,(x+2*i)%m]
        assert len(set(cyc))==3 and 0 not in cyc
        cycles.append(tuple(cyc))
        seen.update(cyc)
    # check special cycle: i+j=0, i+i=j, j+j=i
    dbig=[0]*m
    dbig[i]=big1; dbig[j]=big2
    kb=[0]*m; kb[i]=k[i]; kb[j]=k[j]
    # big-big inequalities
    # (i,i)->j : k_j <= 2k_i+eps where eps=(2i)//m
    eps_ii=(2*i)//m
    if k[j] > 2*k[i]+eps_ii: return None
    eps_jj=(2*j)//m
    if k[i] > 2*k[j]+eps_jj: return None
    # decomposable big targets: target j via (i,i) equality; target i via (j,j) equality
    big_contrib = 0
    if k[j]==2*k[i]+eps_ii: big_contrib+=1
    if k[i]==2*k[j]+eps_jj: big_contrib+=1
    # small labels multiset + zeros
    h=2+len(small); z=m-1-h
    if z<0: return None
    cnt=Counter(small); cnt[0]+=z
    vals=sorted(cnt)
    # For a cycle with labels (dx,dy,dz) at (x,y,z)=(x,x+i,x+2i):
    # compute k values and equalities/inequalities for pairs (big,x) and (big,y) etc.
    def cycle_info(cyc, ds):
        # ds aligned with cyc; k for each
        kk=[b[cyc[t]]-ds[t] for t in range(3)]
        if any(kk[t]<1 for t in range(3)): return None
        # check small-small inequalities? automatic, skip (verify?) 
        contrib=0
        for t in range(3):
            x=cyc[t]
            for bi,bigk in ((i,k[i]),(j,k[j])):
                r=(bi+x)%m
                if r==0: continue
                # target is in this cycle
                u=cyc.index(r)
                eps=(bi+x)//m
                # inequality kk[u] <= bigk + kk[t] + eps
                if kk[u] > bigk+kk[t]+eps: return None
                if kk[u] == bigk+kk[t]+eps:
                    contrib+=1
        return contrib
    @lru_cache(None)
    def rec(idx,state):
        if idx==len(cycles): return 0
        cyc=cycles[idx]
        # assign labels to 3 distinct residues (ordered)
        best=-1
        # generate ordered triples from available multiset
        n=len(vals)
        def choices(rem):
            out=[]
            for a in range(n):
                if rem[a]<=0: continue
                for b2 in range(n):
                    if rem[b2]-(1 if b2==a else 0)<=0: continue
                    for c2 in range(n):
                        rem2=list(rem); rem2[a]-=1; rem2[b2]-=1; rem2[c2]-=1
                        if min(rem2)<0: continue
                        out.append((vals[a],vals[b2],vals[c2],tuple(rem2)))
            return out
        for da,db,dc,rem2 in choices(state):
            ci=cycle_info(cyc,(da,db,dc))
            if ci is None: continue
            sub=rec(idx+1,rem2)
            if sub>=0 and ci+sub>best: best=ci+sub
        return best
    v=rec(0,tuple(cnt[val] for val in vals))
    if v<0: return None
    return v+big_contrib

if __name__=='__main__':
    # quick test: q=100,m=21,i=7,A=5,A2=7, small partition...
    print(dp_ord3(100,21,10,7,95,93,[1]))

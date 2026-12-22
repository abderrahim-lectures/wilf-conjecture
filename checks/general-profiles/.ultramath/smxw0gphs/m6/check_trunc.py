from explore_own import gen_depth, inv_kunz, phi

def gap_S_inv(inv):
    q=inv['q']; n=inv['n']; return inv['W0']-phi(q,n)

# For truncation need invariants T; use Apéry w from inv (standard w_i=i+m*k_i)
# S represented by Kunz x. inv_kunz gives w etc.

def truncate_inv(inv):
    m=inv['m']; q=inv['q']; c=inv['c']; rho=inv['rho']
    assert q>=3
    cT=c-m; qT=q-1
    # T Apéry: if w_r < cT use w_r else least >=cT in residue
    w=[0]*m
    for r in range(m):
        wr=inv['w'][r]
        if wr<cT:
            w[r]=wr
        else:
            w[r]=cT + ((r-cT)%m)
    # build invariants directly from w
    def inS(s):
        if s<0: return False
        r=s%m
        return s>=w[r]
    # L
    L=[s for s in range(cT) if inS(s)]
    # minimal generators below/incl cT+m: m plus Apéry w>0 that cannot be sum of two positive Apéry
    # For T, check primitive top too
    small=[w[r] for r in range(1,m) if w[r]<cT]  # plus m
    # mark decomposable Apéry
    dec=set()
    pos=[(0,m)]+[(r,w[r]) for r in range(1,m) if w[r]<cT]
    for i,(ri,wi) in enumerate(pos):
        for rj,wj in pos:
            s=wi+wj
            if s>=cT+m: continue
            rr=s%m
            if s==w[rr]: dec.add(rr)
    # levels
    plev=[0]*(qT+1); plev[1]+=1 # m
    alpha=[0]*(qT+1); alpha[0]=1
    top=0
    for r in range(1,m):
        wr=w[r]; j=(wr+rho)//m
        if j<0 or j>qT: raise Exception((r,wr,j,qT,cT))
        if j<qT:
            alpha[j]+=1
            if r not in dec: plev[j]+=1
        else:
            if r in dec: alpha[qT]+=1
            else: top+=1; plev[qT]+=1
    nT=sum(plev[1:qT])
    dq=sum(alpha); assert dq==m-top,(dq,m,top)
    Lsize=sum((qT-j)*alpha[j] for j in range(qT))
    W0=nT*Lsize-qT*dq+rho
    return dict(m=m,c=cT,q=qT,rho=rho,w=w,alpha=alpha,alphaq_top=top,plev=plev,n=nT,L=L,Lsize=Lsize,dq=dq,W0=W0)

if __name__=='__main__':
    for q in [5,6,7]:
        minD=(10**9,None); cnt=0; negs=[]
        for m in range(2,9):
            for x in gen_depth(m,q):
                inv=inv_kunz(x,m,q)
                if inv['q']!=q: continue
                # need level q Apéry max; okay
                T=truncate_inv(inv)
                D=(inv['W0']-T['W0']) - (phi(q,inv['n'])-phi(q-1,T['n']))
                cnt+=1
                if D<minD[0]: minD=(D,(m,tuple(inv['p'][1:q]),inv['rho'],inv['n'],T['n'],inv['W0'],T['W0']))
                if D<0: negs.append((D,m,tuple(inv['p'][1:q]),inv['rho'],inv['n'],T['n']))
        print('q',q,'cnt',cnt,'minD',minD,'negs',len(negs),negs[:10])

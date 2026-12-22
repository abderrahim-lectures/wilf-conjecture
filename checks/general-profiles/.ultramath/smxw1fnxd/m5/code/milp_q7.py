import itertools, numpy as np
from fractions import Fraction
from math import comb, floor, ceil
from scipy.optimize import milp, LinearConstraint, Bounds
from code.ns import Phi, Bfun

def allowed_levels(r, b, lam, mu, q):
    """union over multisets type of length r from levels with b[u]>0 of possible target levels
    for alpha in [lam,mu); safe relaxed bounds with n1/m ignored."""
    supp=[u for u in range(1,q) if b[u]>0]
    levs=set()
    for comb_u in itertools.combinations_with_replacement(supp, r):
        S=sum(comb_u); n1=comb_u.count(1)
        c1=n1+1-r
        # t_min floor(S + c1 alpha) for alpha in [lam,mu): min over interval
        if c1>=0:
            tmin=floor(S + c1*lam)
        else:
            tmin=floor(S + c1*mu)
        # t_max ceil(S+r-(r-1)alpha)-1 max at lam
        tmax=ceil(S+r-(r-1)*lam)-1
        tmin=max(tmin,1); tmax=min(tmax,q)
        for j in range(tmin,tmax+1): levs.add(j)
    return levs

def build_milp(q,p,lam,mu,use_C=True,use_typecap=False):
    n=sum(p[1:q])
    b=[0]*(q); b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    # variables beta[(j,r)] for r=2..q, j=1..q
    vars=[]
    for r in range(2,q+1):
        levs=allowed_levels(r,b,lam,mu,q)
        for j in sorted(levs):
            vars.append((j,r))
    # Also fixed beta for r=1: b_j at level j
    idx={v:i for i,v in enumerate(vars)}
    Nv=len(vars)
    if Nv==0:
        const=Fraction(n*(q-1)*(n-1))-n*Lp-Phi(q,n)+lam*n
        return float(const),None
    # objective
    const=Fraction(n*(q-1)*(n-1))-n*Lp-Phi(q,n)+lam*n
    c=np.array([float(n*(q-j)-q + lam) for (j,r) in vars])
    A=[]; lb=[]; ub=[]
    # T_r <= B_r
    for r in range(2,q+1):
        row=np.zeros(Nv)
        for i,(j,rr) in enumerate(vars):
            if rr==r: row[i]=1
        A.append(row); lb.append(-np.inf); ub.append(float(Bfun(n,r)))
    # Macaulay bands
    def beta_coeff(j,r):
        if r==1:
            return {():0}  # handled separately
        row=np.zeros(Nv)
        if (j,r) in idx: row[idx[(j,r)]]=1
        return row
    def hvec(r,w):
        row=np.zeros(Nv)
        const_h=0.0
        for j in range(r, min(q,r+w-1)+1):
            if r==1:
                const_h += b[j]
            else:
                if (j,r) in idx: row[idx[(j,r)]]+=1
        return row,const_h
    def h1(w):
        return sum(b[j] for j in range(1,min(w,q-1)+1))
    for w in range(1,q):
        H1=h1(w)
        for r in range(2,q+1):
            if r==2:
                row,ch=hvec(2,w)
                # 2(h2) <= (H1+1)*H1
                A.append(2*row); lb.append(-np.inf); ub.append(float((H1+1)*H1 - 2*ch))
            else:
                rowr,chr_=hvec(r,w); rowp,chp=hvec(r-1,w)
                # r h_r - (H1+r-1) h_{r-1} <= 0
                A.append(r*rowr-(H1+r-1)*rowp); lb.append(-np.inf); ub.append(float((H1+r-1)*chp - r*chr_))
    # (C) constraints with binaries
    if use_C:
        # collect strata: r=1: levels j with b[j]>0, fixed value b[j]
        strata=[]  # (u,r, var_index or ('fix',val))
        for j in range(1,q):
            if b[j]>0: strata.append((j,1,None,b[j]))
        for i,(j,r) in enumerate(vars):
            strata.append((j,r,i,None))
        ns=len(strata)
        # binary y for each variable stratum (r>=2 vars); fixed r=1 y=1 constant
        # add binaries for vars only
        Ny=Nv
        # total vars = Nv continuous + Ny binaries
        # constraint: beta <= M*y -> beta - M y <=0
        M=float(sum(Bfun(n,r) for r in range(1,q+1))+10)
        A_milp=[]; lb_milp=[]; ub_milp=[]
        # copy existing rows padded
        for row,l,u in zip(A,lb,ub):
            A_milp.append(np.concatenate([row,np.zeros(Ny)])); lb_milp.append(l); ub_milp.append(u)
        for i in range(Nv):
            row=np.zeros(Nv+Ny); row[i]=1; row[Nv+i]=-M
            A_milp.append(row); lb_milp.append(-np.inf); ub_milp.append(0.0)
        # (C) for all pairs of strata
        for ia in range(ns):
            u,r,vi,fixa=strata[ia]
            for ib in range(ia,ns):
                v,s,vj,fixb=strata[ib]
                t=r+s
                if t>q+5: continue
                Bt=float(Bfun(n,t)) if t<=q+5 else 1e12
                # sum_{j=t}^{min(q,u+v-2)} beta_{j,t}
                row_base=np.zeros(Nv)
                const_left=0.0
                if t>=2:
                    for j in range(t, min(q,u+v-2)+1):
                        if (j,t) in idx: row_base[idx[(j,t)]]+=1.0
                # left = beta_a + beta_b -1 + sum
                # move const
                rhs=Bt+1.0
                # beta_a + beta_b terms
                # constant beta terms
                const_beta=0.0
                if r==1: const_beta += fixa
                if s==1: const_beta += fixb
                # binaries conditional on both positive:
                # if r>=2 and s>=2: need big-M: left <= Bt + M(2-y_a-y_b)
                # => beta terms + M*y_a + M*y_b <= Bt +1 +2M - const_beta
                if r>=2 and s>=2:
                    row=np.zeros(Nv+Ny)
                    row[:Nv]+=row_base
                    row[vi]+=1.0; row[vj]+=1.0
                    row[Nv+vi]+=M; row[Nv+vj]+=M
                    A_milp.append(row); lb_milp.append(-np.inf); ub_milp.append(rhs+2*M-const_beta)
                elif r==1 and s>=2:
                    # only one dynamic: if beta_b>0: fixa + beta_b -1 + sum <= Bt -> beta_b+sum <= Bt+1-fixa + M(1-y_b)
                    row=np.zeros(Nv+Ny)
                    row[:Nv]+=row_base; row[vj]+=1.0; row[Nv+vj]+=M
                    A_milp.append(row); lb_milp.append(-np.inf); ub_milp.append(rhs+M-const_beta-fixa)
                elif r==1 and s==1:
                    # both fixed: only valid if both positive (they are strata with b>0)
                    row=np.zeros(Nv+Ny)
                    row+=0; 
                    # constant inequality: fixa+fixb-1+sum(dynamic beta_{j,t}) <= Bt
                    # sum term may include variables: row_base already
                    A_milp.append(np.concatenate([row_base,np.zeros(Ny)])); lb_milp.append(-np.inf); ub_milp.append(Bt+1.0-fixa-fixb)
                else:
                    # r>=2, s==1
                    row=np.zeros(Nv+Ny)
                    row[:Nv]+=row_base; row[vi]+=1.0; row[Nv+vi]+=M
                    A_milp.append(row); lb_milp.append(-np.inf); ub_milp.append(rhs+M-const_beta)
        integrality=np.concatenate([np.zeros(Nv),np.ones(Ny)])
        bounds=Bounds(np.zeros(Nv+Ny), np.concatenate([np.full(Nv,np.inf),np.ones(Ny)]))
        A_milp=np.array(A_milp); lb_milp=np.array(lb_milp); ub_milp=np.array(ub_milp)
        c_full=np.concatenate([c,np.zeros(Ny)])
        res=milp(c_full,integrality=integrality,bounds=bounds,constraints=LinearConstraint(A_milp,lb_milp,ub_milp),options={'time_limit':30})
        if res.x is None: return None,res
        return float(const)+res.fun, (res,vars)
    else:
        from scipy.optimize import linprog
        res=linprog(c,A_ub=np.array(A),b_ub=np.array(ub),bounds=[(0,None)]*Nv,method='highs')
        if not res.success: return None,res
        return float(const)+res.fun,(res,vars)

if __name__=="__main__":
    tests=[[0,1,2,0,0,0,0],[0,2,1,1,0,0,0],[0,1,1,1,1,0,0]]
    from code.multiset_bound2 import breakpoints
    bps=breakpoints(7)
    for p in tests:
        best=None
        for lam,mu in zip(bps,bps[1:]):
            val,info=build_milp(7,p,lam,mu,use_C=True)
            if val is not None and (best is None or val<best[0]):
                best=(val,lam,mu,info)
        print(p,"best",None if best is None else (best[0],str(best[1]),str(best[2])))

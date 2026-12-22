from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement

def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)

class Strata:
    def __init__(self,m):
        self.m=m; self.n=m['n']; self.b=m['b']
        self.bv={}
        for i,(ti,j) in enumerate(m['vars']):
            r=m['types'][ti][0]
            self.bv.setdefault((r,j),[]).append(i)
        # all strata: primitive levels with b[u]>0, and decomposable strata with vars
        self.strata=[]
        for u in sorted(self.b):
            self.strata.append((u,1)) # primitive fixed
        for (r,u) in sorted(self.bv):
            self.strata.append((u,r))
        self.zidx={}
        if m.get('P',0):
            for k,(r,j) in enumerate(m['pairs']):
                self.zidx[(j,r)]=m['N']+k  # keyed level, degree
    def is_prim(self,s): return s[1]==1
    def size_expr(self,s):
        u,r=s
        if r==1: return {}, F(self.b[u])
        elif r>=2:
            d={i:F(1) for i in self.bv.get((r,u),[])}
            return d,F(0)
        else: return {},F(0)
    def beta_expr(self,r,j):
        return {i:F(1) for i in self.bv.get((r,j),[])}
    def B(self,r): return F(comb(self.n+r-2,r))
    def add_C2_rows(self,rows,refine=True,primitive_only=False):
        q=9; m=self.m; lam=m['lam']; mu=m['mu']
        strata=[x for x in self.strata if (self.is_prim(x) or not primitive_only)]
        Bt_cache={}
        for ia,s1 in enumerate(strata):
            for ib in range(ia,len(strata)):
                s2=strata[ib]
                u,r=s1; v,s=s2; t=r+s
                if t>q: continue
                U=u+v; k=2
                # excluded levels refined
                if refine:
                    lo_ex=ffloor(F(U)-F(k-1)*mu)  # j <= lo_ex-? floor(U-(k-1)mu)-1
                    # excluded j <= floor(...)-1
                    low_max=ffloor(F(U)-F(k-1)*mu)-1
                    high_min=fceil(F(U+k)-F(k-1)*lam)
                else:
                    low_max=U-k; high_min=U+k
                d={}; const=F(0)
                # |A1|+|A2|
                for ss in (s1,s2):
                    dd,cc=self.size_expr(ss); const+=cc
                    for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
                # outside beta
                for j in range(t,q+1):
                    if j<=low_max or j>=high_min:
                        for i,vv in self.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
                # condition on decomposable strata
                decs=[ss for ss in (s1,s2) if not self.is_prim(ss)]
                M=F(0)
                if decs:
                    # safe M: max LHS - RHS without slack
                    # sum of B_{r_i} + B_t + 10
                    M=sum(self.B(ss[1]) for ss in (s1,s2))+self.B(t)+F(10)
                nz=0
                for ss in decs:
                    z=self.zidx[(ss[0],ss[1])]
                    d[z]=d.get(z,F(0))+M; nz+=1
                # inequality const + d.x <= B_t +1 + nz*M
                rhs=self.B(t)+F(1)+F(nz)*M-const
                if d: rows.append((d,rhs))
                elif rhs<0: rows.append(({0:F(0)},rhs)) # infeasible constant? shouldn't
    def add_S1_rows(self,rows,refine=True,primitive_only=False):
        q=9; m=self.m; lam=m['lam']; mu=m['mu']
        b1=self.b.get(1,0)
        if b1<=0: return
        for s0 in self.strata:
            if primitive_only and not self.is_prim(s0): continue
            u,r=s0
            # A must nonempty; primitive always, decomposable conditional
            decs=[] if self.is_prim(s0) else [s0]
            for h in range(1,q-r+1):
                t=r+h
                if t>q: break
                d={}; const=F(0)
                dd,cc=self.size_expr(s0); const+=cc
                for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
                const+=F(h*b1-h)
                # levels not in [u+h, u+2h]; refine upper using lam?
                jlo=u+h; jhi=u+2*h
                if refine:
                    # upper j <= ceil(u+1+2h-(h+1)lam)-1
                    jhi2=fceil(F(u+1+2*h)-F(h+1)*lam)-1
                    jhi=min(jhi,jhi2)
                for j in range(t,q+1):
                    if j<jlo or j>jhi:
                        for i,vv in self.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
                M=F(0); nz=0
                if decs:
                    M=self.B(r)+self.B(t)+F(10)
                    for ss in decs:
                        z=self.zidx[ss]; d[z]=d.get(z,F(0))+M; nz+=1
                rhs=self.B(t)+F(nz)*M-const
                if d: rows.append((d,rhs))
                elif rhs<0: rows.append(({0:F(0)},rhs))
    def add_Ck_rows(self,rows,k=3,refine=True,primitive_only=True):
        q=9; m=self.m; lam=m['lam']; mu=m['mu']
        strata=[s for s in self.strata if (self.is_prim(s) or not primitive_only)]
        # combinations_with_replacement of strata
        for combi in combinations_with_replacement(strata,k):
            U=sum(s[0] for s in combi); t=sum(s[1] for s in combi)
            if t>q: continue
            low_max=ffloor(F(U)-F(k-1)*mu)-1 if refine else U-k
            high_min=fceil(F(U+k)-F(k-1)*lam) if refine else U+k
            d={}; const=F(0)
            for ss in combi:
                dd,cc=self.size_expr(ss); const+=cc
                for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
            for j in range(t,q+1):
                if j<=low_max or j>=high_min:
                    for i,vv in self.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
            decs=[ss for ss in combi if not self.is_prim(ss)]
            M=F(0); nz=0
            if decs:
                M=sum(self.B(ss[1]) for ss in combi)+self.B(t)+F(10)
                for ss in decs:
                    z=self.zidx[(ss[0],ss[1])]; d[z]=d.get(z,F(0))+M; nz+=1
            rhs=self.B(t)+F(k-1)+F(nz)*M-const
            if d: rows.append((d,rhs))
            elif rhs<0: rows.append(({0:F(0)},rhs))

def add_one_dec_Ck_rows(sr, rows, kmax=9, refine=True):
    """Unconditional rows: one decomposable stratum + (k-1) primitive strata,
    valid when c_prim <= k-1 (so the conditional (C_k^pm) row is also valid
    when the decomposable stratum is empty)."""
    q=9; m=sr.m; lam=m['lam']; mu=m['mu']
    prim=[s for s in sr.strata if sr.is_prim(s)]
    decs=[s for s in sr.strata if not sr.is_prim(s)]
    for sd in decs:
        ud,rd=sd
        for k in range(2,kmax+1):
            for combi in combinations_with_replacement(prim,k-1):
                cprim=sum(sr.b[s[0]] for s in combi)
                if cprim>k-1: continue
                U=sum(s[0] for s in combi)+ud
                t=sum(s[1] for s in combi)+rd
                if t>q: continue
                low_max=ffloor(F(U)-F(k-1)*mu)-1 if refine else U-k
                high_min=fceil(F(U+k)-F(k-1)*lam) if refine else U+k
                d={}; const=F(0)
                dd,cc=sr.size_expr(sd); const+=cc
                for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
                for ss in combi:
                    dd,cc=sr.size_expr(ss); const+=cc
                    for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
                for j in range(t,q+1):
                    if j<=low_max or j>=high_min:
                        for i,vv in sr.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
                rhs=sr.B(t)+F(k-1)-const
                if d: rows.append((d,rhs))

def add_one_dec_all_rows(sr, rows, kmax=9, refine=True):
    """Unconditional rows with one decomposable stratum and primitives:
    (C_k^pm) gives |A|+outside <= B_t + max(0,k-1-c_prim);
    (S1) with h level-1 primitives gives |A|+outside <= B_t."""
    q=9; m=sr.m; lam=m['lam']; mu=m['mu']
    prim=[s for s in sr.strata if sr.is_prim(s)]
    decs=[s for s in sr.strata if not sr.is_prim(s)]
    b1=sr.b.get(1,0)
    for sd in decs:
        ud,rd=sd
        # C_k one dec
        for k in range(2,kmax+1):
            for combi in combinations_with_replacement(prim,k-1):
                cprim=sum(sr.b[s[0]] for s in combi)
                U=sum(s[0] for s in combi)+ud
                t=sum(s[1] for s in combi)+rd
                if t>q: continue
                low_max=ffloor(F(U)-F(k-1)*mu)-1 if refine else U-k
                high_min=fceil(F(U+k)-F(k-1)*lam) if refine else U+k
                d={}; const=F(0)
                dd,cc=sr.size_expr(sd); const+=cc
                for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
                # primitive constants not needed in d but RHS formula uses cprim
                for j in range(t,q+1):
                    if j<=low_max or j>=high_min:
                        for i,vv in sr.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
                rhs=sr.B(t)+F(max(0,k-1-cprim))-const
                if d: rows.append((d,rhs))
        # S1 one dec, h level1 primitives
        if b1>0:
            for h in range(1,q-rd+1):
                t=rd+h
                if t>q: break
                u=ud
                jlo=u+h; jhi=u+2*h
                if refine:
                    jhi=min(jhi,fceil(F(u+1+2*h)-F(h+1)*lam)-1)
                d={}; const=F(0)
                dd,cc=sr.size_expr(sd); const+=cc
                for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
                for j in range(t,q+1):
                    if j<jlo or j>jhi:
                        for i,vv in sr.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
                rhs=sr.B(t)-const
                if d: rows.append((d,rhs))

def add_one_dec_repeated_rows(sr, rows, kmax=9, refine=True):
    """Unconditional rows with one distinct decomposable stratum repeated a>=1 times
    plus primitive strata.  If the dec stratum is empty, outside<=B_t; otherwise
    (C_k^pm) gives the conditional bound."""
    q=9; m=sr.m; lam=m['lam']; mu=m['mu']
    prim=[s for s in sr.strata if sr.is_prim(s)]
    decs=[s for s in sr.strata if not sr.is_prim(s)]
    for sd in decs:
        ud,rd=sd
        for a in range(1, q//rd + 1):
            if a*rd>q: break
            # choose k total with k-a primitives
            for k in range(a+1, kmax+1):
                np_=k-a
                if np_<0: continue
                if np_==0: continue
                for combi in combinations_with_replacement(prim,np_):
                    cprim=sum(sr.b[s[0]] for s in combi)
                    U=a*ud+sum(s[0] for s in combi)
                    t=a*rd+sum(s[1] for s in combi)
                    if t>q: continue
                    low_max=ffloor(F(U)-F(k-1)*mu)-1 if refine else U-k
                    high_min=fceil(F(U+k)-F(k-1)*lam) if refine else U+k
                    d={}; const=F(0)
                    dd,cc=sr.size_expr(sd); const+=cc
                    for i,vv in dd.items(): d[i]=d.get(i,F(0))+F(a)*vv
                    for j in range(t,q+1):
                        if j<=low_max or j>=high_min:
                            for i,vv in sr.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
                    rhs=sr.B(t)+F(max(0,k-1-cprim))-const
                    if d: rows.append((d,rhs))

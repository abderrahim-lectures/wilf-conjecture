"""Fast exact base-CNF builders (same semantics as m2 sat_exist/sat_slackk)."""
from collections import Counter
import sat_realise as sr
from pysat.card import CardEnc, EncType

class CNFFast:
    __slots__=('nv','clauses')
    def __init__(self):
        self.nv=0; self.clauses=[]
    def newvar(self):
        self.nv+=1; return self.nv
    def add(self,cl):
        self.clauses.append(cl)
    def at_most(self,lits,k):
        if k<0:
            self.clauses.append([]); return
        if k>=len(lits): return
        enc=CardEnc.atmost(lits=lits,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
        self.nv=max(self.nv,enc.nv); self.clauses.extend(enc.clauses)
    def at_least(self,lits,k):
        if k<=0: return
        if k>len(lits):
            self.clauses.append([]); return
        enc=CardEnc.atleast(lits=lits,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
        self.nv=max(self.nv,enc.nv); self.clauses.extend(enc.clauses)
    def exactly(self,lits,k):
        self.at_most(lits,k); self.at_least(lits,k)

def _prepare(m,q,rho,lm):
    rstar,eps=sr.rho_params(m,rho)
    levels=sorted(lm)
    return rstar,eps,levels

def build_base_fast(m,q,rho,lm,n,pq=1):
    """Exact copy of sat_exist.build_cnf_exist with CNFFast and inlined kappa."""
    rstar,eps,levels=_prepare(m,q,rho,lm)
    if sum(lm.values())!=m-1: raise ValueError('level counts sum')
    p1ap=lm.get(1,0); rem=n-(p1ap+1)
    cnf=CNFFast(); X={}; dom={}; Xrow={}
    for r in range(1,m):
        minlev=1+eps[r]
        d=[v for v in levels if minlev<=v<=q]
        if r==rstar: d=[v for v in d if v==q]
        if not d: return None
        dom[r]=d
        row={}
        for v in d:
            cnf.nv+=1; X[(r,v)]=cnf.nv; row[v]=cnf.nv
        Xrow[r]=row
        lits=[row[v] for v in d]
        cnf.at_least(lits,1); cnf.at_most(lits,1)
    for v in levels:
        lits=[X[(r,v)] for r in range(1,m) if v in Xrow[r]]
        if len(lits)<lm[v]: return None
        cnf.exactly(lits,lm[v])
    # precompute kappa table and pairs
    eps_l=eps
    pairs=[]
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            delta=1 if r+s>=m else 0
            kap=eps_l[t]+delta-eps_l[r]-eps_l[s]
            pairs.append((r,s,t,kap))
    domset={t:set(dom[t]) for t in range(1,m)}
    clauses=cnf.clauses
    # Kunz inequalities
    for r,s,t,kap in pairs:
        dr=dom[r]; ds=dom[s]; dt=dom[t]
        if r==s:
            for u in dr:
                lim=u+u+kap
                Xru=Xrow[r][u]
                # forbid w > lim
                for w in dt:
                    if w>lim:
                        clauses.append([-Xru,-Xrow[t][w]])
        else:
            for u in dr:
                Xru=Xrow[r][u]; lim0=u+kap
                for v in ds:
                    lim=lim0+v
                    if lim>=dt[-1]: continue
                    Xsv=Xrow[s][v]
                    for w in dt:
                        if w>lim:
                            clauses.append([-Xru,-Xsv,-Xrow[t][w]])
    # Dec / T encoding
    Dec={}
    for t in range(1,m):
        cnf.nv+=1; Dec[t]=cnf.nv
    terms={t:[] for t in range(1,m)}
    for r,s,t,kap in pairs:
        dr=dom[r]; ds=dom[s]
        rowr=Xrow[r]; rows=Xrow[s]; domt=domset[t]
        dtrow=Xrow[t]
        if r==s:
            for u in dr:
                w=u+u+kap
                if w not in domt: continue
                Xru=rowr[u]; Xtw=dtrow[w]
                # conj = [Xru, Xtw] if t!=r else [Xru]; t==r impossible? t=(2r)%m can equal r only r=0; so t!=r
                nv=cnf.nv+1; cnf.nv=nv; T=nv; terms[t].append(T)
                # T -> Xru, T -> Xtw, (Xru & Xtw)->T, T->Dec
                clauses.append([-T,Xru]); clauses.append([-T,Xtw])
                clauses.append([-Xru,-Xtw,T])
                clauses.append([-T,Dec[t]])
        else:
            for u in dr:
                Xru=rowr[u]
                for v in ds:
                    w=u+v+kap
                    if w not in domt: continue
                    Xsv=rows[v]; T_cand=None
                    nv=cnf.nv+1; cnf.nv=nv; T=nv; terms[t].append(T)
                    # conj lits: Xru, Xsv, and Xtw if t!=r and t!=s
                    clauses.append([-T,Xru]); clauses.append([-T,Xsv])
                    conj=[Xru,Xsv]
                    if t!=r and t!=s:
                        Xtw=dtrow[w]; clauses.append([-T,Xtw]); conj.append(Xtw)
                    clauses.append([-lit for lit in conj]+[T])
                    clauses.append([-T,Dec[t]])
    for t in range(1,m):
        clauses.append([-Dec[t]]+terms[t])
    # Z vars and primitive cardinalities
    Z={}
    for r in range(1,m):
        for v in dom[r]:
            cnf.nv+=1; z=cnf.nv; Z[(r,v)]=z; x=Xrow[r][v]
            clauses.append([-z,x]); clauses.append([-z,-Dec[r]]); clauses.append([z,-x,Dec[r]])
    mid=[Z[(r,v)] for r in range(1,m) for v in dom[r] if 2<=v<=q-1]
    ql=[Z[(r,v)] for r in range(1,m) for v in dom[r] if v==q]
    if rem<0 or rem>len(mid): return None
    cnf.exactly(mid,rem)
    if pq<0 or pq>len(ql): return None
    cnf.exactly(ql,pq)
    return cnf,X,dom,rstar,eps

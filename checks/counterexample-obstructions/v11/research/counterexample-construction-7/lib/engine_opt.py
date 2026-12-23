"""Engine optimization prototypes for q=9 p_q=1 Delta=43 residual calls.

Imports the m2 exact encodings (sat_realise/sat_exist/sat_slackk) and replaces
the per-allocation gated sequential-counter constraints by one shared unary
count-er per (level, H-literals) with selector-gated equality at the output.
Equisatisfiable with m2 sat_alloc.solve_call_single with identical semantics.
"""
import sat_realise as sr
import sat_exist as se
import sat_slackk as sk
from pysat.card import CardEnc, EncType

class CNF2:
    """Thin builder without per-clause set/sort overhead (clauses as lists)."""
    __slots__=('nv','clauses')
    def __init__(self,nv=0,clauses=None):
        self.nv=nv; self.clauses=[] if clauses is None else clauses
    def newvar(self):
        self.nv+=1; return self.nv
    def add(self,cl):
        self.clauses.append(cl)

def unary_counter(clauses, lits, Kmax, nv):
    """Add full-equivalence unary counter S[i][j] (>=j of first i), j<=Kmax.
    Returns (S, nv) where S[(i,j)] is a literal (positive var, or existing lit
    for i=1,j=1 if we alias x1).
    """
    n=len(lits)
    K=min(Kmax,n)
    S={}
    if K<=0:
        return S,nv
    # i=1
    S[(1,1)]=lits[0]
    for i in range(2,n+1):
        xi=lits[i-1]
        for j in range(1,min(i,K)+1):
            # A = S[i-1][j] if j<=i-1 else None
            # B = S[i-1][j-1] if j-1>=1 else True
            A=S.get((i-1,j))
            B=True if j==1 else S.get((i-1,j-1))
            nv+=1; C=nv; S[(i,j)]=C
            # C -> A or xi
            cl=[-C, xi]
            if A is not None: cl.append(A)
            clauses.append(cl)
            # C -> A or B
            if B is not True:
                cl=[-C, B]
                if A is not None: cl.append(A)
                clauses.append(cl)
            # xi and B -> C
            cl=[-xi, C]
            if B is not True: cl.append(-B)
            clauses.append(cl)
            # A -> C
            if A is not None:
                clauses.append([-A, C])
    return S,nv

def add_shared_alloc_gates(clauses, X, lm, rstar, m, allocs, nv):
    """Add shared unary counters for H-level counts and selector equality gates.
    Returns (sels, nv). Adds OR(selectors) clause."""
    levels=sorted(lm)
    sels=[]
    # Precompute H lits per level
    Hlits={}
    for v in levels:
        Hlits[v]=[X[(r,v)] for r in range(rstar+1,m) if (r,v) in X]
    # Determine needed thresholds and whether fixed
    # First collect selector vars (one per alloc)
    for hd in allocs:
        nv+=1; sels.append(nv)
    for v in levels:
        lits=Hlits[v]
        vals=set(hd.get(v,0) for hd in allocs)
        if len(vals)==1:
            need=next(iter(vals))
            if need<0 or need>len(lits):
                clauses.append([]) # impossible
                continue
            if need>0:
                enc=CardEnc.atleast(lits=lits,bound=need,top_id=nv,encoding=EncType.seqcounter)
                nv=max(nv,enc.nv); clauses.extend(enc.clauses)
            if need<len(lits):
                enc=CardEnc.atmost(lits=lits,bound=need,top_id=nv,encoding=EncType.seqcounter)
                nv=max(nv,enc.nv); clauses.extend(enc.clauses)
        else:
            maxh=max(vals)
            needmax=max((h+1 if h<len(lits) else h) for h in vals)
            # cap by len(lits)
            K=min(max(needmax, maxh), len(lits))
            if K<=0:
                # all counts zero: force all lits false
                for x in lits: clauses.append([-x])
                # still gates for selectors are vacuous
                continue
            S,nv=unary_counter(clauses,lits,K,nv)
            for hd,sel in zip(allocs,sels):
                h=hd.get(v,0)
                if h<0 or h>len(lits):
                    clauses.append([-sel]); continue
                if h>0:
                    # s -> S[n,h]
                    if (len(lits),h) in S:
                        clauses.append([-sel,S[(len(lits),h)]])
                    else:
                        # h>K (shouldn't happen) -> unsat if sel
                        clauses.append([-sel])
                if h<len(lits):
                    j=h+1
                    if (len(lits),j) in S:
                        clauses.append([-sel,-S[(len(lits),j)]])
                    # else j>K cannot be true? but if j>K and count could >=j: K=max need; should include h+1<=K
    if sels:
        clauses.append(list(sels))
    return sels,nv

def solve_call_opt(m,q,rho,lm,n,pq,aq,slack,allocs,solver_name='glucose42',slack_max=4,encoding='shared'):
    if slack<=slack_max:
        built=sk.build_cnf_slackk(m,q,rho,lm,n,pq=pq,slack=slack)
    else:
        built=se.build_cnf_exist(m,q,rho,lm,n,pq=pq)
    if built is None: return 'empty',None
    cnf,X=built[0],built[1]
    clauses=list(cnf.clauses); nv=cnf.nv
    rstar=m-1-rho
    if encoding=='shared':
        sels,nv=add_shared_alloc_gates(clauses,X,lm,rstar,m,allocs,nv)
    else:
        from sat_alloc import _add_exactly_gated
        sels=[]
        for hd in allocs:
            nv+=1; sel=nv; sels.append(sel)
            for v in sorted(lm):
                lits=[X[(r,v)] for r in range(rstar+1,m) if (r,v) in X]
                nv=_add_exactly_gated(clauses,lits,hd.get(v,0),sel,nv)
        if sels: clauses.append(list(sels))
    from pysat.solvers import Solver
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        if s.solve():
            return 'sat_model',(s.get_model(),built,allocs)
        return 'unsat',None

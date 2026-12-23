import json,sys,time,random
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import auglp as au, exact_certs2 as ec
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import sympy as sp
base='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/'
rem=json.load(open(base+'certs/remaining_open_after_m8.json'))
cf=json.load(open('aug_cellfree_results.json'))
jobs=[]
for r in rem:
    k=(r['q'],r['n'],tuple(r['p']))
    cfv=[x for x in cf if (x['q'],x['n'],tuple(x['p']))==k]
    if cfv and cfv[0]['ok']: jobs.append(r)

def build_affine(nm, mi, me, xsol, tol_mu=1e-9):
    N=nm['N']; nr=len(nm['rows']); ne=len(nm['eqs'])
    sel_mu=[i for i,v in enumerate(mi) if abs(v)>tol_mu]
    sel_nu=[j for j,v in enumerate(me) if abs(v)>tol_mu]
    pos=[k for k in range(N) if xsol[k]>1e-8]
    unknowns=[('mu',i) for i in sel_mu]+[('nu',j) for j in sel_nu]
    U=len(unknowns); uidx={u:t for t,u in enumerate(unknowns)}
    M=[]; rhs=[]
    for k in pos:
        row=[sp.Rational(0)]*U
        for i in sel_mu:
            d,ub=nm['rows'][i]
            if k in d:
                v=d[k]; row[uidx[('mu',i)]]=sp.Rational(v.numerator,v.denominator)
        for j in sel_nu:
            d,ub=nm['eqs'][j]
            if k in d:
                v=d[k]; row[uidx[('nu',j)]]=sp.Rational(v.numerator,v.denominator)
        M.append(row); rhs.append(sp.Rational(nm['c'][k].numerator,nm['c'][k].denominator))
    aug=sp.Matrix(M).row_join(sp.Matrix(rhs))
    rref,piv=aug.rref()
    assert U not in piv
    free=[j for j in range(U) if j not in piv]
    part=[F(0)]*U
    for ri,pcol in enumerate(piv):
        part[pcol]=F(int(rref[ri,U].p),int(rref[ri,U].q))
    V=[]
    for fj in free:
        vec=[F(0)]*U; vec[fj]=F(1)
        for ri,pcol in enumerate(piv):
            val=-rref[ri,fj]; vec[pcol]=F(int(val.p),int(val.q))
        V.append(vec)
    d=len(free)
    # inequalities in t: for each primal var k, A_k t <= c_k - acc_part_k
    # compute acc_part and coeff vector for each k
    ineq=[]; ineq_names=[]
    # helper expression of dual contraction for var k
    def ex(k):
        acc=[F(0)]*(d+1)
        for ii,i in enumerate(sel_mu):
            for dsrc,ub in [nm['rows'][i]]:
                if k in dsrc:
                    a=F(dsrc[k])
                    acc[0]+=a*part[ii]
                    for jj in range(d): acc[jj+1]+=a*V[jj][ii]
        for jj2,j in enumerate(sel_nu):
            dsrc,ub=nm['eqs'][j]
            if k in dsrc:
                a=F(dsrc[k]); idx=len(sel_mu)+jj2
                acc[0]+=a*part[idx]
                for jj in range(d): acc[jj+1]+=a*V[jj][idx]
        return acc
    for k in range(N):
        acc=ex(k)
        b=nm['c'][k]-acc[0]
        coeff=[acc[jj+1] for jj in range(d)]
        ineq.append((coeff,b)); ineq_names.append(('var',k))
    # mu_i <=0 for selected rows: part + V t <=0
    for ii,i in enumerate(sel_mu):
        b=-part[ii]
        coeff=[V[jj][ii] for jj in range(d)]
        ineq.append((coeff,b)); ineq_names.append(('mu',i))
    return dict(sel_mu=sel_mu,sel_nu=sel_nu,unknowns=unknowns,part=part,V=V,d=d,
                ineq=ineq,ineq_names=ineq_names)

def make_dual(aff,t):
    d=aff['d']; sol=aff['part'][:]
    for j in range(d):
        for tt in range(len(sol)): sol[tt]+=aff['V'][j][tt]*t[j]
    mu=[[i,int(sol[aff['unknowns'].index(('mu',i))].numerator),
         int(sol[aff['unknowns'].index(('mu',i))].denominator)]
        for i in aff['sel_mu'] if sol[aff['unknowns'].index(('mu',i))]!=0]
    nu=[[j,int(sol[aff['unknowns'].index(('nu',j))].numerator),
         int(sol[aff['unknowns'].index(('nu',j))].denominator)]
        for j in aff['sel_nu'] if sol[aff['unknowns'].index(('nu',j))]!=0]
    return mu,nu

def exact_vertex_from_active(aff, active_idx, d):
    # select d independent active rows, solve exact
    rows=[]; rhs=[]
    piv=[]
    for idx in active_idx:
        coeff,b=aff['ineq'][idx]
        # test independence via sympy? do incremental rational rank
        rows.append((coeff,b))
    if len(rows)<d: return None
    A=sp.Matrix([[sp.Rational(c.numerator,c.denominator) for c in coeff] for coeff,b in rows])
    bb=sp.Matrix([sp.Rational(b.numerator,b.denominator) for coeff,b in rows])
    # gauss_jordan solve; if consistent and unique
    try:
        sol,params=A.gauss_jordan_solve(bb)
        if params.shape[0]==0:
            t=[F(int(sol[i].p),int(sol[i].q)) for i in range(d)]
            return t
    except Exception:
        return None
    return None

def find_feasible_t(aff, nm, tries=8):
    d=aff['d']; ineq=aff['ineq']
    if d==0:
        t=[]
        # check
        for coeff,b in ineq:
            if b<0: return None
        return []
    A=np.array([[float(c) for c in coeff] for coeff,b in ineq])
    b=np.array([float(b) for coeff,b in ineq])
    # try random objectives
    rng=random.Random(12345)
    for attempt in range(tries):
        if attempt==0:
            obj=np.zeros(d); 
            # min 0 gives perhaps interior; instead maximize min slack (Chebyshev)
            # variables t(d), eps ; maximize eps => minimize -eps; constraints A t + eps <= b
            A2=np.hstack([A,np.ones((len(b),1))])
            c2=np.zeros(d+1); c2[-1]=-1
            bnds=[(None,None)]*d+[(0,None)]
            res=linprog(c2,A_ub=A2,b_ub=b,bounds=bnds,method='highs')
            if res.success:
                for den in (10**3,10**4,10**5,10**6,10**7,10**8,10**9,10**10,10**12,10**15):
                    tq=[F(float(x)).limit_denominator(den) for x in res.x[:d]]
                    ok=all(sum(coeff[j]*tq[j] for j in range(d))<=bb for coeff,bb in ineq)
                    if ok: return tq
            # continue to vertex attempts
        g=np.array([rng.uniform(-1,1) for _ in range(d)])
        res=linprog(g,A_ub=A,b_ub=b,bounds=[(None,None)]*d,method='highs')
        if not res.success: continue
        tstar=res.x
        slacks=b-A@tstar
        active=sorted(range(len(b)), key=lambda i: slacks[i])[:d+5]
        active=[i for i in active if slacks[i]<1e-5]
        if len(active)<d: continue
        # try subsets by exact rref to find unique solution: pick first d independent using float? use sympy
        # build all active rows and solve; try dropping redundant
        for start in range(0,max(1,len(active)-d+1)):
            sub=active[start:start+d+5]
            # find subset of d independent rows via float QR? simpler loop combinations if few
            import itertools
            found=False
            if len(sub)>8: sub=sub[:8]
            for comb in itertools.combinations(sub,d):
                t=exact_vertex_from_active(aff,comb,d)
                if t is None: continue
                if all(sum(coeff[j]*t[j] for j in range(d))<=bb for coeff,bb in ineq):
                    return t
            if found: break
    return None

def recover_feasible(nm, mi, me, xsol):
    aff=build_affine(nm,mi,me,xsol)
    t=find_feasible_t(aff,nm)
    if t is None:
        return None,aff
    mu,nu=make_dual(aff,t)
    lb=ec.verify_dual_nonneg(nm,mu,nu)
    return (mu,nu,lb,aff['d']),aff


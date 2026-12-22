import sys, time, numpy as np
from fractions import Fraction as F
from math import comb
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
sys.path.insert(0,'.scratch')
from refined_model import build_refined_12, cell_list, ffloor, fceil

def add_carry_activity(m,b1,b2):
    N=m['N']; k=b1+b2
    # columns: x 0..N-1, alpha=N, y=N+1..N+k,
    # then for each subtype: u_j for j in J (lo..q plus bucket if tmax>q), w_j same
    alpha_col=N; y0=N+1; cur=N+1+k
    # map (ti,j)->x index
    xidx={}
    for vi,(ti,j) in enumerate(m['vars']): xidx[(ti,j)]=vi
    # Determine U levels per subtype: from its window lo to q; if tmax>q include 'B' bucket level range [q+1, tmax]
    # Need tmax (unclipped); recompute using lam/mu? m stores lam,mu,is_open; subtype stores S,r,n1,n2,lo,hi
    lam,mu=m['lam'],m['mu']
    u_info=[]  # (ti, j_or_None_bucket, u_col, w_col, low, high)
    rows=[]
    # copy base rows
    for d,u0 in m['rows']: rows.append((dict(d),u0))
    # alpha bounds, y bounds
    rows.append(({alpha_col:-1}, -lam)); rows.append(({alpha_col:1}, mu))
    for i in range(k):
        rows.append(({y0+i:-1}, F(0))); rows.append(({y0+i:1}, F(1)))
    by_t={}
    for vi,(ti,j) in enumerate(m['vars']): by_t.setdefault(ti,[]).append((vi,j))
    # for all subtypes including those with no x vars? subtypes list only includes those with lo<=hi; if no vars, it can still have sum at some level but no x; however such subtype can't be Apéry in q; but its Φ still exists; no x so no need activity? It might matter? If no x vars, constraints on Φ not needed for x, so skip.
    for ti,lst in by_t.items():
        T=m['subtypes'][ti]; r=T['r']; S=T['S']; ct=T['ct']
        lo=T['lo']; hi=T['hi']
        # tmax unclipped:
        tmax=S+fceil(F(r)-F(r-1)*lam)-1
        J=list(range(lo,q_global+1)) if False else list(range(lo,10))
        # Note hi<=9; J should include lo..min(9,tmax); add bucket if tmax>9
        J=[j for j in range(lo,10) if j<=tmax]
        bucket = tmax>9
        levels=[(j, False) for j in J] + ([('B',True)] if bucket else [])
        # add u,w columns
        entries=[]
        for jj,isb in levels:
            ucol=cur; wcol=cur+1; cur+=2
            if isb:
                low=F(10-S)   # level>=10 => Phi>=10-S
                high=F(r+1)   # upper bound on Phi: sum y <= r, -(r-1)alpha <=... use M
                # widen high to 2r+2 safe
                high=F(2*r+2)
            else:
                low=F(jj-S); high=F(jj-S+1)
            entries.append((jj,isb,ucol,wcol,low,high))
        # sum u =1
        rows.append(({e[2]:F(1) for e in entries},F(1)))
        rows.append(({e[2]:F(-1) for e in entries},F(-1)))
        # w bounds and sum w = Phi
        dsum={}
        for jj,isb,ucol,wcol,low,high in entries:
            # w >= low*u -> low*u - w <=0
            rows.append(({ucol:low, wcol:F(-1)},F(0)))
            # w <= high*u -> w - high*u <=0
            rows.append(({wcol:F(1), ucol:-high},F(0)))
            dsum[wcol]=dsum.get(wcol,0)+1
        for idx,cnt in enumerate(ct):
            if cnt: dsum[y0+idx]=dsum.get(y0+idx,0)-cnt
        dsum[alpha_col]=dsum.get(alpha_col,0)+(r-1)
        rows.append((dsum,F(0)))
        rows.append(({kk:-vv for kk,vv in dsum.items()},F(0)))
        # x_{ti,j} <= u_{ti,j}: x - u <=0
        for vi,j in lst:
            # find u for level j
            ucol=None
            for jj,isb,uc,wc,low,high in entries:
                if not isb and jj==j: ucol=uc; break
            if ucol is None: raise RuntimeError(('no u for level',ti,j,lo,tmax))
            rows.append(({vi:F(1), ucol:F(-1)},F(0)))
    TOT=cur
    c=[F(0)]*TOT
    for i,x in enumerate(m['c']): c[i]=x
    return dict(m=m,rows=rows,c=c,N=TOT,const=m['const'])

q_global=9

def solve(mm):
    rows=mm['rows']; N=mm['N']; M=len(rows)
    data=[]; ri=[]; ci=[]; ub=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            if v!=0: ri.append(i); ci.append(k); data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(M,N))
    bounds=[(0,1) if k<mm['m']['N'] else (None,None) for k in range(N)]
    res=linprog(np.array([float(x) for x in mm['c']]),A_ub=A,b_ub=ub,bounds=bounds,method='highs')
    if not res.success: return None
    return float(mm['const'])+res.fun

if __name__=='__main__':
    for b1,b2 in [(1,1),(2,1),(1,2),(3,1),(2,2)]:
        for lam,mu,op in [('0','1/8',True),('0','0',False),('1/7','1/7',False)]:
            m=build_refined_12(b1,b2,F(lam),F(mu),op,with_order=False)
            t=time.time(); mm=add_carry_activity(m,b1,b2); v=solve(mm)
            print(b1,b2,lam,mu,op,'N',mm['N'],'rows',len(mm['rows']),'LP',None if v is None else round(v,4),'t',round(time.time()-t,2),flush=True)

import sys, time, numpy as np
from fractions import Fraction as F
from math import comb
sys.path.insert(0,'.scratch')
from refined_supp12 import build_refined_12, cell_list

def add_carry_sound(m,b1,b2,M=25,use_order=None):
    N=m['N']; k=b1+b2
    # columns: x 0..N-1, alpha=N, y=N+1..N+k, w=N+1+k..N+k+N-1, s=N+1+k+N..+len(subtypes)-1
    alpha_col=N; y0=N+1; w0=N+1+k; s0=w0+N
    T=len(m['subtypes']); TOT=s0+T
    c=[F(0)]*TOT
    for i,x in enumerate(m['c']): c[i]=x
    rows=[]
    for d,u in m['rows']: rows.append((dict(d),u))
    lam,mu=m['lam'],m['mu']
    rows.append(({alpha_col:-1}, -lam)); rows.append(({alpha_col:1}, mu))
    for i in range(k):
        rows.append(({y0+i:-1}, F(0)))   # -y<=0 (y>=0)
        rows.append(({y0+i:1}, F(1)))    # y<=1
    by_t={}
    for vi,(ti,j) in enumerate(m['vars']): by_t.setdefault(ti,[]).append((vi,j))
    for ti,lst in by_t.items():
        Tp=m['subtypes'][ti]; r=Tp['r']; S=Tp['S']; ct=Tp['ct']
        # Phi = sum ct*y - (r-1)alpha ; eq sum w + s - Phi = 0
        base={}
        for vi,j in lst:
            d={w0+vi: F(1)}
            # w bounds: (j-S)x <= w <= (j-S+1)x
            rows.append(({w0+vi:F(1), vi:F(-(j-S+1))}, F(0))) # w - (j-S+1)x <=0
            rows.append(({w0+vi:F(-1), vi:F(j-S)}, F(0)))      # -w + (j-S)x <=0
        d={}
        for vi,j in lst: d[w0+vi]=d.get(w0+vi,0)+1
        d[s0+ti]=d.get(s0+ti,0)+1
        for idx,cnt in enumerate(ct):
            if cnt: d[y0+idx]=d.get(y0+idx,0)-cnt
        d[alpha_col]=d.get(alpha_col,0)+(r-1)
        rows.append((d,F(0)))
        rows.append(({kk:-vv for kk,vv in d.items()},F(0)))
        # slack bounds |s| <= M(1 - sum x)
        d={s0+ti:F(1)}
        for vi,j in lst: d[vi]=d.get(vi,0)+M
        rows.append((d,F(M)))
        d={s0+ti:F(-1)}
        for vi,j in lst: d[vi]=d.get(vi,0)+M
        rows.append((d,F(M)))
    return dict(m=m,rows=rows,c=c,N=TOT,const=m['const'],alpha_col=alpha_col,y0=y0,w0=w0,s0=s0)

def solve_fixed(mm, fixed, method='highs'):
    from scipy.sparse import csr_matrix
    rows=mm['rows']; N=mm['N']; M=len(rows)
    data=[]; ri=[]; ci=[]
    ub=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            if v!=0:
                ri.append(i); ci.append(k); data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(M,N))
    XN=mm['m']['N']
    bounds=[]
    for k in range(N):
        if k in fixed:
            v=fixed[k]; bounds.append(v if isinstance(v,tuple) else (v,v))
        elif k<XN: bounds.append((0,1))
        else: bounds.append((None,None))
    res=__import__('scipy.optimize',fromlist=['linprog']).linprog(np.array([float(x) for x in mm['c']]),A_ub=A,b_ub=ub,bounds=bounds,method=method)
    if not res.success: return None,None
    return float(mm['const'])+res.fun, res.x

if __name__=='__main__':
    for b1,b2 in [(1,1),(1,2)]:
        for lam,mu,op in [('0','1/8',True),('1/7','1/7',False),('0','0',False)]:
            m=build_refined_12(b1,b2,F(lam),F(mu),op)
            mm=add_carry_sound(m,b1,b2)
            t=time.time(); v,x=solve_fixed(mm,{})
            print(b1,b2,lam,mu,op,'N',mm['N'],'rows',len(mm['rows']),'LP',None if v is None else round(v,4),'time',round(time.time()-t,2),flush=True)

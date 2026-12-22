import sys, time, heapq
sys.path.insert(0,'scripts')
import bb_test
import numpy as np

def solve_node(m,ineq,bounds):
    return bb_test.solve_lp(m,bounds[0],bounds[1]) if False else None

def make_solver(m):
    N=len(m['c']); rows0=m['rows']
    c=np.array([float(x) for x in m['c']]); const=float(m['const'])
    caps=[float(m['types'][ti][2]) for ti,j in m['vars']]
    def solve(extra_rows, lbd, ubd):
        rows=rows0+extra_rows
        M=len(rows); A=np.zeros((M,N)); b=np.zeros(M)
        for i,(d,u) in enumerate(rows):
            for k,v in d.items(): A[i,k]=float(v)
            b[i]=float(u)
        bnds=[]
        for i in range(N):
            l=lbd.get(i,0.0); u=ubd.get(i,None)
            bnds.append((l,u))
        from scipy.optimize import linprog
        res=linprog(c,A_ub=A,b_ub=b,bounds=bnds,method='highs')
        if not res.success: return None,None
        return const+res.fun,res.x
    return solve

def bb_best(m,maxnodes=1000,verbose=False):
    N=m['N']; P=m['P']; TOT=len(m['c'])
    caps=[float(m['types'][ti][2]) for ti,j in m['vars']]
    solver=make_solver(m)
    if 'agg' not in m:
        from collections import defaultdict
        agg=[]
        for j in range(2,10):
            d={i:1 for i,(ti,jj) in enumerate(m['vars']) if jj==j}
            if d: agg.append(('b',(j,),d,sum(m['types'][ti][2] for ti,jj in m['vars'] if jj==j)))
        bv=defaultdict(dict)
        for i,(ti,jj) in enumerate(m['vars']):
            r=m['types'][ti][0]; bv[(r,jj)][i]=bv[(r,jj)].get(i,0)+1
        for (r,j),d in sorted(bv.items()):
            cap=sum(m['types'][ti][2] for i,(ti,jj) in enumerate(m['vars']) if jj==j and m['types'][ti][0]==r)
            agg.append(('beta',(r,j),d,cap))
        m['agg']=agg
    # node: (bound, counter, extra_rows, lbd, ubd)
    counter=0
    # solve root
    v,x=solver([],{}, {})
    heap=[]
    counter+=1
    heapq.heappush(heap,(v,counter,[],{},{},None))
    nodes=0; leaves=0; minleaf=None; maxdepth=0
    while heap:
        v,_,er,lbd,ubd,info=heapq.heappop(heap)
        if v>-1+1e-7:
            leaves+=1; 
            if minleaf is None or v<minleaf: minleaf=v
            continue
        if nodes>=maxnodes:
            return ('MAX',nodes,leaves,v,minleaf)
        nodes+=1
        if info is not None:
            vv,xx=solver(er,lbd,ubd)
        else:
            vv,xx=v,x
        v,x=vv,xx
        if v is None or v>-1+1e-7:
            leaves+=1
            if v is not None and (minleaf is None or v<minleaf): minleaf=v
            continue
        # choose candidate: z fractional, aggregate b_j, beta, x
        cand=None; bestscore=0; kind=None
        for z in range(P):
            i=N+z; l=lbd.get(i,0.0); u=ubd.get(i,1.0)
            if u-l<0.5: continue
            val=x[i]; sc=min(val-l,u-val)
            if sc>1e-6:
                score=sc*2.0  # prioritize z
                if score>bestscore: bestscore=score; cand=i; kind='z'
        if cand is None:
            # aggregates b_j (index kind b)
            for kk,(kind0,a,d,cap) in enumerate(m['agg']):
                val=sum(float(co)*x[i] for i,co in d.items())
                fr=val-np.floor(val)
                if 1e-6<fr<1-1e-6 and val<=cap+1e-9:
                    score=(0.7 if kind0=='b' else 0.5)+min(fr,1-fr)
                    if score>bestscore: bestscore=score; cand=('agg',d,cap,val); kind='agg'
        if cand is None:
            for i in range(N):
                l=lbd.get(i,0.0); u=ubd.get(i,caps[i])
                if u-l<0.5: continue
                val=x[i]; sc=min(val-l,u-val)
                if sc>1e-6:
                    score=0.4+sc*0.1
                    if score>bestscore: bestscore=score; cand=i; kind='x'
        if cand is None:
            # integer point with bound<=-1: return as failed leaf
            return ('INTNEG',nodes,leaves,v,minleaf)
        # create children
        children=[]
        if kind=='z':
            i=cand; fl=0.0; ce=1.0
            for val in (0.0,1.0):
                lbd2=dict(lbd); ub2=dict(ubd)
                lbd2[i]=val; ub2[i]=val
                children.append((er,lbd2,ub2))
        elif kind=='agg':
            _,d,cap,val=cand; fl=float(np.floor(val)); ce=fl+1.0
            children.append((er+[(d,fl)],lbd,ubd))
            children.append((er+[({i:-co for i,co in d.items()},-ce)],lbd,ubd))
        else:
            i=cand; l=lbd.get(i,0.0); u=ubd.get(i,caps[i]); val=x[i]
            fl=float(np.floor(val)); ce=fl+1.0
            lb1=dict(lbd); ub1=dict(ubd); ub1[i]=fl
            lb2=dict(lbd); ub2=dict(ubd); lb2[i]=ce
            children.append((er,lb1,ub1)); children.append((er,lb2,ub2))
        for er2,lb2,ub2 in children:
            v2,x2=solver(er2,lb2,ub2)
            if v2 is None:
                leaves+=1; continue
            if v2>-1+1e-7:
                leaves+=1
                if minleaf is None or v2<minleaf: minleaf=v2
                continue
            counter+=1
            heapq.heappush(heap,(v2,counter,er2,lb2,ub2,True))
    return ('OK',nodes,leaves,None,minleaf)

if __name__=='__main__':
    from fractions import Fraction as F
    import bb_test
    cases=[((3,1,0,0,0,0,0),F(0),F(1,8),True),((4,2,0,0,0,0,0),F(0),F(1,8),True)]
    for p,lam,mu,op in cases:
        t0=time.time(); m=bb_test.make(p,lam,mu,op)
        r=bb_best(m,maxnodes=1000)
        print(p,lam,mu,op,r,'time',time.time()-t0,flush=True)

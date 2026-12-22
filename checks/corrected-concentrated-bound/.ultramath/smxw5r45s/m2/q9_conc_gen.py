#!/usr/bin/env python3
"""Exact certificates for concentrated profiles at q=9 (unshifted gap G_9>=0).
336 profile-cells: 7 n values (3..9) x 48 cells; linear duals except 8 cases
handled by exact (C)-support branch trees."""
import sys, json, gzip, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q9model import build_model, cell_list, Kfun
import add_ineq9 as AI
import glpk_exact as GE

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def verify_dual(m,rows,yp,target=F(-1)):
    acc=[F(0)]*m['N']; dualobj=F(0)
    for ri,ys in yp:
        y=F(ys)
        if y>0: return None
        d,ub=rows[int(ri)]; dualobj+=y*F(ub)
        for k,v in d.items(): acc[k]+=F(v)*y
    for k in range(m['N']):
        if acc[k]>F(m['c'][k]): return None
    lb=F(m['const'])+dualobj
    return lb if lb>target else None

def solve_float(m,rows,coeff,const,fixed):
    N=m['N']; TOT=m['TOT'] if 'TOT' in m else N
    c=np.array([float(x) for x in coeff]); M=len(rows)
    A=np.zeros((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    bounds=[(0,None)]*TOT
    for z,val in fixed.items(): bounds[N+z]=(val,val)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(const)+res.fun,res

def verify_leaf(m,rows,fixed,yp):
    N=m['N']; TOT=m['TOT']; fixed_vars={N+z for z in fixed}
    acc=[F(0)]*TOT; dualobj=F(0)
    for ri,ys in yp:
        y=F(ys)
        if y>0: return None
        d,ub=rows[int(ri)]; rhs=F(ub)
        for old,v in d.items():
            if old in fixed_vars: rhs-=F(v)*F(fixed[old-N])
        dualobj+=y*rhs
        for old,v in d.items():
            if old not in fixed_vars: acc[old]+=F(v)*y
    for old in range(TOT):
        if old in fixed_vars: continue
        if acc[old]>F(m['c'][old]): return None
    return F(m['const'])+dualobj

def extract_dual(m,rows,res):
    marg=res.ineqlin.marginals
    return [[i,str(F(float(marg[i])).limit_denominator(10**9))] for i in range(len(rows)) if marg[i]<-1e-11]

def build_branch(p,lam,mu,op,target=F(-1),maxnodes=3000):
    m=build_model(p,lam,mu,op,with_C=True); rows=ext_rows(m)
    N=m['N']; P=m['P']; nodes=[0]
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: raise RuntimeError('maxnodes')
        lb,res=solve_float(m,rows,m['c'],m['const'],fixed)
        if lb is None: raise RuntimeError('LPfail')
        if lb>=float(target):
            yp=extract_dual(m,rows,res)
            vl=verify_leaf(m,rows,fixed,yp)
            if vl is None:
                marg=res.ineqlin.marginals; ok=False
                for den in [10**8,10**6,10**4]:
                    yp=[[i,str(F(float(marg[i])).limit_denominator(den))] for i in range(len(rows)) if marg[i]<-1e-11]
                    vl=verify_leaf(m,rows,fixed,yp)
                    if vl is not None: ok=True; break
                if not ok:
                    vl,yp=GE.glpk_exact_dual(m,rows,fixed,target,tmproot=f'glpkleaf_{nodes[0]}')
                    if vl is None: raise RuntimeError(('leaffail',yp))
            if vl>target: return ['LEAF',yp,str(vl)]
        frac=None
        for z in range(P):
            if z not in fixed:
                val=res.x[N+z]
                if 1e-6<val<1-1e-6: frac=z; break
        if frac is None:
            for z in range(P):
                if z not in fixed: frac=z; break
        if frac is None: raise RuntimeError('unresolved')
        ch0=rec({**fixed,frac:0}); ch1=rec({**fixed,frac:1})
        return ['BRANCH',frac,[ch0,ch1]]
    tree=rec({})
    return tree,nodes[0]

def verify_tree(m,tree,fixed=None):
    fixed=fixed or {}
    if tree[0]=='LEAF':
        yp=[(int(i),F(s)) for i,s in tree[1]]
        return verify_leaf(m,ext_rows(m),fixed,yp)
    z=tree[1]; ch=tree[2]
    l0=verify_tree(m,ch[0],{**fixed,z:0}); l1=verify_tree(m,ch[1],{**fixed,z:1})
    return min(l0,l1) if l0 is not None and l1 is not None else None

def main():
    cells=cell_list(); cases=[]; branches={}; weak=[]; minlb=None
    for n in range(3,10):
        p=(n,0,0,0,0,0,0)
        for lam,mu,op in cells:
            m=build_model(p,lam,mu,op,with_C=False); N=m['N']; rows=ext_rows(m)
            if N==0:
                lb=F(m['const']); yp=[]
            else:
                c=np.array([float(x) for x in m['c']]); M=len(rows)
                A=np.zeros((M,N)); bb=np.zeros(M)
                for i,(d,ub) in enumerate(rows):
                    for k,v in d.items(): A[i,k]=float(v)
                    bb[i]=float(ub)
                res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
                assert res.success
                lbf=float(m['const'])+res.fun
                recmeta=(n,list(p),f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",op)
                if lbf<=-0.9999:
                    weak.append(recmeta); continue
                marg=res.ineqlin.marginals
                yp=[[i,str(F(float(marg[i])).limit_denominator(10**9))] for i in range(M) if marg[i]<-1e-11]
                lb=verify_dual(m,rows,yp)
                if lb is None:
                    for den in [10**8,10**6,10**4]:
                        yp=[[i,str(F(float(marg[i])).limit_denominator(den))] for i in range(M) if marg[i]<-1e-11]
                        lb=verify_dual(m,rows,yp)
                        if lb is not None: break
                assert lb is not None and lb>F(-1), (n,lam,mu,op,lb,lbf)
            if minlb is None or lb<minlb[0]: minlb=(lb,n,str(lam),str(mu),op)
            cases.append([n,list(p),f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",op,'lp',yp,str(lb)])
    print('linear cases',len(cases),'weak',len(weak),'min',minlb)
    for rec in weak:
        n,p,ls,ms,op=rec; lam=F(ls); mu=F(ms); p=tuple(p)
        tree,nodes=build_branch(p,lam,mu,op)
        m=build_model(p,lam,mu,op,with_C=True)
        vlb=verify_tree(m,tree)
        assert vlb is not None and vlb>F(-1), (rec,vlb)
        print('branch',rec,'nodes',nodes,'exact lb',vlb)
        key=f"{n}|{','.join(map(str,p))}|{ls}|{ms}|{int(bool(op))}"
        branches[key]={'tree':tree,'lb':str(vlb)}
        cases.append([n,list(p),ls,ms,op,'tree',key,str(vlb)])
    json.dump({'q':9,'cases':cases},gzip.open('q9_conc_G_certs.json.gz','wt'))
    json.dump({'branches':branches},open('q9_conc_G_branches.json','w'))
    print('DONE total cases',len(cases),'branches',len(branches))

if __name__=='__main__': main()

import json, sys, time, gzip, os
from fractions import Fraction as F
from math import comb
from multiprocessing import Pool
from q8_model import build_exact, solve_float, dual_to_fraction, verify_dual, cell_list, Q, farkas_float, farkas_to_fraction, verify_farkas

def profiles(n):
    def rec(pos,rem,cur):
        if pos==Q-1:
            if rem==0: yield tuple(cur)
            return
        lo=1 if pos==0 else 0
        for v in range(lo,rem+1):
            yield from rec(pos+1,rem-v,cur+[v])
    yield from rec(0,n,[])

def sparse_list(ys):
    return [[i,int(f.numerator),int(f.denominator)] for i,f in ys]

def to_fracs(ys):
    return [(i,F(num,den)) for i,num,den in ys]

def try_lp(model, fixed=None):
    lb,res=solve_float(model,fixed)
    if lb is None: return None
    if lb<=-1+1e-9: return None
    out=dual_to_fraction(model,res.ineqlin.marginals,fixed)
    if out is None: return None
    y,exlb=out
    try:
        verify_dual(model,fixed,y)
    except AssertionError:
        return None
    return y,exlb

def branch_tree(model, branch_vars, fixed=None, target=-1.0, maxnodes=20000, node_counter=None):
    if fixed is None: fixed={}
    if node_counter is None: node_counter=[0]
    node_counter[0]+=1
    if node_counter[0]>maxnodes:
        raise RuntimeError('maxnodes')
    lb,res=solve_float(model,fixed)
    if lb is None:
        # infeasible branch: Farkas certificate
        yf=farkas_float(model,fixed)
        if yf is not None:
            ys=farkas_to_fraction(model,yf,fixed)
            if ys is not None:
                try:
                    verify_farkas(model,fixed,ys)
                    return ['I',sparse_list(ys)]
                except AssertionError:
                    pass
        return None
    if lb>target+1e-7:
        out=dual_to_fraction(model,res.ineqlin.marginals,fixed)
        if out is not None:
            y,exlb=out
            try:
                verify_dual(model,fixed,y)
                return ['L',sparse_list(y)]
            except AssertionError:
                pass
    # choose fractional branch var
    chosen=None
    for vi in branch_vars:
        if vi in fixed: continue
        v=res.x[vi]
        if 1e-7<v<1-1e-7:
            chosen=vi; break
    if chosen is None:
        # try any free branch var even if integer? branch to prove exhaustive if lb<=target
        for vi in branch_vars:
            if vi not in fixed:
                chosen=vi; break
    if chosen is None:
        return None
    c0=branch_tree(model,branch_vars,{**fixed,chosen:0},target,maxnodes,node_counter)
    if c0 is None: return None
    c1=branch_tree(model,branch_vars,{**fixed,chosen:1},target,maxnodes,node_counter)
    if c1 is None: return None
    return ['B',chosen,c0,c1]

def gen_case(n,p,lam,mu,op):
    key=(n,tuple(p),str(lam),str(mu),bool(op))
    # 1 no C
    m0=build_exact(p,lam,mu,op,False)
    out=try_lp(m0,{})
    if out is not None:
        y,exlb=out
        return [n,list(p),str(lam),str(mu),bool(op),'lp0',sparse_list(y),str(exlb)]
    # 2 with C root
    m1=build_exact(p,lam,mu,op,True)
    out=try_lp(m1,{})
    if out is not None:
        y,exlb=out
        return [n,list(p),str(lam),str(mu),bool(op),'lpC',sparse_list(y),str(exlb)]
    # 3 branch
    allcap1=all(T[2]==1 for T in m1['types'])
    # use z-branch normally; use x-branch for cap1 profiles where z-branch may fail? try z first with node cap
    branch_vars=[m1['N']+z for z in range(m1['P'])]
    try:
        tree=branch_tree(m1,branch_vars,{})
    except RuntimeError:
        tree=None
    kind='treez'
    if tree is None and allcap1:
        branch_vars=list(range(m1['N']))
        tree=branch_tree(m1,branch_vars,{})
        kind='treex'
    if tree is None:
        return [n,list(p),str(lam),str(mu),bool(op),'FAIL',None,None]
    return [n,list(p),str(lam),str(mu),bool(op),kind,tree,None]

def work_profile(args):
    n,p=args
    res=[]
    for lam,mu,op in cell_list():
        res.append(gen_case(n,p,lam,mu,op))
    return res

def run(ns,outfile):
    tasks=[(n,p) for n in ns for p in profiles(n)]
    t0=time.time(); cases=[]; fails=[]
    with Pool(4) as pool:
        for k,rlist in enumerate(pool.imap_unordered(work_profile,tasks,chunksize=1)):
            for c in rlist:
                if c[5]=='FAIL': fails.append(c[:5])
                cases.append(c)
            if k%50==0:
                print("profiles",k,"/",len(tasks),"cases",len(cases),"fails",len(fails),"time",round(time.time()-t0,1),flush=True)
    print("DONE cases",len(cases),"fails",len(fails),"time",time.time()-t0)
    data={'q':8,'ns':ns,'cases':cases}
    with gzip.open(outfile,'wt') as f: json.dump(data,f,separators=(',',':'))
    if fails:
        print("FAILS",fails[:20])

if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1:]] or [3]
    run(ns,'q8_certs_%s.json.gz'%('_'.join(map(str,ns))))

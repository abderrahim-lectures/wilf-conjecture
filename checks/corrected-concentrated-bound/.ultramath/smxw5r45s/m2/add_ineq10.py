from math import comb
from fractions import Fraction as F
Q=10
def bv_of(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv
def add_sameC_rows(model):
    rows=[]; n=model['n']; b=model['b']; bv=bv_of(model)
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for i in bv[(r,u)]: d[i]=d.get(i,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
            rows.append((d,F(comb(n+t-2,t)+1)))
    B2=comb(n,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for i in bv.get((2,l),[]): d[i]=d.get(i,0)+1
        rows.append((d,F(B2+1-2*b[u])))
    return rows
def add_fixedC_rows(model):
    rows=[]; n=model['n']; b=model['b']; bv=bv_of(model)
    fixed=[u for u in sorted(b) if b[u]>=1]
    for u in fixed:
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    rows.append((d,F(Bt-b[v])))
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    rows.append((d,F(Bt)))
    return rows
def add_SC_rows(model):
    rows=[]; n=model['n']; b=model['b']; bv=bv_of(model)
    # r>=2
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            for k in range(2,Q+1):
                kr=k*r
                if kr>Q: break
                if k*(u-1)+1<=Q: continue
                Bkr=comb(n+kr-2,kr)
                d={}
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                for j in range(kr,Q+1):
                    for i in bv.get((kr,j),[]): d[i]=d.get(i,0)+1
                rows.append((d,F(Bkr)))
    # r=1: b_u + T_k <= B_k for k(u-1)+1>q
    for u in sorted(b):
        for k in range(2,Q+1):
            if k*(u-1)+1<=Q: continue
            Bk=comb(n+k-2,k)
            d={}
            for j in range(k,Q+1):
                for i in bv.get((k,j),[]): d[i]=d.get(i,0)+1
            rows.append((d,F(Bk-b[u])))
    return rows

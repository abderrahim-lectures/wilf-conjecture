import sys
from enum_boundary import valid_kunz_k, decomposable_k, gen_comps

def check_D(m,q,D):
    rows=[]
    for rho in range(0,min(m-1,D+1)):
        rstar=m-1-rho
        b=[q if r<=rstar else q-1 for r in range(1,m)]
        if any(x<1 for x in b): continue
        Delta=D-rho
        if Delta<0: continue
        comps=[]
        gen_comps(Delta,m-1,(),comps)
        for d in comps:
            if d[rstar-1]!=0: continue
            ok=True; k=[]
            for r in range(1,m):
                if d[r-1]>=b[r-1]: ok=False;break
                k.append(b[r-1]-d[r-1])
            if not ok: continue
            if k[rstar-1]!=q: continue
            if not valid_kunz_k(k,m): continue
            dec=decomposable_k(k,m)
            s=len(dec); e=m-s
            if s>=2:
                rows.append((e-s,q,m,rho,D,e,s,d,k,e*D-s*q))
    return rows

if __name__=='__main__':
    q=int(sys.argv[1]); mmax=int(sys.argv[2]); D=q+1
    allrows=[]
    for m in range(3,mmax+1):
        rs=check_D(m,q,D)
        allrows+=rs
    bad=[r for r in allrows if r[0]<0]
    print("q",q,"mmax",mmax,"rows",len(allrows),"min e-s",min(r[0] for r in allrows) if allrows else None,"bad",len(bad))
    for r in bad[:10]: print(r)

import sys

def valid_kunz_k(k,m):
    # k indexed 0..m-2 for residues 1..m-1
    w=[0]+[r+m*k[r-1] for r in range(1,m)]
    for r in range(1,m):
        wr=w[r]
        for s in range(r,m):
            t=r+s
            if t<m:
                if w[t]>wr+w[s]: return False
            else:
                if w[t-m]>wr+w[s]: return False
    return True

def decomposable_k(k,m):
    w=[0]+[r+m*k[r-1] for r in range(1,m)]
    sums=set()
    for i in range(1,m):
        wi=w[i]
        for j in range(i,m):
            sums.add(wi+w[j])
    # w_r is decomposable iff w_r = w_i+w_j with i,j>=1
    return [r for r in range(1,m) if w[r] in sums]

def gen_comps(total,n,prefix,out):
    if n==1:
        out.append(prefix+(total,))
        return
    for x in range(total+1):
        gen_comps(total-x,n-1,prefix+(x,),out)

def check_D(m,q,D):
    rows=[]
    for rho in range(0,min(m-1,D+1)):
        rstar=m-1-rho
        b=[q if r<=rstar else q-1 for r in range(1,m)]
        Delta=D-rho
        if Delta<0: continue
        comps=[]
        gen_comps(Delta,m-1,(),comps)
        # filter caps and d_r <= b_r-1? k>=1 => d_r<=b_r-1
        for d in comps:
            ok=True
            k=[]
            for r in range(1,m):
                if d[r-1]>=b[r-1]: ok=False;break
                k.append(b[r-1]-d[r-1])
            if not ok: continue
            if not valid_kunz_k(k,m): continue
            dec=decomposable_k(k,m)
            s=len(dec); e=m-s
            if s>=2:
                rows.append((e-s,q,m,rho,D,e,s,d,k,e*D-s*q))
    return rows

if __name__=='__main__':
    q=int(sys.argv[1]); mmax=int(sys.argv[2])
    D=q+1
    allrows=[]
    for m in range(3,mmax+1):
        rs=check_D(m,q,D)
        bad=[r for r in rs if r[0]<0]
        if bad:
            print("m",m,"e<s rows",len(bad)); 
            for r in bad[:10]: print(r)
        allrows+=rs
    from collections import Counter
    print("total s>=2 rows",len(allrows),"min e-s",min(r[0] for r in allrows) if allrows else None)
    # group e-s vs q,m
    print("negative rows all:")
    for r in allrows:
        if r[0]<0: print(r)

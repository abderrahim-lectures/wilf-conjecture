from math import comb
import sys

def Phi(q,n): return n*n - comb(n+q-2, q-1)

def caps_for(q, alphas_by_level, rho, m):
    # alphas_by_level: list index 1..q-1 (nonzero counts); returns cap[2..q]
    # level 1 offsets positive; others nonzero [-rho,m-rho)
    Lm=rho; L0=m; Lp=max(0,m-rho-1)
    def prod(j,k):
        a=alphas_by_level[j]; b=alphas_by_level[k]
        return a*(a+1)//2 if j==k else a*b
    cap=[0]*(q+1)
    for i in range(2,q+1):
        tot=0
        for kappa in (-1,0,1):
            if kappa==-1 and (i-1<2): # need j,k>=1; check if any pair
                pass
            # collect pairs j<=k, 1<=j,k<=q-1, j+k+kappa=i
            s=0
            for j in range(1,q):
                k=i-kappa-j
                if k<j or k>q-1 or k<1: continue
                # kappa restrictions
                if kappa==-1 and (j==1 or k==1): continue
                if kappa==1 and (j==1 or k==1):
                    # allowed; interval Lp
                    pass
                s += prod(j,k)
            if s==0: continue
            if kappa==-1: ln=Lm
            elif kappa==0: ln=L0
            else: ln=Lp
            tot += min(ln, s)
        cap[i]=tot
    return cap

def enum_q_L(q, L):
    res=[]
    # enumerate a1..a_{q-1} >=0 with sum_{i=1}^{q-1} (q-i) a_i = L-q
    al=[0]*q
    def rec(i, rem):
        if i==q:
            if rem!=0: return
            yield tuple(al[1:q])
            return
        w=q-i
        for v in range(0, rem//w+1):
            al[i]=v
            yield from rec(i+1, rem-v*w)
        al[i]=0
    for av in rec(1, L-q):
        # av length q-1: a1..a_{q-1}
        a=[0]+list(av)  # a[1..q-1]
        H=1+sum(a[1:q])
        delta=sum((q-1-i)*a[i] for i in range(1,q-1))
        # profile p2..p_{q-1}; p1=a1+1
        # recursive over p_i in 0..a_i
        def prec(i, curp):
            if i==q:
                # p2..p_{q-1} selected in curp list
                p2=[0]*q
                for idx,val in enumerate(curp, start=2): p2[idx]=val
                n=a[1]+1+sum(p2[2:q])
                if n<5: return
                D=sum(a[i]-p2[i] for i in range(2,q))  # i=2..q-1
                # a_i - p_i for i=2..q-1 = D? incl i=q-1 yes
                raw=0
                # raw upper bound for alpha_q: sum products over pairs giving level q with kappa
                for j in range(1,q):
                    for k in range(j,q):
                        # possible if j+k+kappa=q for some kappa in -1,0,1
                        if abs(j+k-q)<=1:
                            if j==k: raw += a[j]*(a[j]+1)//2
                            else: raw += a[j]*a[k]
                if raw==0: return
                for alpha in range(1,raw+1):
                    if alpha*(q+delta) <= (n-1)*H: continue
                    A0=(q-n)*D + q*alpha - n*(n-1+delta)
                    B0=(q-1)*D - (n+alpha)*delta
                    pmax1=(A0-1)//(H+delta-1)
                    pmax2=(A0-B0-1)//(H-1)
                    num=B0-H-alpha+1
                    pmin=max(0, -((-num)//(delta+1)))
                    pmax3=(H+alpha-3*n-1)//2
                    pmax=min(pmax1,pmax2,pmax3)
                    if pmin>pmax: continue
                    for p in range(pmin,pmax+1):
                        m=H+alpha+p; e=n+p
                        if m<20: continue
                        A=A0-p*(H+delta-1); B=B0-p*delta
                        lo=max(0,B); hi=min(A-1,m-1,m-2)
                        if lo>hi: continue
                        lo=max(lo,A0+Phi(q,n))
                        if lo>hi: continue
                        nT=n-p2[q-1]
                        if nT<2: continue
                        pT=p2[q-1]+p+alpha
                        # W0(T)>=Phi(q-1,nT): W0(T)=W(T)-pT*delta = rho - B - pT*delta
                        # rho >= B + pT*delta + Phi(q-1,nT)
                        lo=max(lo, B + pT*delta + Phi(q-1,nT))
                        if lo>hi: continue
                        for rho in range(lo,hi+1):
                            rstar=m-1-rho
                            if alpha+p<1: continue
                            if a[1]>rstar: continue
                            # caps
                            cap=caps_for(q, a, rho, m)
                            ok=True
                            d={i:a[i]-p2[i] for i in range(2,q)}
                            for i in range(2,q):
                                if d[i]>cap[i]: ok=False; break
                            if not ok: continue
                            if alpha>cap[q]: continue
                            # signature tuple: L, a1..a_{q-1}, p2..p_{q-1}, n,D,delta,alpha,p,m,e,rho,lo,hi
                            res.append((L, tuple(a[1:q]), tuple(p2[2:q]), n,D,delta,alpha,p,m,e,rho))
                return
            # choose p_i
            if i==q-1: # p_{q-1}
                for val in range(0, a[i]+1):
                    curp.append(val); prec(i+1, curp); curp.pop()
            else:
                for val in range(0, a[i]+1):
                    curp.append(val); prec(i+1, curp); curp.pop()
        prec(2, [])
    return res

if __name__=="__main__":
    q=int(sys.argv[1]); L=int(sys.argv[2])
    res=enum_q_L(q,L)
    print("q",q,"L",L,"surviving (sig,rho):",len(res),"distinct sig:",len(set(r[:-1] for r in res)))
    from collections import Counter
    print("m dist:", Counter(r[8] for r in res).most_common())
    print("max m", max((r[8] for r in res), default=None), "e dist", Counter(r[7] for r in res))
    # estimate choices (primitive residue selections): p1-1=a1 from rstar; p2..p_{q-1},p_q from remaining
    tot=0
    for r in res:
        L_,a,p,n,D,delta,alpha,pq,m,e,rho=r
        rstar=m-1-rho
        rem=m-1
        w=comb(rstar,a[0]) if a[0]<=rstar else 0
        rem-=a[0]
        for pi in list(p)+[pq]:
            if pi>rem: w=0; break
            w*=comb(rem,pi); rem-=pi
        tot+=w
    print("sum primitive choices",tot)
    with open(f'sigs_q{q}_L{L}.txt','w') as f:
        for r in res:
            row=(r[0],)+r[1]+r[2]+(r[3],r[4],r[5],r[6],r[7],r[8],r[9],r[10],0,0)
            f.write(' '.join(map(str,row))+'\n')

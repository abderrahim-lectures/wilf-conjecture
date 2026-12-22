import itertools, sys

def enumerate_q(q, maxa=8, maxpq=30, maxn=8):
    sols=[]
    # p_1>=1, p_2..p_{q-1}>=0, n<=maxn
    for ps in itertools.product(range(maxn+1), repeat=q-1):
        if ps[0]<1: continue
        n=sum(ps)
        if n<5 or n>maxn: continue
        # alpha_1=p1-1; alpha_j>=p_j
        ranges=[range(ps[0]-1,ps[0])]+[range(ps[j], maxa+1) for j in range(1,q-1)]
        for al in itertools.product(*ranges):
            al=(al[0],)+al[1:]
            # ensure al[0]=p1-1
            if al[0]!=ps[0]-1: continue
            H=sum(al)
            if H!=n: # D=0 case; allow D general by ranges? For now alpha_j>=p_j only gives H>=n; H=sum alpha includes alpha1=p1-1 -> H = n-1 + sum_{j>=2}(alpha_j) = n + D
                pass
            D=H-n
            delta=sum((q-1-i)*al[i-1] for i in range(1,q-1)) # i=1..q-2 weight q-1-i
            LT=(q-1)+delta
            L=H+LT
            for aq in range(1,maxa+1):
                for pq in range(1,maxpq+1):
                    m=H+aq+pq; e=n+pq
                    # W=-1 -> rho=qm-eL-1
                    rho=q*m-e*L-1
                    if not (0<=rho<m): continue
                    # W(T)>=0
                    WT=(e+aq)*LT - ((q-1)*m-rho)
                    if WT<0: continue
                    # minimality (V): 2(m-e)(L-1) >= (n-1)(e+1)
                    if 2*(m-e)*(L-1) < (n-1)*(e+1): continue
                    # known exclusions e<m/3, m>=20, L>=18, sparse
                    if 3*e>=m: continue
                    if m<20 or L<18: continue
                    # type I R W=0 same m,e,n,L; c_R=eL=qm-rho-1, rho_R=rho+1 <= m-1
                    if rho+1>m-1: continue
                    sols.append(dict(q=q,ps=ps,al=al,aq=aq,pq=pq,n=n,H=H,D=D,delta=delta,LT=LT,L=L,m=m,e=e,rho=rho,WT=WT))
    return sols

for q in [4,5]:
    sols=enumerate_q(q, maxa=7, maxpq=25, maxn=6)
    print('q',q,'sols',len(sols))
    for s in sols[:20]: print(s)

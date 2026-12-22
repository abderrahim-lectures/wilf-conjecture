from math import comb
from carry_cap import carry_capacity
def search(nmax=30, Pmax=200):
    allsol=[]
    for n in range(5,nmax+1):
        p1=n; p2=p3=0; a1=n-1; b={1:a1,2:0,3:0}
        # L=4+3(n-1)+2a2+a3 =3n+1+2a2+a3
        sols=[]
        for a2 in range(0, 40):
            # capacity depends rho,m; crude bound a2 <=? use a2 up to n? loop
            for a3 in range(0, 40):
                L=4+3*(n-1)+2*a2+a3
                if L<18: continue
                H=1+a1+a2+a3; delta=2*a1+a2; LT=3+delta
                # P bound from B_q
                Pmax_b=comb(n,3)//(L-4) if L>4 else 0
                for P in range(2, min(Pmax_b,Pmax)+1):
                    if P*(L-4)>comb(n,3): continue
                    # A from rho range
                    # rho=4(H+A+P)-(n+P)L-1; 0<=rho<=m-2
                    C0=4*H+4*P-(n+P)*L-1
                    # 0<=4A+C0<=H+A+P-2
                    Alo=max(1, (-C0+3)//4)
                    Ahi=(H+P-2-C0)//3
                    for A in range(Alo,Ahi+1):
                        m=H+A+P; e=n+P; rho=4*m-e*L-1
                        if not(0<=rho<=m-2): continue
                        WT=(e+A)*LT-(3*m-rho)
                        if WT<0: continue
                        p3T=P+A; W0T=WT-p3T*delta
                        if W0T<0: continue
                        if 3*e>=m: continue
                        if 2*(m-e)*(L-1)<(n-1)*(e+1): continue
                        if a2>carry_capacity(4,b,2,rho,m): continue
                        if a3>carry_capacity(4,b,3,rho,m): continue
                        if A>carry_capacity(4,b,4,rho,m): continue
                        sols.append((n,a2,a3,A,P,H,delta,LT,L,m,e,rho,WT,W0T))
        if sols:
            print('n',n,'count',len(sols),'P',sorted(set(s[4] for s in sols)))
            allsol+= [(n,)+s for s in sols]
    return allsol
if __name__=='__main__':
    import sys
    s=search(int(sys.argv[1]) if len(sys.argv)>1 else 15)
    print('total',len(s))
    for x in s[:10]: print(x)

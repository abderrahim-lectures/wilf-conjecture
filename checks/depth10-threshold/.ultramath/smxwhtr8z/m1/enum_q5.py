from math import comb
def Phi(q,n): return n*n - comb(n+q-2,q-1)
def comps(k,remaining,first=False):
    if k==1:
        if (not first) or remaining>=1: yield (remaining,)
        return
    start=1 if first else 0
    for v in range(start,remaining+1):
        for rest in comps(k-1,remaining-v,False): yield (v,)+rest
def enum_q(q,Hmax=20,amax=10,Pmax=30,nmax=8,delta_min=0,use_trunc=True):
    sols=[]
    for n in range(5,nmax+1):
      for ps in comps(q-1,n,True):
        ranges=[range(ps[0]-1,ps[0])]+[range(ps[j],amax+1) for j in range(1,q-1)]
        import itertools
        for al in itertools.product(*ranges):
          H=sum(al)
          if H>Hmax: continue
          delta=sum((q-1-i)*al[i-1] for i in range(1,q))
          if delta<delta_min: continue
          LT=(q-1)+delta; L=H+LT
          if L<3*q: continue
          for aq in range(1,amax+1):
            for P in range(1,Pmax+1):
              m=H+aq+P; e=n+P
              if m<20 or 3*e>=m: continue
              A0=(q-n)*(H-n)+q*aq-n*(n-1+delta)
              B0=(q-1)*(H-n)-(n+aq)*delta
              A=A0-P*(H+delta-1); B=B0-P*delta
              lo=max(0,B); hi=min(A-1,m-1)
              if lo>hi: continue
              nT=n-ps[q-2]; pT=ps[q-2]+P+aq
              WTmax=(e+aq)*LT-((q-1)*m-hi)
              if WTmax<0: continue
              if use_trunc and q-1<=8:
                target=Phi(q-1,nT) if q-1>=4 else 0
                if WTmax-pT*delta < target: continue
              sols.append(dict(q=q,n=n,ps=ps,al=al,aq=aq,P=P,H=H,delta=delta,LT=LT,L=L,m=m,e=e,rho=hi,nT=nT,W0T=WTmax-pT*delta))
    return sols

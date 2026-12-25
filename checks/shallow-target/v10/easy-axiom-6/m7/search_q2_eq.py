from itertools import combinations

def maxred_eta2(A,m):
    A=set(A)
    u=len(A)
    best=-1; how=None
    # Type I: y in 1..m-1 with A cap [1,y] empty
    amin=min(A) if A else m
    for y in range(1,amin):
        red=y+u
        if red>best: best=red;how=('I',y)
    # Type II: y1<y2 in1..m-1
    # B_y = {y-a : a in A, 1<=a<=y}
    Bs=[None]*m
    # compute quickly
    for y in range(1,m):
        Bs[y]={y-a for a in A if a<=y}
    for y1 in range(1,m):
        for y2 in range(y1+1,m):
            red=len(Bs[y1]|Bs[y2])-(1 if (y2-y1) in A else 0)
            if red>best: best=red;how=('II',y1,y2)
    return best,how

def info(A0,b,rho):
    # A = A0 subset [1,b-1] plus tail b+1..b+rho
    m=b+rho+1
    A=set(A0)|set(range(b+1,m))
    u=len(A); v=len(A0)
    # compute s using A0 sums <=b not in A0 (tail >b so sum<=b unaffected)
    R=set()
    L=sorted(A0)
    for i,a in enumerate(L):
        for c in L[i:]:
            sm=a+c
            if sm<=b and sm not in A0:
                R.add(sm)
    s=len(R); e=m-s
    # require b=max B i.e. b not A automatically
    # d = b-v-s
    d=b-v-s
    if d<0:return None
    H2=(e+1)*v+4-4*s+2*rho
    return m,A,u,v,s,e,d,H2

for v in range(2,6):
  found=[]
  maxsol=0
  # enumerate v,rho,d from formula not needed; loop b bound
  for rho in range(0, 8):
    for b in range(v+1, 2*v+v*(v+1)//2+5): # rough
      if b<v:continue
      # b not in A0; choose v from 1..b-1
      if b-1 < v: continue
      # d bound maybe
      for A0 in combinations(range(1,b),v):
        inf=info(A0,b,rho)
        if not inf:continue
        m,A,u,vv,s,e,d,H2=inf
        if H2!=2: continue
        if u>s: continue # target u<=s
        maxred,how=maxred_eta2(A,m)
        if maxred>s:
          rec=(m,A0,b,rho,{'u':u,'v':v,'s':s,'e':e,'d':d,'H2':H2,'maxred':maxred,'how':how})
          found.append(rec)
          print('FOUND',rec)
  print('v',v,'found',len(found))

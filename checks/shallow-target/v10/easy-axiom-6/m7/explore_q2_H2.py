from explore_q2 import semigroup_from_A, red_count
from explore_q2_table import all_feasible_fast
for m in range(4,11):
  cnt=0; examples=[]
  for mask in range(1,(1<<(m-1))-1):
    A=[i+1 for i in range(m-1) if mask>>i&1]
    info=semigroup_from_A(m,A)
    if info['e']>=m or info['u']>info['s']: continue
    # eta range 2..v maybe
    for eta in range(2,info['v']+1):
      H=(info['e']+1)*(info['v']+eta-2)+4-4*info['s']+2*info['rho']
      if H!=2: continue
      qs=all_feasible_fast(A,m,eta)
      maxred=0; best=None
      for q in qs:
        red,_=red_count(q,A,m)
        if red>maxred:maxred=red;best=q
      cnt+=1
      examples.append((A,info,eta,H,maxred,best,len(qs)))
  print('m',m,'H=2 rows',cnt)
  for e in examples[:5]: print(' ',e)

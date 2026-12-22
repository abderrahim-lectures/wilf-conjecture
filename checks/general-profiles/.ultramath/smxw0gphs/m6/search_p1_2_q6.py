from gen_inv import inv_general, Phi

def search(maxm=40):
 best=(10**9,None); hits=[]
 for m in range(5,maxm+1):
  lo=(m+3)//4; hi=(m-1)//3  # rho/m in [1/4,1/3]
  for rho in range(lo,hi+1):
   c=6*m-rho
   # a<=b in [0,m-1]
   # To reach level5/6 need sums large, restrict a,b maybe >rho/2
   for a in range(m):
    x=2*m-rho+a
    # x must be >=m yes
    for b in range(a,m):
     y=2*m-rho+b
     # quick level pair/triple upper to avoid low
     S=inv_general(m,rho,6,[x,y])
     if not S or S['profile']!=(1,2,0,0,0): continue
     # verify exact conductor
     # inv_general doesn't return maxap; skip
     g=S['gap']
     if g<best[0]:
      best=(g,(m,rho,x,y,S['alpha'],S['L'],S['dq'],S['W0'],S['top']))
      print('best',best)
     if g<0:
      hits.append(S); print('HIT',S); return best,hits
 return best,hits
if __name__=='__main__':
 print(search(35))

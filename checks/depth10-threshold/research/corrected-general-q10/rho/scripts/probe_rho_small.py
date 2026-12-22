import bisect,time
Delta=[0]+[17**j for j in range(0,8)]
d=max(Delta); h=16; ap=13; bp=11; q=18; ell=10
sums=[[] for _ in range(17)]
def gen(start,left,s,arr):
    if left==0: arr.append(s); return
    for j in range(start,len(Delta)): gen(j,left-1,s+Delta[j],arr)
sums[0]=[0]
for i in range(1,17):
    arr=[]; gen(0,i,0,arr); arr.sort(); sums[i]=arr
fl=[((h-i)*ap)//bp for i in range(h)]
def calc(m,rho):
    if (19*m-rho-1)%16: return None
    maxG=(19*m-rho-1)//16; gamma1=maxG-d; c=q*m-rho
    if gamma1 < m+1 or maxG >= 2*m-rho or h*d>m-1: return None
    x=0
    for i in range(h):
        Ti=c-i*gamma1-fl[i]*m
        if Ti>0: x+=bisect.bisect_left(sums[i],Ti)
    return x
for ratio in [16,17,18,20,24,28,32,36,40,50,60,70,80,100,120,150,180,200]:
    m=ratio*d
    r0=(19*m-1)%16
    xs=[]
    for j in range(18):
        rho=r0+16*j
        if rho>=278: break
        x=calc(m,rho)
        xs.append((rho,x))
    print('ratio',ratio,'m',m,'xs',xs[:4],'...',xs[-2:])

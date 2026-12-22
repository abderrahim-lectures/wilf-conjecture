import bisect,time
src=open('scripts/probe_rho_small.py').read().split('for ratio in [16')[0]
ns={}; exec(src,ns)
calc=ns['calc']; d=ns['d']; sums=ns['sums']; h=16; fl=ns['fl']; q=18

def x_at(m):
    r0=(19*m-1)%16
    rho=r0
    if (19*m-rho-1)%16: return None
    maxG=(19*m-rho-1)//16; gamma1=maxG-d; c=q*m-rho
    if gamma1 < m+1 or maxG >= 2*m-rho or h*d>m-1: return None
    x=0
    for i in range(h):
        Ti=c-i*gamma1-fl[i]*m
        if Ti>0: x+=bisect.bisect_left(sums[i],Ti)
    return x

# sample m across [175d,176d]
for frac in [0,0.0000001,0.000001,0.00001,0.0001,0.001,0.01,0.1,0.5,0.9]:
    m=175*d+int(frac*d)
    print('frac',frac,'m',m,'x',x_at(m),'rho',(19*m-1)%16)
# binary search m for x<=1769 assuming roughly decreasing
lo=175*d; hi=176*d
print('endpoints x',x_at(lo),x_at(hi))
for _ in range(60):
    mid=(lo+hi)//2
    x=x_at(mid)
    if x is None:
        print('none at mid?'); break
    if x>1769: lo=mid
    else: hi=mid
    if hi-lo<1000000: pass
print('bracket',lo,hi,'x',x_at(lo),x_at(hi))
# scan around bracket
best=[]
t0=time.time()
for m in range(max(175*d,lo-2000000), min(176*d,hi+2000000)+1):
    x=x_at(m)
    if x is not None and 1743<=x<=1769:
        rho=(19*m-1)%16
        # verify rho<278
        S=10*x-17700; need=-S
        if rho>=need:
            best.append((rho,m,x,S))
            if len(best)<20: print('CAND',rho,m,x,S)
            if len(best)>100000: break
print('done scan time',time.time()-t0,'found',len(best))

import random

def cand210(m,r,u,v):
    tau=m-r
    C3=[]; C4=[]
    def add(l,name):
        if l==3: C3.append(name)
        elif l==4: C4.append(name)
    # all p,q with p+q 2..4
    for p in range(5):
        for q in range(5-p):
            if p+q<2: continue
            x=p*(m+u)+q*(2*m+v)
            l=(x+r)//m
            add(l,f'{p}a{q}b')
    return C3,C4

mx=-10**9; ex=None
bad15=[];bad16=[]
for it in range(1000000):
    m=random.randint(5,300)
    r=random.randint(0,m-2) # tau>=2
    tau=m-r
    u=random.randint(1,tau-1)
    v=random.randint(-r,tau-1)
    C3,C4=cand210(m,r,u,v)
    val=len(C3)+4*len(C4)
    sc=val*m-r
    if sc>mx:
        mx=sc; ex=(m,r,u,v,C3,C4,val,sc/m)
    if val*m > 15*m+r:
        bad15.append((val*m-15*m-r,m,r,u,v,C3,C4))
    if val*m > 16*m+r:
        bad16.append((val*m-16*m-r,m,r,u,v,C3,C4))
print('max val-p approx',ex)
print('bad15 count',len(bad15),'max excess',max([x[0] for x in bad15],default=None))
if bad15: print('example bad15',bad15[0])
print('bad16 count',len(bad16),'max excess',max([x[0] for x in bad16],default=None))
if bad16: print('example bad16',bad16[0])

import random, sys
from random_q2 import fast_info, red_fast
random.seed(2)
for v in range(5,21):
    minreq=(v*(v+2)+3)//4 # eta=2 H<=2 approx
    found=0; bestrel=None
    for trial in range(5000):
        # B range around minreq..maxsum
        B=random.randint(max(v,minreq), v*(v+1)//2)
        A0=set(random.sample(range(1,B+1),v))
        rho=0; d=random.randint(0, max(0,v//4))
        s0=len({a+b for a in A0 for b in A0 if a+b<=B and a+b not in A0})
        if s0 < B-v-d: # b=maxB? Wait b is max B (k=2), B variable naming confusion
            pass
        # Here choose b0=B; require b0=v+s0+d => d=b0-v-s0 >=0
        d=b0-v-s0 if False else B-v-s0
        if d<0: continue
        b=B; rho=0; m=b+rho+1 # wait m=b+rho+1 yes; A0 subset [1,b]
        A=set(A0)
        inf=fast_info(m,A)
        if not inf:continue
        s,e,b2,rho2,u,v2=inf
        if v2!=v or u>s: continue
        H2=(e+1)*v+4-4*s+2*rho
        if H2>2: continue
        found+=1
        # test max P1 random eta
        for eta in [2, max(2,v//2),v]:
            if eta>v or eta>m-1: continue
            # choose Y to maximize coverage greedily random
            bestred=0
            for rep in range(20):
                Y=set(random.sample(range(1,m),eta))
                q=[0]*m
                for y in Y:q[y]=1
                red=red_fast(q,A,m)
                bestred=max(bestred,red)
            if bestred>s:
                print('FOUND VIOLATION',v,'s',s,'e',e,'m',m,'A',sorted(A),'eta',eta,'H',H2,'red',bestred)
                sys.exit()
            if bestrel is None or bestred-s>bestrel[0]: bestrel=(bestred-s,bestred,s,v,m,eta,H2,B,d)
    print('v',v,'foundH',found,'bestrel',bestrel)
print('done')

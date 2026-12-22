import sys
from math import comb
sys.path.insert(0,'scripts')
from enum_q9_ground import gen_kunz_maxq_streaming
from check_W0_Bband import inv_general, Bband
for q,mlo,mhi in [(4,2,10),(5,2,9),(6,2,8),(7,2,8),(8,2,8),(9,2,9)]:
    worst=None; cnt=0
    for m in range(mlo,mhi+1):
        for x in gen_kunz_maxq_streaming(m,q):
            cnt+=1
            n,rho,W0,p=inv_general(x,m,q)
            defi = Bband(q,n) - (W0-rho)  # need <= rho
            margin = rho - defi
            if worst is None or margin<worst[0]:
                worst=(margin,q,m,n,rho,W0,Bband(q,n),p,x)
    print(q,cnt,'min rho-(B-(W0-rho)) =',worst,flush=True)

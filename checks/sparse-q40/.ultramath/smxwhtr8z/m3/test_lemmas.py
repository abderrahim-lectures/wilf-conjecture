import itertools
from test_soundness import enum_kunz, invariants

bad_self=0; bad_fact0=0; bad_drop=0; tot=0; decpairs=0
for m in range(2,8):
    for q in range(2,7):
        for rho in range(0,m-1):
            rstar=m-1-rho
            b=[0]+[q if r<=rstar else q-1 for r in range(1,m)]
            for k in enum_kunz(m,q,rho):
                tot+=1
                d,Delta,s=invariants(m,q,rho,k)
                # self pair lemma
                for i in range(1,m):
                    if d[i]>0:
                        A=q-d[i]
                        r=(2*i)%m
                        if r!=0:
                            # k_r <= 2k_i + eps
                            eps=(2*i)//m
                            # d_r = b_r - k_r >= b_r - (2k_i+eps)
                            lb=b[r]-(2*k[i]+eps)
                            if d[r] < lb:
                                bad_self+=1
                            # compare with q-2A-2 bound? b_r >= q-1
                            if d[r] < q-2*A-2:
                                bad_self+=1
                # decomposable pairs
                for i in range(1,m):
                    for j in range(i,m):
                        r=(i+j)%m
                        if r==0: continue
                        eps=(i+j)//m
                        if k[i]+k[j]+eps==k[r]:
                            decpairs+=1
                            if d[i]+d[j] < q-1:
                                bad_fact0+=1
                            A_i = q-d[i] if d[i]>0 else None
print('tot',tot,'decpairs',decpairs,'bad_self',bad_self,'bad_fact0',bad_fact0)

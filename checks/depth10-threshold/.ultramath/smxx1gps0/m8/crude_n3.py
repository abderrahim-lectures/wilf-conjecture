from math import comb

def crude_bound(q,u,v):
    Lp=(u-1)+(v-1)
    tot=6*(q-1)-3*Lp
    for r in range(2,q+2):
        for i in range(r+1):
            jmax=min(q, i*u+(r-i)*v + r - 1)
            jmin=max(1, i*u+(r-i)*v - (r-1))
            if jmin>q: continue
            c=2*q-3*jmax
            if c<0 and jmax>=2:
                tot += c
    return tot

if __name__=='__main__':
    for q in [10,11,12]:
        target=3-comb(q+1,2)
        print('q',q,'target',target)
        worst=(10**9,None)
        for u in range(1,q):
            for v in range(u,q):
                if u==1 and v==1: continue
                b=crude_bound(q,u,v)
                if b<worst[0]: worst=(b,(u,v))
        print(' worst crude',worst)

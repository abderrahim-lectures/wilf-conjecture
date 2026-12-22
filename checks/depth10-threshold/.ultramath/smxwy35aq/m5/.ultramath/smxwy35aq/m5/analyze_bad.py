from explore_C12 import feas, partitions, stats
from scan_C import all_shapes, min_margin

def analyze(C, qsample=(26,27,30,40,60,100,150,200)):
    keys={}
    for q in qsample:
        for u,mu in all_shapes(C,q):
            M,m,B,h,Ppos,Pany=min_margin(C,q,u,mu)
            if M<=0:
                lam=((q-1-u),)+mu
                # stats at q
                hh,Ppos2,Pzero2,Pany2=stats(lam,q)
                key=(u,mu,hh,Ppos2,Pany2,m,B)
                # margin at q
                keys.setdefault(key,[]).append((q,M))
    return keys

if __name__=='__main__':
    for C in [12,13,14,15,16]:
        keys=analyze(C)
        print("=== C",C,"bad (u,mu,h,Ppos,Pany,m,B):",len(keys))
        for key,lst in list(keys.items())[:12]:
            u,mu,h,Ppos,Pany,m,B=key
            # check unique large part and doubling condition
            lam0=[C+2]  # sum
            Lpart=None
            parts=list(mu)
            # large part = q-1-u
            # max small part:
            Dmax=max(parts) if parts else 0
            # doubling condition: q > Dmax+2u+4 for all q in range?
            print("   ",key,"min q with neg", min(q for q,M in lst), "Dmax",Dmax,"h-1 vs m/2-1",h-1,m//2-1)

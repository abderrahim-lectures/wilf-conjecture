from verify_completion_q26 import Pt, stats, criterion_resolves, margin_ok, gen_partitions_bounded
import time, sys

def check_qC(q,C):
    s=C+1; t=q-1; Delta=q+C
    bad=[]
    # Part A
    low=(t+1)//2
    for lam2 in range(low, t+1):
        for lam1 in range(lam2, t+1):
            rest=Delta-lam1-lam2
            if rest<0: break
            for mu in gen_partitions_bounded(rest, lam2):
                lam=(lam1,lam2)+mu
                if Pt(lam,t)<=10: continue
                h,Ppos,Pzero,Pany=stats(lam,q)
                if Pany<=10: continue
                if criterion_resolves(lam,q): continue
                if not margin_ok(C,q,h,Ppos,Pany):
                    bad.append(('A',q,C,lam,h,Ppos,Pany))
    # Part B
    cands=[]
    if s>=10:
        for mu in gen_partitions_bounded(s,t):
            if len(mu)>=10: cands.append((0,mu))
    for u in range(1, s//9+1):
        for mu in gen_partitions_bounded(s+u,t):
            if sum(1 for x in mu if x>=u)>=10: cands.append((u,mu))
    for u,mu in cands:
        lam=(t-u,)+mu
        if lam[0]<=0: continue
        if len(lam)>1 and 2*lam[1]>=t: continue
        if any(x>t for x in lam): continue
        if criterion_resolves(lam,q): continue
        h,Ppos,Pzero,Pany=stats(lam,q)
        if not margin_ok(C,q,h,Ppos,Pany):
            bad.append(('B',q,C,lam,h,Ppos,Pany))
    return bad

if __name__=='__main__':
    t0=time.time(); allbad=[]
    for q in range(12,26):
        for C in range(max(12,q),26):
            bad=check_qC(q,C)
            if bad:
                allbad.extend(bad)
                print("BAD q",q,"C",C,len(bad),bad[:3],flush=True)
            else:
                print("ok q",q,"C",C,"time %.1f"%(time.time()-t0),flush=True)
    print("TOTAL BAD",len(allbad),"time %.1f"%(time.time()-t0))

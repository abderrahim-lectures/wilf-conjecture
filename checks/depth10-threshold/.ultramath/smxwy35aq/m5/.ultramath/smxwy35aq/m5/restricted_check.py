from explore_C12 import stats
from smallq_check import gen_partitions_bounded, Pt, check_shape_criterion
import time, sys

def margin_ok(C,q,Ppos,Pany,h):
    m0=max(20,h+2)
    msat0=Pany-Ppos+h+1
    msat=max(m0, msat0)
    for m in set([m0, msat-1, msat, msat+1]):
        if m<m0: continue
        B=min(Pany,Ppos+m-1-h)
        if m*(q+C)-B*(2*q+C) < 0: return False
    return True

def check_C(C, verbose=False):
    s=C+1
    bad=[]; nA=0; nB=0
    for q in range(26, 2*s+2):
        t=q-1; Delta=q+C
        low=(t+1)//2
        for lam2 in range(low, t+1):
            for lam1 in range(lam2, t+1):
                rest=Delta-lam1-lam2
                if rest<0: break
                for mu in gen_partitions_bounded(rest, lam2):
                    lam=(lam1,lam2)+mu
                    if Pt(lam,t)<=10: continue
                    nA+=1
                    h,Ppos,Pzero,Pany=stats(lam,q)
                    if Pany<=10: continue
                    if check_shape_criterion(lam,q): continue
                    if not margin_ok(C,q,Ppos,Pany,h):
                        bad.append(('A',q,lam,h,Ppos,Pany))
        cands=[]
        if s>=10:
            for mu in gen_partitions_bounded(s, t):
                if len(mu)>=10: cands.append((0,mu))
        for u in range(1, s//9+1):
            for mu in gen_partitions_bounded(s+u, t):
                if sum(1 for x in mu if x>=u)>=10: cands.append((u,mu))
        for u,mu in cands:
            lam=(t-u,)+mu
            if lam[0]<=0: continue
            if len(lam)>1 and lam[1]>=t/2: continue
            if any(x>t for x in lam): continue
            nB+=1
            if check_shape_criterion(lam,q): continue
            h,Ppos,Pzero,Pany=stats(lam,q)
            if not margin_ok(C,q,Ppos,Pany,h):
                bad.append(('B',q,lam,h,Ppos,Pany))
        if verbose: print("C",C,"q",q,"nA",nA,"nB",nB,"bad",len(bad),flush=True)
    return nA,nB,bad

if __name__=='__main__':
    for C in [int(x) for x in sys.argv[1:]] or list(range(12,26)):
        t0=time.time()
        nA,nB,bad=check_C(C)
        print("C",C,"nA(Pt>=11)",nA,"nB",nB,"bad",len(bad),"time %.1f"%(time.time()-t0),flush=True)
        for b in bad[:5]: print("   ",b)

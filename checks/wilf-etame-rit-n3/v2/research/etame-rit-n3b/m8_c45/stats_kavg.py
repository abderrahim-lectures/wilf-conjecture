import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import defaultdict
def main(maxm):
    t0=time.time(); best=defaultdict(lambda:(-1,None))
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        V,L,E=R.graph_data(X); U=V-L
        if not U or not L: continue
        # H UU check
        hasUU=False
        for w in cs:
            for u in U:
                if all(u[i]<=w[i] for i in range(3)) and u!=w:
                    v=tuple(w[i]-u[i] for i in range(3))
                    if v in U and v!=u: hasUU=True; break
            if hasUU: break
        if hasUU: continue
        ksum=sum(sum(1 for u in L if all(u[i]<=w[i] for i in range(3))) for w in cs)
        # compare ksum/L
        if L:
            val=ksum*100//len(L)
            if val>best[c][0]: best[c]=(val,(seq,m,len(U),len(L),ksum))
    print('time',time.time()-t0)
    for c in (4,5): print('c',c,best[c])
if __name__=='__main__': main(int(sys.argv[1]))

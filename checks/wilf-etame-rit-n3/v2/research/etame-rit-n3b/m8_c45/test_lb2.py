import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import defaultdict
def main(maxm):
    t0=time.time(); bad=defaultdict(int); tot=defaultdict(int); minv=defaultdict(lambda:10**9); ex={}
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        tot[c]+=1
        V,L,E=R.graph_data(X); U=V-L; nV=len(V)
        # precompute box membership masks? lists
        Uset=U; Lset=L
        def inB(u,w): return u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2]
        best=-10**9
        for i,w in enumerate(cs):
            UB=[u for u in Uset if inB(u,w)] # excludes w? w not in U
            base=len(L)+len(UB)
            # try v
            for j,v in enumerate(cs):
                if j==i: continue
                extra=0
                for u in Uset:
                    if inB(u,w): continue
                    if inB(u,v):
                        # partner v-u
                        p=(v[0]-u[0],v[1]-u[1],v[2]-u[2])
                        if not inB(p,w):
                            extra+=1
                if base+extra>best: best=base+extra
        need=(nV+c-3+1)//2
        val=best-need
        if val<minv[c]: minv[c]=val; ex[c]=(seq,m,len(U),len(L),best,need)
        if best<need: bad[c]+=1
    print('time',time.time()-t0,'tot',dict(tot),'bad',dict(bad),'min',dict(minv))
    for c in (4,5): print('c',c,'ex',ex[c])
if __name__=='__main__': main(int(sys.argv[1]))

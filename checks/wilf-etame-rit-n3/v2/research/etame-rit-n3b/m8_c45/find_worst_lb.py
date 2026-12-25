import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
def main(maxm):
    worst={4:[],5:[]}
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        V,L,E=R.graph_data(X); nV=len(V)
        best=-1; bw=None
        for w in cs:
            B=(w[0]+1)*(w[1]+1)*(w[2]+1)
            LinB=sum(1 for u in L if u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2])
            lb=B-2+len(L)-LinB
            if lb>best: best=lb; bw=w
        sl=2*best-(nV+c-3)
        if sl<=(-3 if c==4 else -2):
            worst[c].append((sl,m,seq,cs,len(L),nV,best))
    for c in (4,5):
        worst[c].sort()
        print('c',c,'count',len(worst[c]))
        for r in worst[c][:10]: print('  ',r)
if __name__=='__main__': main(int(sys.argv[1]))

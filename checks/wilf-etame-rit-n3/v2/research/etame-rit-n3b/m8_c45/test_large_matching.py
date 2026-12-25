import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R

def build_X(cs):
    X=set()
    for a,b,c in cs:
        for i in range(a+1):
            for j in range(b+1):
                # add k range 0..c
                for k in range(c+1):
                    X.add((i,j,k))
    return X

def box_matching_lb(cs, verbose=False):
    X=build_X(cs); m=len(X)
    corners=cs
    V=set()
    loops=set()
    edges=set()
    for w in corners:
        a,b,c=w
        # iterate u in B_w nonzero except w
        for i in range(a+1):
            for j in range(b+1):
                for k in range(c+1):
                    u=(i,j,k)
                    if u==(0,0,0) or u==w: continue
                    v=(a-i,b-j,c-k)
                    V.add(u)
                    if u==v:
                        loops.add(u)
                    else:
                        edges.add((u,v) if u<v else (v,u))
    # greedy weighted matching
    used=set(); extra=0
    # loops init base all iterations; greedy edge selection considers looped weight
    for want in (2,1):
        for u,v in edges:
            if u in used or v in used: continue
            wt=(0 if u in loops else 1)+(0 if v in loops else 1)
            if wt==want:
                used.add(u); used.add(v); extra+=wt
    vm_lb=len(loops)+extra
    if verbose:
        print('m',m,'V',len(V),'expected V',m-1-len(corners),'loops',len(loops),'edges',len(edges),'lb',vm_lb,'need',(m-4+1)//2)
    return m,len(V),vm_lb,len(loops),len(edges)

if __name__=='__main__':
    cases=[(5,[(11,20,43),(17,33,23),(21,49,13),(36,11,31),(45,8,24)]),
           (4,[(5,49,42),(15,48,29),(20,20,50),(36,39,14)]),
           (5,[(2,12,49),(4,5,14),(25,1,36),(25,8,9),(35,6,6)])]
    for c,cs in cases:
        t=time.time(); res=box_matching_lb(cs,True); print('time',time.time()-t)

import json, os, sys, itertools, math
from fractions import Fraction as F
from collections import defaultdict, Counter
from math import comb
R='../../../research/corrected-depth-6'; R4='../../../research/corrected-depth-4'
sys.path.insert(0, R+'/depth28'); import chain_cap as CC
sys.path.insert(0, R+'/farey_m7/code'); from h_farey import farey_sequence, G_mid

def core(p):
    p=list(p)
    while p and p[-1]==0: p.pop()
    return tuple(p)

def comps_weak(total,length):
    if length==1: yield (total,); return
    for v in range(total+1):
        for t in comps_weak(total-v,length-1): yield (v,)+t
def comps1(total,length):
    if length==1: yield (total,); return
    for p1 in range(1,total+1):
        for t in comps_weak(total-p1,length-1): yield (p1,)+t

def universe_q28(q=28):
    U=set()
    for n in range(3,q-1):
        J=CC.Jmin(q,n,CC.CH_closed)
        if not J or J<=2: continue
        L=J-1
        for c in comps1(n,L):
            if c[0]==n: continue
            U.add(tuple(c)+(0,)*(q-2-L))
    return U

def stabilizer_stats(profs):
    profs=list(profs)
    if not profs: return dict(L=0,m=0,kernel=1,eff=1,full=1,zero_cols=0,eff_perms=[])
    L=len(profs[0]); m=len(profs)
    assert all(len(p)==L for p in profs)
    ps=sorted(profs)
    cols=[tuple(p[i] for p in ps) for i in range(L)]
    sigs=[tuple(sorted(c)) for c in cols]
    # classes of exact columns
    from collections import defaultdict
    exact=defaultdict(list)
    for i,c in enumerate(cols): exact[c].append(i)
    kernel=1
    for idxs in exact.values(): kernel*=math.factorial(len(idxs))
    # group exact classes by sig
    bysig=defaultdict(list)
    for c,idxs in exact.items(): bysig[tuple(sorted(c))].append((c,idxs))
    sig_classes=[v for v in bysig.values()]
    # enumerate size-preserving permutations of exact classes within each sig group
    def class_perms(group):
        n=len(group)
        res=[]
        for perm in itertools.permutations(range(n)):
            if all(len(group[r][1])==len(group[perm[r]][1]) for r in range(n)):
                res.append(perm)
        return res
    choices=[class_perms(g) for g in sig_classes]
    valid_perms=[]
    pset=set(profs)
    for combo in itertools.product(*choices):
        mp={}
        for g,perm in zip(sig_classes,combo):
            for r,dst in enumerate(perm):
                s_idxs=g[r][1]; d_idxs=g[dst][1]
                for o,nw in zip(s_idxs,d_idxs): mp[o]=nw
        newset=set()
        for p in profs:
            q=[0]*L
            for o,nw in mp.items(): q[nw]=p[o]
            newset.add(tuple(q))
        if newset==pset:
            valid_perms.append(mp)
    effective=len(valid_perms)
    nontriv=[mp for mp in valid_perms if any(mp[i]!=i for i in range(L))]
    return dict(L=L,m=m,kernel=kernel,eff=effective,full=kernel*effective,
                zero_cols=sum(1 for c in cols if all(v==0 for v in c)),
                eff_perms=[tuple(sorted(mp.items())) for mp in nontriv[:4]],
                n_eff_nontriv=len(nontriv))

U=universe_q28(28)
print('U',len(U))
open28=set(tuple(p) for p in json.load(open(R+'/depth28/q28_open_residual_v2.json')))
rm=set(tuple(json.loads(l)['p']) for l in open(R+'/depth28/q28_residual_after_margin.jsonl'))
cert=rm-open28; margin=U-rm
assert open28<=rm<=U and open28.isdisjoint(cert)
print('partition',len(cert),len(open28),len(margin))

# stabilizers open28 slices
for n in sorted(set(sum(p) for p in open28)):
    profs=[p for p in open28 if sum(p)==n]
    st=stabilizer_stats(profs)
    print('open28 slice',n,'m',len(profs),'eff',st['eff'],'kernel',st['kernel'],'full',st['full'],'nonzero_eff',st['n_eff_nontriv'])

# conjugation
def conjugate(p,n,L):
    alpha=(p[0]-1,)+tuple(p[1:L])
    S=0; counts=[0]*n
    for i in range(L-1):
        S+=alpha[i]
        counts[S-1 if False else S]+=0 # placeholder
    # beta length n: beta[j-1] = #{i in 1..L-1: S_i = j-1}
    beta=[0]*n
    S=0
    for i in range(L-1):
        S+=alpha[i]
        beta[S]+=1
    # p*_1=beta_1+1
    out=(beta[0]+1,)+tuple(beta[1:])
    return out

conj_stats={}
for n in sorted(set(sum(p) for p in U)):
    J=CC.Jmin(28,n,CC.CH_closed); L=J-1
    sl=[p for p in U if sum(p)==n]
    inU=0; out=[]
    for p in sl:
        ps=conjugate(p,n,L)
        # check sum = L and length n
        assert sum(ps)==L and len(ps)==n
        padded=tuple(ps)+(0,)*(26-n) if n<=26 else tuple(ps)
        if padded in U: inU+=1
        else: out.append((p,ps))
    print('conj slice n',n,'L',L,'count',len(sl),'inU',inU,'out',len(out),'sample_out',out[:2])
    conj_stats[n]=(len(sl),inU,out[:3])

# verify involution on all profiles of all slices where target slice exists? Compute p** using L*=n (since p* has sum L and parts count n)
bad=0
for n in sorted(set(sum(p) for p in U)):
    J=CC.Jmin(28,n,CC.CH_closed); L=J-1
    for p in [p for p in U if sum(p)==n]:
        ps=conjugate(p,n,L)
        p2=conjugate(ps,L,n)
        if p2!=p[:n] and tuple(p2)+(0,)*(26-n)!=p: bad+=1
print('conj involution bad',bad)

# H mirror stats
mirror_stats=[]
for q in range(7,13):
    fs=farey_sequence(q)
    for n in range(3,q):
        vals=[]; cells=[]
        for i in range(len(fs)-1):
            a,b=fs[i]; c,d=fs[i+1]
            vals.append(G_mid(q,n,a,b,c,d)); cells.append((a,b,c,d))
        m=min(vals); opt=[cells[i] for i,v in enumerate(vals) if v==m]
        def refl(x):
            a,b,c,d=x; return (d-c,d,b-a,b)
        optset=set(opt); imgs=set(refl(x) for x in opt)
        inv=(imgs==optset)
        # value at mirror of optimal cells (best among mirrors)
        valmap={c:v for c,v in zip(cells,vals)}
        mirvals=[valmap[refl(x)] for x in opt]
        mirror_stats.append((q,n,m,len(opt),inv,min(mirvals)-m))
print('H mirror: cases',len(mirror_stats),'invariant count',sum(1 for x in mirror_stats if x[4]),'min gap',min(x[5] for x in mirror_stats),'gaps',sorted(set(x[5] for x in mirror_stats)))
from collections import Counter
print('gaps counter',Counter(x[5] for x in mirror_stats))

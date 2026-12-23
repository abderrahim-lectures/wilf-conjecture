import json, os, itertools
from collections import defaultdict, Counter
R='../../../research/corrected-depth-6'; R4='../../../research/corrected-depth-4'
def load(path): return json.load(open(path))
lists={
 '148':load(R4+'/audit_m8_support_farey/certs/open_148_profiles.json'),
 '113':load(R4+'/audit_m8_support_farey/certs/remaining_open_after_m8.json'),
 '72':load(R+'/farey_m7/remaining_open_after_m7.json'),
 '66':load(R+'/farey_m1/work/remaining_after_m1.json'),
}
def stab_stats(profiles):
    # profiles: list of same length L tuples (same q slice)
    if not profiles: return None
    L=len(profiles[0]); m=len(profiles)
    cols=[tuple(p[i] for p in profiles) for i in range(L)]
    sigs=[tuple(sorted(c)) for c in cols]
    # classes of identical sig
    classes=defaultdict(list)
    for i,s in enumerate(sigs): classes[s].append(i)
    # kernel: identical full column vector
    kclasses=defaultdict(list)
    for i,c in enumerate(cols): kclasses[c].append(i)
    import math
    kernel=1
    for v in kclasses.values(): kernel*=math.factorial(len(v))
    # effective groups: for each sig class, distinct column vectors
    eff_groups=[]
    for s,idxs in classes.items():
        vecs=defaultdict(list)
        for i in idxs: vecs[cols[i]].append(i)
        eff_groups.append(list(vecs.values()))
    total_eff=1
    found=[]
    # brute force permutations among distinct groups only (representative per identical vec)
    def rec(g, perm_so_far):
        nonlocal total_eff
        if g==len(eff_groups):
            # apply perm mapping representative coords; check set equality
            mapping={}
            for (oldvals,newvals) in zip(rep_coords, perm_so_far):
                for o,nw in zip(oldvals,newvals): mapping[o]=nw
            # apply to profile set; need mapping complete on coordinates? coords not in any? all in classes; identical vectors map among themselves identity within vector group -> define mapping inside groups as zip in order? For checking set equality, we can map each coordinate to perm_so_far representative but within identical-vector group choose identity mapping; does it matter? Identical column coordinates swapping changes no profile, so define mapping for all coords in group same order.
            newset=set()
            for p in profiles:
                q=[None]*L
                for o,nw in mapping.items(): q[nw]=p[o]
                # coords in identical groups not in reps? we include all coords in each newvals list so all mapped
                newset.add(tuple(q))
            if newset==set(profiles):
                total_eff*=1 # one valid perm; actually count via loops
                found.append(tuple(sorted(mapping.items())))
            return
        oldvals, groups = eff_groups[g]
        # groups is list of coordinate lists each with identical col vector
        for perm in itertools.permutations(range(len(groups))):
            # count multiplicity: permutations mapping groups to groups
            # build mapping group(r) -> group(perm[r]) pair coordinates in order
            mp={}
            for r,dst in enumerate(perm):
                for o,nw in zip(groups[r], groups[dst]): mp[o]=nw
            perm_so_far.append((oldvals, [(o,mp[o]) for o in oldvals]))
        # simpler iterative approach below
    # Let's implement straightforward: enumerate permutations of distinct vector groups within each sig class, count each; check set equality once per representative choice mapping with within-group identity
    # Build list of groups by sig
    sig_groups=[]
    for s,idxs in classes.items():
        vecs=defaultdict(list)
        for i in idxs: vecs[cols[i]].append(i)
        sig_groups.append(list(vecs.values()))
    # check identity counts; enumerate product of permutations of group indices in each sig class
    ranges=[list(itertools.permutations(range(len(g)))) for g in sig_groups]
    eff_valid=0; examples=[]
    for choices in itertools.product(*ranges):
        mp={}
        for g,choice in zip(sig_groups,choices):
            for r,dst in enumerate(choice):
                for o,nw in zip(g[r],g[dst]): mp[o]=nw
        newset=set()
        for p in profiles:
            q=[0]*L
            for o,nw in mp.items(): q[nw]=p[o]
            newset.add(tuple(q))
        if newset==set(profiles):
            eff_valid+=1
            if examples==[] or len(examples)<4:
                if any(mp[i]!=i for i in mp): examples.append(mp)
    return dict(L=L,m=m,kernel=kernel,full=kernel*eff_valid,eff=eff_valid,
                nsig=len(classes), nsiggroups=[len(g) for g in sig_groups],
                zero_cols=sum(1 for c in cols if all(v==0 for v in c)),
                examples=examples[:2])

for name,lst in lists.items():
    # group by q
    byq=defaultdict(list)
    for x in lst: byq[(x['q'],x['n'])].append(tuple(x['p']))
    print('===',name)
    neff=0; ntriv=0; total=0
    for key in sorted(byq):
        q,n=key; profs=byq[key]
        st=stab_stats(profs)
        total+=1
        if st['eff']>1:
            neff+=1
            print('  nontrivial',key,st)
        else: ntriv+=1
        if len(profs)>0 and key[0] in (8,9) and len(byq[key])<=8:
            pass
    print(' slices',total,'trivial eff',ntriv,'nontrivial',neff)
    # aggregate full order and zero cols
    print(' sample', sorted(byq)[:1], stab_stats(byq[sorted(byq)[0]]))

# support q8/q10
for q in (8,10):
    profs=[(3,)+(0,)*(q-2),(2,1)+(0,)*(q-3),(1,2)+(0,)*(q-4)]
    print('support',q,stab_stats(profs))

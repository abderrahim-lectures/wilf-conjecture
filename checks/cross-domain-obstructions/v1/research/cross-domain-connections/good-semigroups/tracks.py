from gs import GoodSemigroup, EX_SMALL
from ia import Gamma, all_irreducibles, parse_gamma

def to_pair_alpha(a):
    # alpha in Gamma: either (a,b) finite or (a,'inf') or ('inf',b)
    a1,b1=parse_gamma(a)
    return a1,b1

def tmin_pair(x,y):
    a1,b1=x; a2,b2=y
    a = None if (a1 is None and a2 is None) else (a2 if a1 is None else (a1 if a2 is None else min(a1,a2)))
    b = None if (b1 is None and b2 is None) else (b2 if b1 is None else (b1 if b2 is None else min(b1,b2)))
    return (a,b)

def label(p):
    a,b=p
    if b is None: return (a,'inf')
    if a is None: return ('inf',b)
    return (a,b)

class TrackTools:
    def __init__(self,S):
        self.S=S; self.G=Gamma(S)
        fin,i1,i2=all_irreducibles(self.G)
        # remove 0
        fin=[p for p in fin if p!=(0,0)]
        self.I_fin=set(fin); self.I_i1=set(i1); self.I_i2=set(i2)
        self.I_labels=set(fin)|set(i1)|set(i2)
        # IA
        af,ai1,ai2=self.G.IA()
        self.IA_fin=[p for p in af if p!=(0,0)]
        self.IA_labels=set(self.IA_fin)|set(ai1)|set(ai2)
        self.IA_list=self.IA_fin+ai1+ai2
    def in_S(self,pair):
        a,b=pair
        if a is None or b is None: return False
        return (a,b) in self.S
    def is_I(self,pair):
        return label(pair) in self.I_labels
    def Delta_S(self,pair):
        # finite pair (a,b) -> list of pairs in S in Delta_1 or Delta_2, potentially extending beyond conductor
        a,b=pair
        if a is None or b is None: return None
        res=[]
        S=self.S; c1,c2=S.c
        # same first a, y>b: check y up to c2; for y>c2 membership same as (a,c2)
        for y in range(b+1, c2+1):
            if (a,y) in S: res.append((a,y))
        if b < c2 and (a,c2) in S:
            # y>c2 all in S? (a,y) clamps to (a,c2) in S for y>=c2. yes
            # include a few beyond to check irreducibility
            for y in range(c2+1, c2+self.G.e[1]+2):
                if (a,y) in S: res.append((a,y))
        for x in range(a+1, c1+1):
            if (x,b) in S: res.append((x,b))
        if a < c1 and (c1,b) in S:
            for x in range(c1+1, c1+self.G.e[0]+2):
                if (x,b) in S: res.append((x,b))
        return res
    def lower_Delta2(self,pair):  # _2Delta^S(alpha)
        a,b=pair
        if a is None or b is None:
            if a is None and b is not None:
                # alpha=(inf,b): _2Delta = all (x,b) in S, x in Z
                c1=self.S.c[0]
                res=[(x,b) for x in range(0,c1+self.G.e[0]+3) if (x,b) in self.S]
                # beyond c1 membership stabilises to (c1,b) in S; if present mark a sentinel flag by adding c1+e+2 points (all reducible eventually)
                return res
            return []
        return [(x,b) for x in range(0,a) if (x,b) in self.S]
    def lower_Delta1(self,pair):
        a,b=pair
        if a is None or b is None:
            if a is not None and b is None:
                # alpha=(a,inf): _1Delta = all (a,y) in S, y in Z
                c2=self.S.c[1]
                return [(a,y) for y in range(0,c2+self.G.e[1]+3) if (a,y) in self.S]
            return []
        return [(a,y) for y in range(0,b) if (a,y) in self.S]
    def piece(self,x,y):
        # x,y labels in IA
        px=to_pair_alpha(x); py=to_pair_alpha(y)
        # comparability: x<=y coordinatewise? with None=inf.
        def leq(p,q):
            a1,b1=p;a2,b2=q
            ok1 = (a2 is None) or (a1 is not None and a1<=a2)
            ok2 = (b2 is None) or (b1 is not None and b1<=b2)
            return ok1 and ok2
        if leq(px,py) or leq(py,px): return False
        g=tmin_pair(px,py)
        if g[0] is None or g[1] is None:
            # gamma infinite? Delta^S(gamma) for infinite element? definitions only finite? Delta^S(α) defined for finite α; for α infinite Δ_i((α1,∞))? in emb.tex Δ_i extension for infinite not given (only _iΔ). Delta^S for infinite elements: (α1,∞) ∈ S^∞; Δ(α1,∞)? maybe not used because pieces between one finite and one infinite could have γ finite? tmin of (a,b) finite and (a',∞): (min(a,a'),b) finite. tmin of (a,∞),(∞,b) = (a,b) finite. tmin of two inf1: (min a, ∞) infinite. Could two inf1 be incomparable? (a,∞) vs (a',∞) are comparable by a. So incomparable pairs have at most one inf in each coord; tmin finite except inf1+inf2 gives finite; inf1 + finite gives finite; inf2 + finite gives finite. Wait inf1+inf1 comparable. So tmin finite for incomparable pairs. Good.
            return False
        D=self.Delta_S(g)
        if D is None: return False
        for p in D:
            if not self.is_I(p):
                return False
        return True
    def valid_track(self, seq):
        # seq list labels IA with increasing first coord
        if len(seq)==0: return False
        # check 2Delta^S(first) subset I
        p0=to_pair_alpha(seq[0]); pn=to_pair_alpha(seq[-1])
        for p in self.lower_Delta2(p0):
            if not self.is_I(p): return False
        for p in self.lower_Delta1(pn):
            if not self.is_I(p): return False
        for i in range(len(seq)-1):
            if not self.piece(seq[i],seq[i+1]): return False
        # also first coordinates increasing
        xs=[to_pair_alpha(s)[0] for s in seq]
        if any(xs[i] is None for i in range(len(xs))): return False
        if not all(xs[i]<xs[i+1] for i in range(len(xs)-1)): return False
        return True
    def track_set(self, seq):
        # returns set of labels in T
        T=set(seq)
        p0=to_pair_alpha(seq[0]); pn=to_pair_alpha(seq[-1])
        T |= set(label(p) for p in self.lower_Delta2(p0))
        T |= set(label(p) for p in self.lower_Delta1(pn))
        for i in range(len(seq)-1):
            g=tmin_pair(to_pair_alpha(seq[i]),to_pair_alpha(seq[i+1]))
            D=self.Delta_S(g) or []
            T |= set(label(p) for p in D)
        return T
    def all_tracks(self):
        # find all sequences? brute force DFS over IA sorted by first coord
        from functools import lru_cache
        IAl=sorted(self.IA_list, key=lambda z:(to_pair_alpha(z)[0] if to_pair_alpha(z)[0] is not None else 10**9, z))
        tracks=set()
        n=len(IAl)
        # DFS sequences
        def dfs(seq, used):
            if self.valid_track(seq):
                ts=frozenset(self.track_set(seq))
                tracks.add(ts)
            if len(seq)>0 and len(seq)>8: return
            last=seq[-1] if seq else None
            for cand in IAl:
                if cand in used: continue
                if last is not None:
                    xl=to_pair_alpha(last)[0]; xc=to_pair_alpha(cand)[0]
                    if xl is None or xc is None or not (xc>xl): continue
                    if not self.piece(last,cand): continue
                # for first element check? valid_track checks lower conditions only when checking whole seq; can continue
                dfs(seq+[cand], used|{cand})
        # too many; limit starting elements with valid lower condition maybe
        for a in IAl:
            pa=to_pair_alpha(a)
            ok=True
            for p in self.lower_Delta2(pa):
                if not self.is_I(p): ok=False;break
            if ok:
                dfs([a],{a})
        return tracks

from gs import GoodSemigroup, EX_SMALL, clamp_pt

def multiplicity_vector(S):
    c=S.c
    # min coordinatewise of S\{0}: since S cofinite and local, minimal elements have coords <= c
    pts=[p for p in S.small if p!=(0,0)]
    e1=min(p[0] for p in pts)
    e2=min(p[1] for p in pts)
    return (e1,e2)

class Gamma:
    def __init__(self,S):
        self.S=S; self.c=S.c
        self.e=multiplicity_vector(S)
        self.C1=self.c[0]+self.e[0]
        self.C2=self.c[1]+self.e[1]
    def in_finite_S(self,a,b):
        return (a,b) in self.S
    def is_inf1(self,a):  # (a,inf)
        return self.S.__contains__((a,self.c[1]))
    def is_inf2(self,b):
        return self.S.__contains__((self.c[0],b))
    def finite_members(self, bound=None):
        if bound is None: bound=(self.C1,self.C2)
        B1,B2=bound
        return [(a,b) for a in range(B1+1) for b in range(B2+1) if (a,b) in self.S]
    def absolutes_finite(self):
        S=self.S
        absf=[]
        # finite absolute: in S, and no Delta_1 or Delta_2 member in S.
        # if a>=c1 then (a+1,b) in S -> not absolute. similarly b>=c2.
        for (a,b) in S.small:  # <= c
            if (a,b)==(0,0): pass
            # check row to right: any (x,b) in S x>a
            # if a>=c1: (a+1,b) in S automatically -> not absolute
            if a>=self.c[0]: continue
            if b>=self.c[1]: continue
            # note (c1,c2) in S; if a<c1 then (c1,b)? not necessarily in S; check all x in a+1..c1 and beyond c1: beyond clamps to (c1,b)
            ok=True
            for x in range(a+1, self.c[0]+1):
                if (x,b) in S.small: ok=False;break
            if ok:
                # beyond c1 clamp to (c1,b) already checked
                pass
            if not ok: continue
            for y in range(b+1, self.c[1]+1):
                if (a,y) in S.small: ok=False;break
            if ok:
                absf.append((a,b))
        return absf
    def absolutes_infinite(self):
        S=self.S; c1,c2=self.c
        # (a,inf) in Gamma iff (a,c2) in S. Absolute (all infinite are absolute per Def E5)
        inf1=[(a,'inf') for a in range(0,self.C1+1) if self.is_inf1(a)]
        inf2=[('inf',b) for b in range(0,self.C2+1) if self.is_inf2(b)]
        return inf1,inf2
    def is_irreducible_finite(self,a,b):
        # alpha=(a,b) in S nonzero; check decompositions alpha=beta+gamma, beta,gamma in Gamma nonzero, neither==alpha
        if (a,b)==(0,0): return False
        # beta=(x,y) finite in S, 0<=x<=a, 0<=y<=b, gamma=(a-x,b-y) in S; both nonzero
        for x in range(a+1):
            for y in range(b+1):
                if (x,y)==(0,0) or (x,y)==(a,b): continue
                if (a-x,b-y)==(0,0) or (a-x,b-y)==(a,b): continue
                if (x,y) in self.S and (a-x,b-y) in self.S:
                    return False
        # decompositions involving infinite: if alpha finite, sum of anything with an inf coordinate is inf, so none.
        return True
    def is_irreducible_inf1(self,a):
        # alpha=(a,inf); decomposition into nonzero beta+gamma = alpha.
        # possibilities: finite + inf1, or inf1+inf1 (first coords positive sum to a)
        # finite beta=(x,y) x>0 (since nonzero and if x=0 then (0,y) in S -> y=0 => zero); gamma=(a-x,inf) in Gamma, a-x>0? if a-x=0 then (0,inf) not in Gamma; x=a gives gamma zero? (0,inf) not in Gamma indeed. so x in 1..a-1 maybe also x=a with gamma=(0,inf) no.
        for x in range(1,a):
            # finite (x,y) in S nonzero exists? x ∈ proj S and some y; (x,y) in S for some y => any y with (x,y) in S
            # check if there exists y with (x,y) in S and (a-x,inf) in Gamma
            if self.is_inf1(a-x) and any((x,y) in self.S for y in range(self.c[1]+1)):
                return False
        return True
    def is_irreducible_inf2(self,b):
        for y in range(1,b):
            if self.is_inf2(b-y) and any((x,y) in self.S for x in range(self.c[0]+1)):
                return False
        return True
    def IA(self):
        S=self.S
        finite_abs=self.absolutes_finite()
        IA_f=[p for p in finite_abs if self.is_irreducible_finite(*p)]
        inf1,inf2=self.absolutes_infinite()
        IA_inf1=[(a,'inf') for (a,_) in inf1 if self.is_irreducible_inf1(a)]
        IA_inf2=[('inf',b) for (_,b) in inf2 if self.is_irreducible_inf2(b)]
        return IA_f, IA_inf1, IA_inf2

if __name__=='__main__':
    S=GoodSemigroup(set(EX_SMALL),(20,14))
    G=Gamma(S)
    print("mult e",G.e)
    print("abs finite",G.absolutes_finite())
    IA_f,IA_i1,IA_i2=G.IA()
    print("IA finite",IA_f)
    print("IA inf1",IA_i1)
    print("IA inf2",IA_i2)
    print("size",len(IA_f)+len(IA_i1)+len(IA_i2))

def all_irreducibles(G):
    S=G.S
    fin=[]
    # Observation E4: finite irreducible has not (a>=c1+e1 and b>=c2+e2); and if one coord >= c+e, still could be irreducible? E4 says both; but if a>=C1 and b<C2, possible? Bound search C1,C2 sufficient: if a>C1 and b<=C2 maybe still irreducible? paper says small(Gamma)∪B and subtract k*e for not in those; elements outside small∪B beyond? Hmm let's search up to C1+? Use bound (C1,C2) maybe enough since beyond C1 or C2 in one coordinate: check.
    for a in range(G.C1+1):
        for b in range(G.C2+1):
            if (a,b) in S and G.is_irreducible_finite(a,b):
                fin.append((a,b))
    inf1=[]
    for a in range(G.C1+1):
        if G.is_inf1(a) and G.is_irreducible_inf1(a):
            inf1.append((a,'inf'))
    inf2=[]
    for b in range(G.C2+1):
        if G.is_inf2(b) and G.is_irreducible_inf2(b):
            inf2.append(('inf',b))
    return fin,inf1,inf2

def Delta_S(G, alpha):
    # return finite elements beta in S with same i coord and other > ; alpha finite (a,b)
    S=G.S
    a,b=alpha
    res=[]
    # Delta_1: same first coord a, second > b
    # search y up to c2 (beyond c2 clamp to (a,c2); if (a,c2) in S then infinite list; but Delta^S is finite? absolute means empty; for nonabsolute could be infinite)
    # We need whether set is empty or intersects S\I(S); can search up to c2 + something? if y>=c2, clamp to (a,c2). So membership for y>=c2 same as (a,c2).
    for y in range(b+1, G.c[1]+1):
        if (a,y) in S: res.append((a,y))
    if b < G.c[1] and (a,G.c[1]) in S:
        # then all y>c2 also in S -> mark sentinel? But if so alpha not absolute; and there are infinitely many
        res.append(('inf_y', a))  # sentinel indicating infinite family at (a,c2) in S
    # Delta_2: same second coord b, first > a
    for x in range(a+1, G.c[0]+1):
        if (x,b) in S: res.append((x,b))
    if a < G.c[0] and (G.c[0],b) in S:
        res.append(('inf_x', b))
    return res

def is_in_IS(G, alpha, I_fin_set, I_i1_set, I_i2_set):
    if alpha[1]=='inf': return alpha in I_i1_set
    if alpha[0]=='inf': return alpha in I_i2_set
    return alpha in I_fin_set

def product_closure(eta, G):
    # generate semiring <eta>: all tropical sums (min) of products of eta
    # represent elements as ('f',a,b) or ('i1',a) or ('i2',b)
    # compute products up to C1,C2 bounds; products beyond reduce? we need exact elements relevant < alpha <= C
    # We'll compute all products of eta with coords <= C1,C2 (and inf combos), then close under min coordinatewise.
    C1,C2=G.C1,G.C2
    prods=set()
    # normalize eta elements
    def norm(x):
        return x
    # BFS products: start with each eta; multiply by each eta; keep if coords within bounds (infinite stays)
    from collections import deque
    def add_prod(p):
        if p in prods: return False
        prods.add(p); return True
    def mul(p,q):
        # (a,b) with None for inf
        a1,b1=p; a2,b2=q
        if a1 is not None and a2 is not None: a=a1+a2
        else: a=None
        if b1 is not None and b2 is not None: b=b1+b2
        else: b=None
        return (a,b)
    def in_bounds(p):
        a,b=p
        if a is not None and a>C1: return False
        if b is not None and b>C2: return False
        return True
    eta2=[(x[0], None if x[1]=='inf' else x[1]) if (len(x)==2 and x[1]=='inf') else ((None,x[1]) if x[0]=='inf' else (x[0],x[1])) for x in eta]
    # easier: represent ('f',a,b), ('i1',a), ('i2',b)
    def to_pair(x):
        if isinstance(x,tuple) and len(x)==2 and x[1]=='inf': return (x[0],None)
        if isinstance(x,tuple) and len(x)==2 and x[0]=='inf': return (None,x[1])
        return (x[0],x[1])
    def from_pair(p):
        a,b=p
        if b is None: return (a,'inf')
        if a is None: return ('inf',b)
        return (a,b)
    pairs=[to_pair(x) for x in eta]
    prods_pairs=set()
    dq=deque()
    for p in pairs:
        if p not in prods_pairs:
            prods_pairs.add(p); dq.append(p)
    while dq:
        p=dq.popleft()
        for q in pairs:
            r=mul(p,q)
            if in_bounds(r):
                # also need r in Gamma? Since eta⊂Γ_S, products in Γ_S yes.
                if r not in prods_pairs:
                    prods_pairs.add(r); dq.append(r)
    prods=set(from_pair(p) for p in prods_pairs)
    prods.add((0,0))
    # close under tropical sums (coordinatewise min) of products
    # min of Gamma elements: if one is inf1 (a,inf) and other finite (c,d): min=(min(a,c),d)? Actually min((a,∞),(c,d))=(min(a,c),d). If other inf2 (∞,e): min=(a,e) finite.
    def tmin(x,y):
        # x,y tuples from from_pair; parse
        def parse(z):
            if len(z)==2 and z[1]=='inf': return (z[0], None)
            if len(z)==2 and z[0]=='inf': return (None,z[1])
            return (z[0],z[1])
        a1,b1=parse(x); a2,b2=parse(y)
        a = None if (a1 is None and a2 is None) else (a2 if a1 is None else (a1 if a2 is None else min(a1,a2)))
        b = None if (b1 is None and b2 is None) else (b2 if b1 is None else (b1 if b2 is None else min(b1,b2)))
        if a is None and b is None: return None
        return from_pair((a,b))
    changed=True
    while changed:
        changed=False
        cur=list(prods)
        for i in range(len(cur)):
            for j in range(i+1,len(cur)):
                z=tmin(cur[i],cur[j])
                if z is not None and z not in prods:
                    prods.add(z); changed=True
    return prods

if __name__=='__main__':
    S=GoodSemigroup(set(EX_SMALL),(20,14))
    G=Gamma(S)
    fin,inf1,inf2=all_irreducibles(G)
    print("I(S) finite n",len(fin),fin)
    print("I(S) inf1",inf1)
    print("I(S) inf2",inf2)
    eta=[(4,3),(8,'inf'),(13,11)]
    sg=product_closure(eta,G)
    print("sgen eta size",len(sg))
    print(sorted(sg, key=lambda z:(str(z[0]),str(z[1])))[:50])

def parse_gamma(z):
    if len(z)==2 and z[1]=='inf': return (z[0], None)
    if len(z)==2 and z[0]=='inf': return (None, z[1])
    return (z[0], z[1])

def sgen_coords(sg):
    # return sets of finite points, inf1 a's, inf2 b's
    fin=set(); i1=set(); i2=set()
    for z in sg:
        a,b=parse_gamma(z)
        if a is not None and b is not None: fin.add((a,b))
        elif b is None: i1.add(a)
        elif a is None: i2.add(b)
    return fin,i1,i2

def delta_lower_sets(S, alpha):
    # for finite alpha=(a,b) return sets of y<a with (a,y) in S and x<a? actually _1Delta^S(alpha) = (a,y) in S with y<b ; _2Delta^S = (x,b) in S x<a
    a,b=alpha
    _1=[y for y in range(0,b) if (a,y) in S]
    _2=[x for x in range(0,a) if (x,b) in S]
    return _1,_2

def reducible_by(alpha, eta_sg, S, G):
    fin_sg,i1_sg,i2_sg=sgen_coords(eta_sg)
    c1,c2=G.c; e1,e2=G.e
    if alpha[1]=='inf':
        a=alpha[0]
        # y values with (a,y) in S: need conductor ~y
        # compute ~y: smallest y0 such that for all y>=y0 (a,y) in S. membership clamps: (a,y) in S iff (min(a,c1), min(y,c2)) in small.
        # for y>=c2, membership = (min(a,c1), c2) in S. Since (a,inf) in Gamma, (a,c2) in S, so y>=c2 always in S. So ~y <= c2.
        # find first y0 with all y in [y0,c2] in S
        y0=None
        for t in range(c2+1):
            if all((a,y) in S for y in range(t,c2+1)):
                y0=t; break
        # _1Delta^eta = y with (a,y) in sgen
        ys=[y for y in range(0, G.C2+1) if (a,y) in fin_sg]  # could sgen have y beyond C2? no relevant to delta? Delta has no bound, max y might exceed C2? bound by C2? gamma elements with big y maybe; but _1delta^eta max y could be >C2. Let's search fin_sg all y.
        ys=[y for (x,y) in fin_sg if x==a]
        if not ys: return False
        d1=max(ys)
        # Y = {y in [d1, max(y0,d1)+e2-1] : (a,y) in S}
        hi=max(y0,d1)+e2-1
        Y=[y for y in range(d1,hi+1) if (a,y) in S]
        # for all y in Y exists (x,y) in sgen with x>a
        for y in Y:
            if not any((x>a) and ((x,y) in fin_sg) for x in range(0,G.C1+1)):
                return False
        return True
    if alpha[0]=='inf':
        b=alpha[1]
        x0=None
        for t in range(c1+1):
            if all((x,b) in S for x in range(t,c1+1)):
                x0=t; break
        xs=[x for (x,y) in fin_sg if y==b]
        if not xs: return False
        d2=max(xs)
        hi=max(x0,d2)+e1-1
        X=[x for x in range(d2,hi+1) if (x,b) in S]
        for x in X:
            if not any((y>b) and ((x,y) in fin_sg) for y in range(0,G.C2+1)):
                return False
        return True
    # finite alpha=(a,b)
    a,b=alpha
    # _1Delta^eta: (a,y) in sgen with y<b ; strict less
    ys=[y for (x,y) in fin_sg if x==a and y<b]
    xs=[x for (x,y) in fin_sg if y==b and x<a]
    cond1=False; cond2=False
    if ys:
        d1=max(ys)
        dS1=max([y for y in range(0,b) if (a,y) in S], default=None)
        if dS1 is None: dS1=d1
        Y=[y for y in range(d1, dS1+1) if (a,y) in S]
        cond1=True
        for y in Y:
            if not any(x>a and ((x,y) in fin_sg) for x in range(0,G.C1+1)):
                cond1=False;break
    if xs:
        d2=max(xs)
        dS2=max([x for x in range(0,a) if (x,b) in S], default=None)
        if dS2 is None: dS2=d2
        X=[x for x in range(d2,dS2+1) if (x,b) in S]
        cond2=True
        for x in X:
            if not any(y>b and ((x,y) in fin_sg) for y in range(0,G.C2+1)):
                cond2=False;break
    return cond1 or cond2

def red(eta, IA_all, S, G):
    # eta list; IA_all list of tuples
    cur=set(eta)
    while True:
        sg=product_closure(list(cur), G)
        new=set(cur)
        for alpha in IA_all:
            if alpha in cur: continue
            if reducible_by(alpha, sg, S, G):
                new.add(alpha)
        if new==cur: return cur
        cur=new

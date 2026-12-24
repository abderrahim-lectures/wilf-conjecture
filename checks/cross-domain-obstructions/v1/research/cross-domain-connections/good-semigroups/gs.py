from itertools import product

def clamp_pt(p, c):
    return (min(p[0], c[0]), min(p[1], c[1]))

class GoodSemigroup:
    def __init__(self, small, c):
        # small: set of pairs in [0,c1]x[0,c2] containing 0,c; interpreted with clamping
        self.c = tuple(c)
        self.small = frozenset(small)
        assert (0,0) in self.small and self.c in self.small
    def __contains__(self, p):
        return clamp_pt(p, self.c) in self.small
    def members_small(self):
        return sorted(self.small)
    def is_local(self):
        for (a,b) in self.small:
            if (a==0 or b==0) and (a,b)!=(0,0):
                return False
        return True
    def check_closed_add(self):
        c=self.c
        for p in self.small:
            for q in self.small:
                if clamp_pt((p[0]+q[0],p[1]+q[1]), c) not in self.small:
                    return False,(p,q)
        return True,None
    def check_G1(self):
        for p in self.small:
            for q in self.small:
                if (min(p[0],q[0]),min(p[1],q[1])) not in self.small:
                    return False,(p,q)
        return True,None
    def check_G3(self):
        c=self.c
        # for each alpha,beta in S (clamped representatives suffice? need all S elements, but membership only depends on clamp; choose alpha,beta in box [0,c1]x[0,c2] plus consider beyond)
        # G3 for d=2: if alpha != beta share coordinate i, exists eps in S with eps_i > alpha_i and eps_j >= min (equality if differ)
        # Since S cofinite, if alpha_i = c_i? then eps with eps_i > c_i exists iff alpha in S (take eps = alpha + e_i? membership of alpha+e_i equals clamp = alpha when alpha_i=c_i, so alpha+e_i in S). Yes always.
        # If alpha_i < c_i: need eps in S with eps_i in (alpha_i, c_i] or >c_i; clamped point has coord > alpha_i.
        for p in self.small:
            for q in self.small:
                if p==q: continue
                a,b=p; a2,b2=q
                if a==a2:  # share first coordinate, need eps with eps1>a, eps2>=min(b,b2) (equality if b!=b2 else any >=)
                    j=1
                    if b!=b2:
                        target=(a,b) if b<b2 else (a,b2)  # eps2 must equal min
                        bmin=min(b,b2)
                    else:
                        bmin=b
                    ok=False
                    # search eps1 in (a, c1], eps2 = bmin if differ else >=bmin? G3 says if alpha_j != beta_j equality holds, else >= min? In def: eps_j >= min for each j neq i (if alpha_j != beta_j, equality holds). Since p,q share i and differ in other coord, equality holds in other coord -> eps2 = bmin.
                    if b!=b2:
                        for e1 in range(a+1, c[0]+1):
                            if (e1,bmin) in self.small:
                                ok=True;break
                        if not ok and a>=c[0]: ok=True
                    else:
                        # p,q share both coords => p==q excluded. so cannot happen
                        ok=True
                    if not ok: return False,(p,q)
                elif b==b2: # share second coordinate, need eps2>b, eps1=a if a!=a2
                    if a!=a2:
                        amin=min(a,a2)
                        ok=False
                        for e2 in range(b+1, c[1]+1):
                            if (amin,e2) in self.small:
                                ok=True;break
                        if not ok and b>=c[1]: ok=True
                        if not ok: return False,(p,q)
        return True,None
    def check_good(self):
        return self.is_local() and self.check_closed_add()[0] and self.check_G1()[0] and self.check_G3()[0]
    def conductor_is_minimal(self):
        # check no delta < c coordinatewise with delta+N^2 subset S
        c=self.c
        for d1 in range(c[0]+1):
            for d2 in range(c[1]+1):
                if (d1,d2)>=(c[0],c[1]): continue
                if (d1,d2)==c: continue
                # rectangle [d1,c1]x[d2,c2] subset small?
                if all((x,y) in self.small for x in range(d1,c[0]+1) for y in range(d2,c[1]+1)):
                    return False,(d1,d2)
        return True,None
    def length(self):
        c1,c2=self.c
        S1=sorted(set(a for (a,b) in self.small))
        # S_1 projection: a such that exists b (min(a,c1),min(b,c2)) in small. For a<=c1: a in proj iff exists b with (a,b) in small. For a>c1: clamps to c1; is c1 in proj? if exists b with (c1,b) in small yes (c1,c2) so yes.
        l1=len([a for a in S1 if a < c1])
        # slice at c1: (c1,b) in S for b<c2: b such that (c1,b) in small (since b<c2)
        l2=len([b for b in range(c2) if (c1,b) in self.small])
        return l1+l2, (l1,l2)
    def csum(self):
        return sum(self.c)
    def genus(self):
        l,_=self.length()
        return self.csum()-l

EX_SMALL = [(0,0),(4,3),(8,6),(8,9),(8,11),(8,12),(8,13),(8,14),(9,6),
 (12,9),(12,11),(12,12),(12,13),(12,14),(13,9),(13,11),
 (15,9),(16,12),(16,13),(16,14),(17,12),(17,13),(17,14),
 (18,12),(18,13),(19,12),(20,14)]

if __name__=='__main__':
    S=GoodSemigroup(set(EX_SMALL),(20,14))
    print("num small",len(S.small))
    print("good?",S.check_good(), S.check_closed_add(), S.check_G1(), S.check_G3())
    print("conductor minimal?",S.conductor_is_minimal())
    print("c_S",S.csum(),"length",S.length(),"genus",S.genus())
    S1=sorted(set(a for a,b in S.small)); S2=sorted(set(b for a,b in S.small))
    print("S1 coords",S1)
    print("S2 coords",S2)
    print("elements with x=c1:",[(20,b) for b in range(15) if (20,b) in S.small])
    print("elements with y=c2:",[(a,14) for a in range(21) if (a,14) in S.small])

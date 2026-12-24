"""Exact verification of Maugeri-Zito Example 3.8 (arXiv:1907.01315v2).
All arithmetic integer.  Run: python3 verify_example.py
"""
import sys
sys.path.insert(0, '.')
from gs import GoodSemigroup
from ia import Gamma, red, all_irreducibles
from tracks import TrackTools
from itertools import combinations

EX_SMALL = [(0,0),(4,3),(8,6),(8,9),(8,11),(8,12),(8,13),(8,14),(9,6),
 (12,9),(12,11),(12,12),(12,13),(12,14),(13,9),(13,11),
 (15,9),(16,12),(16,13),(16,14),(17,12),(17,13),(17,14),
 (18,12),(18,13),(19,12),(20,14)]

S = GoodSemigroup(set(EX_SMALL),(20,14))
assert len(S.small) == 27
assert S.is_local()
assert S.check_closed_add()[0]
assert S.check_G1()[0]
assert S.check_G3()[0]
assert S.conductor_is_minimal()[0]
l, (l1, l2) = S.length()
cS = S.csum(); g = S.genus()
print("Example 3.8: good semigroup, local =", S.is_local(),
      ", closed under + =", S.check_closed_add()[0],
      ", G1 =", S.check_G1()[0], ", G3 =", S.check_G3()[0],
      ", conductor minimal =", S.conductor_is_minimal()[0])
print("conductor =", S.c, ", c_S =", cS, ", length =", l, "=(l1,l2)=", (l1,l2),
      ", genus =", g)
assert (cS, l, g) == (34, 11, 23)

G = Gamma(S); TT = TrackTools(S)
print("multiplicity vector e =", G.e)
IA = TT.IA_list
print("|I_A(S)| =", len(IA))
print("I_A(S) =", IA)
eta = [(4,3), (8,'inf'), (13,11)]
for x in eta:
    assert x in IA
print("eta =", eta, "subset of I_A(S): OK")

tracks = TT.all_tracks()
print("number of tracks =", len(tracks))
for t in sorted(tracks, key=lambda z:(len(z), sorted(map(str,z)))):
    print("  track size", len(t), ":", sorted(t, key=str))

IAset=set(IA)
edges=[frozenset(x for x in t if x in IAset) for t in tracks]
edges=[e for e in edges if e]
bedim=None; hitting=None
for k in range(1,len(IA)+1):
    for comb in combinations(IA,k):
        cs=set(comb)
        if all(cs & e for e in edges):
            bedim=k; hitting=comb; break
    if bedim: break
print("minimum track hitting-set size = bedim =", bedim, "witness", hitting)
for t in tracks:
    assert any(x in t for x in eta), ("eta misses track", t)
print("eta hits all tracks: OK (necessary condition for a sor)")
print("MZ state edim(S)=3 with the above 3-element sor eta (their GAP check);")
print("our track bound is bedim=2 <= edim=3; exact lower bound requires sor check.")
print("W_good = edim*l - c_S = 3*11 - 34 =", 3*l - cS)
assert 3*l - cS == -1

def proj_elements(S, coord, bound):
    res=set()
    for a in range(bound+1):
        if coord==1:
            if any((a,b) in S for b in range(0,bound+1)): res.add(a)
        else:
            if any((b,a) in S for b in range(0,bound+1)): res.add(a)
    return res

def min_gens(elements, bound):
    E=set(x for x in elements if x<=bound)
    gens=[]
    for x in sorted(E):
        if x==0: continue
        if not any(y in E and (x-y) in E for y in range(1,x)):
            gens.append(x)
    return gens

proj1=proj_elements(S,1,50); proj2=proj_elements(S,2,50)
print("projection S_1 (<=25) =", sorted(x for x in proj1 if x<=25))
print("projection S_2 (<=20) =", sorted(x for x in proj2 if x<=20))
print("min gens S1 =", min_gens(proj1, 60), "min gens S2 =", min_gens(proj2, 60))

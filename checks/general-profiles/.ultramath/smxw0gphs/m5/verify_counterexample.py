#!/usr/bin/env python3
"""Independent exact verifier for candidate counterexample to Phi_q at q=12,n=5."""
from math import comb
from fractions import Fraction

m = 15000
c = 170000
gens = [15000, 18350, 18351, 18361, 18471]
# S = <gens> U [c, inf)
# Build Apéry set relative to m by exploring sums of non-m generators < c+m.
limit = c + m
xs = sorted(gens[1:])
# best[r] = minimum sum of xs with residue r mod m (using only xs, no m)
INF = 10**30
best = [INF]*m
best[0] = 0
# BFS/Dijkstra-like over sums < limit; xs positive, finite combos
stack = [0]
seen = {0}
while stack:
    v = stack.pop()
    r = v % m
    if v < best[r]: best[r] = v
    for x in xs:
        w = v + x
        if w < limit and w not in seen:
            seen.add(w); stack.append(w)
# Since all xs ≡ b>0 mod m and number of terms bounded by limit/min(xs) < 13,
# seen is all sums < limit.
X = [0]*m
for r in range(m):
    top = c + ((r - c) % m)
    v = best[r]
    if v == INF or top < v:
        v = top
    X[r] = v
assert X[0] == 0 and max(X) == c + m - 1
# membership in S
def inS(v):
    return v >= 0 and v >= X[v % m]
# check c-1 gap
assert not inS(c-1), "conductor dropped"
# L = S ∩ [0,c)
L = [v for v in range(c) if inS(v)]
Llen = len(L)
# minimal generators P in [m, c+m): m plus x in X (nonzero) not decomposable
w = [m] + X[1:]
# minpair[r] = min_{a+b=r mod m} w[a]+w[b]
# efficient enough m=15000 -> 225M Python too slow; use convolution via numpy? Instead
# determine decomposability of Apéry x using representations: x=a+b with a,b in S positive.
# Since x <= c+m-1 and any positive S element is either <c+m; use X residues.
# We only need P∩L (below c) and P_q count/alpha_q; compute minpair with numpy int64.
import numpy as np
wa = np.array(w, dtype=np.int64)
# min-plus cyclic convolution via chunk/loop over a (15000 x 15000 ~225M, okay in numpy chunks)
# Actually do 15000 iterations vectorized: minpair = minimum of roll? Each a adds wa[a]+wa shifted.
minpair = np.full(m, 10**18, dtype=np.int64)
for a in range(m):
    # indices (a+b)%m: concatenate wa[a+1:]? shifted
    val = wa[a] + np.roll(wa, -a)  # index r = (a+b)%m? roll -a: array index b -> b+a? check
    # np.roll(wa, -a)[r] = wa[(r+a)%m], so val[r]=wa[a]+wa[r+a] = residues a + (r+a)? no
    # want sum over b: wa[a]+wa[b] at r=(a+b)%m -> b=(r-a)%m -> wa[(r-a)%m] = roll(wa,a)[r]
    val = wa[a] + np.roll(wa, a)
    np.minimum(minpair, val, out=minpair)
# P: m and Apéry nonzero elements x with minpair[x%m] > x
P = [m]
for r in range(m):
    v = X[r]
    if v == 0: continue
    if minpair[r] > v:
        P.append(v)
P.sort()
PcapL = [p for p in P if p < c]
profile = []
rho = 12*m - c
q = 12
def level(y): return (y + rho)//m
profile = [sum(1 for p in PcapL if level(p)==j) for j in range(1,q)]
n = len(PcapL)
# alpha
alpha = [0]*(q+1)
alpha[0] = 1
for r in range(1,m):
    v = X[r]
    j = level(v)
    if 1 <= j <= q-1:
        alpha[j] += 1
# alpha_q = X_q \ P count: X values in I_q that are not in P
Pset=set(P)
alpha[q] = sum(1 for v in X if level(v)==q and v not in Pset)
# d_q directly: x in [c,c+m) that is decomposable in S^*
Dq = [v for v in range(c, c+m) if minpair[v % m] <= v]
dq = len(Dq)
# alternatively D=(S^*+S^*)∩I_q check by membership pairs; minpair criterion exact
W0 = n*Llen - q*dq + rho
F = W0 - rho
def phi(q,n):
    tot = comb(n,3) if n>=3 else 0
    mtmp=0
    for r in range(4,q):
        if n>=2: # C(n+r-2,r) with n>=? comb works if n+r-2 >= r i.e. n>=2
            tot += comb(n+r-2,r) if n+r-2>=r else 0
    return -tot
Phi = phi(q,n)
print('m,c,q,rho',m,c,q,rho)
print('Llen',Llen,'n',n,'PcapL',PcapL,'profile',profile)
print('alpha',alpha,'sumalpha',sum(alpha))
print('dq direct',dq)
print('X in Iq count',sum(1 for v in X if level(v)==q),'Pq count',sum(1 for p in P if level(p)==q))
print('W0',W0,'F',F,'Phi',Phi,'G',F-Phi)
print('c-1 in S?',inS(c-1))
# Check identities
assert dq == sum(alpha), (dq,sum(alpha))
assert Llen == sum((q-i)*alpha[i] for i in range(q)), (Llen,sum((q-i)*alpha[i] for i in range(q)))
print('IDENTITIES OK; COUNTEREXAMPLE' if F<Phi else 'NO COUNTEREXAMPLE')

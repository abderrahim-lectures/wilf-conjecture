# An infinite wild family that is provably not residue-injective

Let `d >= 3` be odd, put `q = d + 1` (so `q >= 4` is even), and let
`m = q^2 + 1`. Define

\[
X_d=\{(i,0,k):i,k\ge0,\ i+k\le d\}\ \cup\ \{(0,j,k):j,k\ge0,\ j+k\le d\},
\]
\[
Y_d=X_d\cup\{(1,1,0)\}\subset\mathbb N^3 .
\]

**Theorem.** For every odd `d >= 3`:
1. `|X_d| = q^2`, `|Y_d| = m = q^2+1`, both are downsets with `|(Y_d)_1| = 3`,
   and `|D(Y_d)| = m-4`.
2. `vm(G(X_d)) = vm(G(Y_d)) = (q^2-4)/2`.  Hence the RIT margin of `X_d` is
   `0`, while the RIT margin of `Y_d` is `-2` (so `Y_d` is wild).
3. There is **no** linear map `phi(i,j,k)=ai+bj+ck (mod m)` injective on `Y_d`.

Thus `Y_d` is an infinite family of exact wild 3-variable downsets, and every
member of the family fails residue injection modulo `|Y_d|`.  This proves
analytically the finite observation of m5 (d=3,5,...,19).

---

## 1. Size and matching number

In a plane triangle `{i+k <= d}` there are `(q+1)q/2` points.  The two planes
of `X_d` meet in the `k`-axis of length `q`, so
`|X_d|=q(q+1)-q=q^2`.  Adding `(1,1,0)` gives `|Y_d|=q^2+1`.  The monomials
`(1,0,0),(0,1,0),(0,0,1)` all lie in `X_d`, hence `|(Y_d)_1|=3`, and
`|D(Y_d)|=m-1-3=q^2-3`.

**Vertices of `G(X_d)`.**  For any finite downset `X`, the vertices of `G(X)`
are exactly `X \ ({0} union Max(X))`: if `u != 0` is not maximal, choose
`w in X` with `w>u`; then `v=w-u` is a nonzero element of `X` (downset) and
`u+v=w in X`.  Conversely an endpoint of such a pair is not maximal.
The maximal elements of `X_d` are the plane points of total degree `d=q-1`;
there are `2q-1` of them.  Hence
\[
|V(G(X_d))|=q^2-1-(2q-1)=q^2-2q.
\]
For `1 <= t <= q-2`, `X_d` has exactly `2t+1` monomials of total degree `t`
(on the two planes, the axis counted once).

**Loops.**  An element `u` of degree `t` is looped iff `2u in X_d`.  For a
plane monomial of degree `t`, `2u` is a plane monomial of degree `2t`, so
`2u in X_d` iff `2t <= q-1`.  Since `q` is even, this means
`t <= q/2 - 1`.  Therefore every vertex of degree `<= q/2-1` is looped and
every vertex of degree `>= q/2` is non-looped.  Put
\[
L=\{\text{looped vertices}\},\qquad |L|=\sum_{t=1}^{q/2-1}(2t+1)=\frac{q^2}{4}-1.
\]
A vertex of degree `>= q/2` cannot be matched to another vertex of degree
`>= q/2` because the sum has degree `>= q > d` and is not in `X_d`; and such
vertices are not looped.  Hence every non-looped vertex which is covered by a
matching must be paired with a distinct vertex of degree `< q/2` (all of
which are looped, so there are `|L|` of them).  Confirming the standard
maximum-weighted-matching formula
\[
\mathrm{vm}(G)=|L|+\max_{M\text{ matching of non-loop edges}}
\sum_{uv\in M}(1_{u\notin L}+1_{v\notin L}),
\]
we obtain the upper bound `vm(G(X_d)) <= |L| + |L| = q^2/2 - 2`.

Conversely, for every `t <= q/2-1` pair the `2t+1` vertices of degree `t`
with distinct vertices of degree `q-1-t` (which is `>= q/2` and `<= q-2`):
on each plane the counts are `t+1 <= (q-1-t)+1`, and the axis vertices can
be assigned to either plane; the sum of two same-plane monomials of degrees
`t` and `q-1-t` is a plane monomial of degree `q-1=d`, hence lies in `X_d`.
This gives a matching covering all `|L|` low-degree vertices and `|L|`
distinct high-degree vertices, i.e. `2|L| = q^2/2 - 2` vertices.  Thus
\[
\mathrm{vm}(G(X_d))=\frac{q^2}{2}-2=\frac{q^2-4}{2}.
\]
With `|D(X_d)|=q^2-4`, the RIT margin is `4*(q^2-4)/2 - 2(q^2-4)=0`.

For `Y_d`, the new point `w=(1,1,0)` is maximal (no plane point is
coordinatewise above it), so it is not a vertex.  The only new pairs
`{u,v}` with `u+v=w` are `{e_1,e_2}`; both endpoints are already looped
vertices (`2e_1,2e_2 in X_d` for `d>=2`), and an edge between two looped
vertices has weight `0` in the weighted matching formula.  No loops change.
Hence `vm(G(Y_d))=vm(G(X_d))` and
\[
4\,\mathrm{vm}(G(Y_d))-2|D(Y_d)|=4\cdot \frac{q^2-4}{2}-2(q^2-3)=-2.
\]
So `Y_d` is wild.

---

## 2. Moment lemma

**Lemma.**  If `phi:Z^3 -> Z/m` is injective on a set `X` with `|X|=m`, then
`phi(X)=Z/m` and for every integer `k>=1`,
\[
\sum_{u\in X}\phi(u)^k\equiv \sum_{r=0}^{m-1}r^k\pmod m.
\]
Proof: injectivity of a map from an `m`-element set into `m` residues is
bijectivity; the second display is just the sum over the same multiset of
residues. `QED`

For `m=q^2+1` with `q` even, `m` is odd and not divisible by `3`, so
`gcd(m,6)=1`.  The target sums for `k=1,2,3` are `0 (mod m)`:
`sum r = m(m-1)/2`, `sum r^2=m(m-1)(2m-1)/6`, `sum r^3=(m(m-1)/2)^2`, and
the denominators are invertible modulo `m`.

---

## 3. The three moment equations for `Y_d`

Let `phi(i,j,k)=a i+b j+c k (mod m)`, put `s=a+b` and `P=ab`.  Summing over
the two plane triangles (and subtracting the double-counted `k`-axis, then
adding `(1,1,0)`) gives the exact integer numerators
\[
6\sum_{Y_d}\phi(u)=L_0,\qquad
12\sum_{Y_d}\phi(u)^2=Q_0,\qquad
120\sum_{Y_d}\phi(u)^3=C_0,
\]
where
\[
L_0=a q^3-aq+6a+bq^3-bq+6b+2cq^3-3cq^2+cq,
\]
\[
\begin{aligned}
Q_0={}&a^2q^4-a^2q^2+12a^2+24ab+acq^4-2acq^3-acq^2+2acq\\
&+b^2q^4-b^2q^2+12b^2+bcq^4-2bcq^3-bcq^2+2bcq\\
&+2c^2q^4-4c^2q^3+4c^2q^2-2c^2q,
\end{aligned}
\]
\[
\begin{aligned}
C_0={}&6a^3q^5-10a^3q^3+4a^3q+120a^3+360a^2b\\
&+6a^2cq^5-15a^2cq^4+15a^2cq^2-6a^2cq+360ab^2\\
&+6ac^2q^5-15ac^2q^4+15ac^2q^2-6ac^2q\\
&+6b^3q^5-10b^3q^3+4b^3q+120b^3\\
&+6b^2cq^5-15b^2cq^4+15b^2cq^2-6b^2cq\\
&+6bc^2q^5-15bc^2q^4+15bc^2q^2-6bc^2q\\
&+12c^3q^5-30c^3q^4+40c^3q^3-30c^3q^2+8c^3q .
\end{aligned}
\]
These are polynomial identities (verified symbolically and by exact integer
evaluation).  Reducing modulo `q^2+1` (i.e. substituting `q^2=-1` and
`q^3=-q`, etc.) gives
\[
L_0\equiv -(q-3)(2s+c),
\]
\[
Q_0\equiv 2\bigl(7s^2-2P+(2q+1)cs+(q-1)c^2\bigr),
\]
\[
C_0\equiv 10\bigl(2q(s^3-3Ps-c^3)+12(s^3-3Ps)+36Ps-3c(s^2-2P)-3c^2s\bigr)
\pmod{q^2+1}.
\]
Consequently, if `phi` is injective on `Y_d`, then `L_0\equiv Q_0\equiv
C_0\equiv0 (mod m)`.

---

## 4. Local contradiction at primes `p != 5`

Suppose first that `m=q^2+1` has a prime divisor `p != 5`.  Since `m` is odd
and `3` does not divide `m`, we have `p>=7`.  Also
`gcd(q-3,q^2+1)` divides `10`; for `p>=7` this gives `p` not dividing
`q-3`.  Reducing `L_0,Q_0,C_0` modulo `p`:

* `L_0=0` gives `2s+c=0`, i.e. `c=-2s (mod p)`.
* Substituting `c=-2s` into `Q_0/2=0` gives
  `7s^2-2P-2(2q+1)s^2+4(q-1)s^2 = s^2-2P = 0`, so
  `P=ab=s^2/2 (mod p)`.
* Substituting `c=-2s` and `P=s^2/2` into the bracket of `C_0/10` gives
  `15 q s^3`.  Since `p>=7`, `15` is invertible modulo `p`, and
  `q^2=-1 (mod p)` makes `q` a unit; hence `s^3=0` and `s=0 (mod p)`.

Now `ab=P=s^2/2=0` and `b=s-a=-a`; hence `-a^2=0`, so `a=b=c=0 (mod p)`.
Thus every coordinate `a,b,c` is divisible by `p`.  Then the image of `phi`
modulo `p` is `{0}`, so `phi` cannot be injective on the `m=q^2+1` elements
of `Y_d` (indeed `phi(Y_d)` modulo `m` has at most `m/p < m` residues).
This contradicts injection.

---

## 5. The leftover case `m=5^e`

The only integer `q` for which `q^2+1` has no prime divisor different from
`5` is `q=2, m=5` (which corresponds to `d=1`, excluded since `d>=3`).
Indeed, `q^2+1=5^e` with `e>=2` is the classical Lebesgue equation
`x^2+1=y^n`, which has no positive integer solutions with `y>1,n>1`
(Lebesgue 1850; equivalently, in `Z[i]`, `q+i` would be associate to
`(2±i)^e`, forcing an imaginary or real part of `(2±i)^e` equal to `±1`,
impossible for `e>=2`; see e.g. the standard proof of Lebesgue's theorem).
For completeness the verifier checks `q^2+1=5^e` has no solution for
`1<=q<=10^5`, `2<=e<=50`, and the remaining `q=2` case is the small tame
shape `{0,e1,e2,e3,e1+e2}` with an explicit injection `(1,2,4)` mod 5.

This completes the proof of the theorem.  In particular `Y_d` (d odd >=3) is
wild and non-residue-injective modulo `|Y_d|` for every odd `d>=3`.

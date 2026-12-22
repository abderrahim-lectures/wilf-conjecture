# Easy-axiom IV — member m2 (swarm `smxyihfw5`, direction d1)

## Restriction of the restricted-H / S4 attack

This package settles the **restricted H inequality in the whole exact
range `eta = 1`** (without assuming `W >= 0`), with sharp constant 2 and
exact equality classification, proves a new ideal-Apéry injection bound, and
derives the `S4` inequality `slack >= 4(e-1)` for `r = e-1, eta = 1`.
For `eta >= 2`, restricted H remains open here; no counterexample was found.
All arithmetic in the verifier and certificate is exact integer arithmetic.

Notation is that of the task:
`e=|P|`, `ell=|L|`, `q=ceil(c/m)`, `rho=qm-c`, `W=e ell-c`,
`c_T=c+alpha`, `eta=ell+alpha-delta=|E cap [0,c_T)|`,
`g=c-ell`.  For a proper nonempty `S`-ideal `E=B+S` with `r=|B|` minimal:
```
slack = 2 r ell + 2(e+r-1) alpha + 2 W - (e+r) delta
      = (e+r)(ell+eta) - 2c + (e+r-2) alpha
      = 2(e+r-1) eta + (e+r-2) delta - 2g,
Hmargin = (e+1)(ell+eta) - 2c = (e-1)ell + (e+1)eta - 2g,
Gmargin = (e+r)(ell+eta) - 2c,
slack = Hmargin + (r-1)(ell+eta) + (e+r-2) alpha.
```
These identities are checked identically in the verifier.

## 1. Ideal-Apéry injection bound

**Theorem 1.1.** Let `E` be a proper nonempty `S`-ideal, with `r` minimal
ideal generators and `eta = ell + alpha - delta = |E cap [0,c_T)|`. Then
```
m - r <= (e - 1) eta.                                             (1.1)
```
In particular, writing `s = m-e` and `d = e-r`, one has
```
s + d <= (e - 1) eta.                                             (1.2)
```

*Proof.* Every minimal ideal generator is an element of `Ap(E,m)`: if
`b = e_i + t m` with `t >= 1`, then `b-m in E`, contradicting minimality.
Let `e_i` (`0 <= i < m`) be the `m` elements of `Ap(E,m)`, and suppose
`e_i` is not minimal.  Then `e_i - x in E` for some `x in S\{0}`.
Write `x` as a sum of minimal generators of `S`, and peel off one summand
`g`: if `e_i-x in E`, then for every summand `g` of `x`, the element
`e_i-g = (e_i-x)+(x-g)` lies in `E+S = E`.  Choose such a minimal
generator `g`.  It cannot be `g=m`, because `e_i-m` has the same residue
modulo `m` as `e_i` and lies outside `E` by minimality of the Apéry
element.  Thus `g in P\{m}`, so there are `e-1` choices, and `g >= m+1`.

Put `c_T=c+alpha`.  By definition of `alpha`,
`max_i e_i <= max_j w_j + alpha = c+m-1+alpha = c_T+m-1`.
Hence
```
0 <= e_i - g <= (c_T+m-1) - (m+1) = c_T - 2 < c_T.
```
Since `e_i-g in E`, we have `e_i-g in E cap [0,c_T)`, a set of size
`eta`.  The pair `(e_i-g, g)` determines `e_i`.  Distinct nonminimal
elements `e_i` give distinct pairs.  There are `m-r` nonminimal Apéry
elements, hence `m-r <= eta(e-1)`. ∎

*Exact checks.* Zero violations on 65,756 exhaustive q=2 ideal pairs
(m=4..9), 1,516 small q<=3 pairs, and 2,437 deterministic random ideal pairs.

## 2. Restricted H for `eta = 1`: sharp constant 2

**Theorem 2.1.** Assume `e<m` and `r<e`.
1. If `q>=3` and `eta=1`, then `Hmargin >= 4` (unconditionally; no
   assumption on `W`).
2. If `q=2` and `eta=1`, then `Hmargin >= 2` unconditionally, with equality
   **iff**
   ```
   a := |A cap [1,h]| = 1,   s = m-e = 1,   rho = 1,
   ```
   where `A` is as above, `h=max{i: k_i=2}=m-1-rho`.  In particular
   `Hmargin >= 2` in all cases, and the constant 2 cannot be raised to 3.

Before the two cases, record the ideal structure under `eta=1`.  Let
`x` be the unique element of `E cap [0,c_T)`.  Since all integers `>=c_T`
belong to `T={0} union E`, one has `E={x} union [c_T,infty)`, and
`x+m >= c_T` (otherwise `x+m` would be a second element of `E` below
`c_T`).  Set `D=c_T-x`.  Then `1 <= D <= m`.  In `Ap(E,m)` the residue
of `x` has Apéry element `x`, and for every other residue `i` the Apéry
element `e_i` is the least integer `>=c_T` in that residue.  The numbers
`e_i-x` run through the `m-1` nonmultiples of `m` in the interval
`[D,D+m-1]`.  As in Theorem 1.1, `e_i` is minimal exactly when
`e_i-x notin S\{0}`.  Every positive element of `S` below `2m` is either
`m` or an Apéry element `w_i=m+i` with `k_i=1`.  Put
`A:={i in [1,m-1] : k_i=1}`.  Therefore the number of nonminimal Apéry
elements is
```
| { d in S\{0} : d in [D,D+m-1], m does not divide d } |
```
and, writing `D_0 := D-1 in [0,m-1]`,
```
r = m - |A cap [1,D_0]|,   hence   r<e  <=>  |A cap [1,D_0]| > s.   (2.1)
```

*Proof of (1) when `eta=1`.*
The `r<e` condition gives `s+d <= e-1` with `d=e-r>=1`, so `s<=e-2`
and `e>=3`.  In particular `s>=1`.
Let `a_1 = |{i in [1,m-1] : k_i=1}|`.  By (2.1) and the fact that the
elements of `S\{0}` below `2m` are contained in `{m} union {w_i:k_i=1}`,
one gets
```
a_1 >= |A cap [1,D_0]| >= s+1.                                     (2.2)
```
Let `r^* = m-1-rho` be the largest index with `k_{r^*}=q`.  The `rho`
indices `i>r^*` have `k_i<=q-1`, hence deficit `q-k_i>=1`.  Among the
`a_1` indices with `k_i=1`, let `a_after` be the number lying after
`r^*`.  Then
```
D_q = sum_{i=1}^{m-1}(q-k_i)
    >= (q-1)a_1 + (rho - a_after)
    >= (q-1)a_1 + max(0, rho-a_1).                                 (2.3)
```
Using `D_q = ell-q+rho` and `q>=3`, the right side of (2.3) is increasing
in `a_1`, so replace `a_1` by `A=s+1`.  Put `A=s+1`.  If `rho<=A` then
`ell >= q+A(q-1)-rho`; if `rho>=A` then `ell >= q+A(q-2)`.  Since
`m=e+s=e+A-1` and
```
Hmargin = (e+1)(ell+1) - 2(qm-rho),
```
on the first range `Hmargin` decreases with `rho`, while on the second it
equals a constant plus `2rho`.  Thus the minimum occurs at `rho=A`
(which is allowed because `A=s+1<=m-2`, as `e>=3`).  Substituting
`A=s+1`, `rho=A` gives
```
Hmargin >= (e+1)[q+A(q-2)+1] - 2[q(e+A-1)-A]
          = q[(e-1)A-e+3] -2Ae+e+1.
```
Here `(e-1)A-e+3=(e-1)s+2>0`, so `q>=3` is minimized at `q=3`:
```
Hmargin >= A(e-3)-2e+10 >= 4
```
(A≥2 and e≥3; for e=3 the value is 4, for e>=4 it is at least
`2(e-3)-2e+10=4`).  This proves (1).

*Proof of (2) when `q=2, eta=1`.*
For q=2 every nonzero Kunz coordinate is in `{1,2}`.  Put
`B={i:k_i=2}`, `h=max B`, `rho=m-1-h`, `A={i:k_i=1}`, and
`a=|A cap [1,h]|`.  Recall `c=m+h+1=2m-rho`, `ell=a+2`.  A nonzero
Apéry element can decompose only as a sum of two `k=1` elements without
carry; hence the `s` decomposable residues lie in `B cap [1,h]` and
```
s <= h-a,  so  h >= a+s.                                         (2.4)
```
Thus `m=h+1+rho >= a+s+1+rho`, and `e=m-s`.  With `eta=1`:
```
Hmargin = (m-s+1)(a+3) - 2(2m-rho)
        = (a-1)m - s(a+3) + a+3 + 2rho.                          (2.5)
```
Let `D_0=D-1` as above, and `a_D=|A cap [1,D_0]|`.  By (2.1),
`a_D>=s+1`.

*Case 1: `D_0<=h`.* Then `a_D<=a`, so `a>=s+1>=2`.  From (2.4) and
(2.5),
```
Hmargin >= a^2+a-4s+2+(a+1)rho >= a^2-3a+6 >= 4
```
(the minimum uses `s<=a-1` and `rho>=0`).

*Case 2: `D_0>h`.*  Since every residue `>h` belongs to `A`, one has
`a_D = a+(D_0-h)`, so `D_0-h >= s+1-a`.  Also `D_0<=m-1=h+rho`.

If `s<=a-1`, the same bound as Case 1 gives `Hmargin>=4`.
If `s>=a`, then `rho>=D_0-h>=s+1-a`, and substituting
`m>=a+s+1+rho` with `rho>=s+1-a` in (2.5) yields
```
Hmargin >= s(a-3)+a+3.                                            (2.6)
```
Now use the elementary bound `s<=a(a+1)/2` (the decomposable residues
are values of unordered sums of the `a` numbers of `A cap [1,h]`).
- `a=1`: `s=1`, and (2.5) gives exactly `Hmargin=2rho`.  Since here
  `rho>=s+1-a=1`, one has `Hmargin>=2`, with equality iff `rho=1`.
- `a=2`: `s in {2,3}`.  Formula (2.6) gives `Hmargin>=5-s`, which is
  `>=3` for `s=2` and `>=2` for `s=3`.  Equality would require
  `s=3,rho=2,m=h+1+rho=h+3` and, from the lower-bound chain,
  `h=5`.  But no two-element subset of `[1,5]` has three distinct pair
  sums (with repetition) in `[1,5]` outside itself (maximum is 2,
  checked exactly in the verifier).  Thus equality does not occur here.
- `a>=3`: (2.6) gives `Hmargin >= a+3 >= 6`.

Consequently `Hmargin>=2` in all cases.  Equality is possible only for
`a=1,s=1,rho=1` (and it is attained whenever an ideal with `eta=1,r<e`
exists, because then (2.5) is identically 2).  This proves (2). ∎

**Corollary 2.2 (sharp family and G/node-3 consequences).**
For every `m>=4` and every `p>=1` with `2p<=m-2`, let
```
k_p=k_{m-1}=1,   k_i=2 for i notin {p,m-1},
E={m} union [2m,infty).
```
Then `q=2`, `rho=1`, `s=1`, `e=m-1`, `ell=3`, `eta=1`, `r=m-2<e`
and `Hmargin=2` (so the constant 2 is sharp).  In general, Theorem 2.1
implies `Gmargin>=2` and `slack>=2` in the entire range
`e<m, r<e, eta=1`; node 3 therefore holds there without any `W>=0`
assumption.

## 3. The `S4` inequality for `r=e-1, eta=1`

**Proposition 3.1.** If `e<m`, `r=e-1` and `eta=1`, then
```
slack >= 4(e-1).                                                  (3.1)
```
*Proof.* Here `e>=3` (if `e=2` then `r=1`, and for a principal ideal
`eta=ell>=q>=2`, contradiction), `s=m-e>=1`, and `ell>=q>=2`.
Using `slack = Hmargin + (e-2)(ell+1) + (2e-3)alpha`:
- If `q>=3`, Theorem 2.1(1) gives `Hmargin>=4`, and `ell+1>=4`, so
  `slack>=4+4(e-2)=4(e-1)`.
- If `q=2`, then `ell=a+2>=3` because `s>=1` needs an `A` element in
  `[1,h]`; hence `ell+1>=4`.  If `Hmargin>=4`, the same estimate gives
  (3.1).  If `Hmargin=3`, then `a!=1` (when `a=1`, one has `s=1` and
  (2.5) gives `Hmargin=2rho`, which is even); hence `a>=2`,
  `ell+1>=5`, and
  `slack>=3+5(e-2)=5e-7>=4(e-1)` (for `e>=3`).  Finally, if
  `Hmargin=2`, equality classification in Theorem 2.1(2) gives
  `a=1,s=1,rho=1`.  In that case `alpha>=1`: otherwise
  `c_T=c=2m-1` and `D_0=m-1` (from the equality proof), so
  `x=c_T-D=m-1 notin S`, a contradiction since `0<m-1<m`.  Therefore
  `slack >= 2+4(e-2)+(2e-3) = 6e-9 >= 4(e-1)` for `e>=3`. ∎

No counterexample to `slack >= 4(e-1)` was found.  The smallest exact
margin observed is at
```
m=4, k=(0,1,1,2), lambda=(1,1,1,0):
e=3, r=2=e-1, ell=4, W=4, delta=3, alpha=0, eta=1,
slack=9 = 4(e-1)+1.
```

## 4. What remains open, and exact implications

- Restricted H for `eta>=2` under `e<m,r<e` (with or without `W>=0`)
  remains open here.  The ideal injection (1.1) alone is insufficient;
  hypothetical near-Wilf-boundary configurations with `eta>=2` are not
  excluded by the estimates used above.
- `S4` (`slack>=4(e-1)`) beyond `eta=1,r=e-1` remains open.  The exact
  boundary pair in §3 has margin 1.
- Implication chain: in `e<m,r<e`, `eta=1` now gives
  `Hmargin>=2 => Gmargin>=2 => slack>=2` without `W>=0`.  With `W>=0`,
  `r=1` gives `Hmargin=2(W+ell)>0`.  Restricted H with sharp 2 holds
  unconditionally on `eta=1`; whether `W>=0` is needed for general
  `eta>=2` is not decided.

## 5. Files and exact reproduction

Files in this directory:
- `semigroup_tools.py` — exact Kunz/Apéry/ideal computations;
- `verify_m2_easy4.py` — standalone exact verifier;
- `m2_certificate.json` — generated certificate;
- `verify_output.txt` — saved output.

From this directory run:
```sh
python3 verify_m2_easy4.py
```
It exits 0 and prints `ALL M2 EASY-AXIOM-IV CHECKS PASSED`.  Summary of the
saved run:
- exhaustive q=2 lambda-bit box `m=4..9`:
  498 semigroups, 65,756 valid ideal pairs, 50,342 with `r<e`,
  1,257 with `eta=1`,`r<e`, minimum `Hmargin=2`, 12 equality pairs,
  581 pairs with `r=e-1,eta=1` and minimum `S4` margin 1;
- small q<=3 box `m=4..5, alpha<=3`: 81 semigroups, 1,516 pairs, 62 pairs
  with `eta=1,r<e`, minimum `Hmargin=2`, and all `q>=3` ones have
  `Hmargin>=4`;
- deterministic random 3,000-iteration check (seed 20261222): 2,437 valid
  ideal samples, 2,429 with `r<e`, minimum `Hmargin=2`; zero violations
  of (1.1) or identities;
- structured equality family (`m=4..35`, all admissible `p`): 272 rows,
  all with `r<e`, `eta=1`, `Hmargin=2`;
- finite equality exclusion `a=2,s=3,h=5`: maximum pair sums outside `A`
  is 2.

The verifier checks no floating-point arithmetic anywhere.

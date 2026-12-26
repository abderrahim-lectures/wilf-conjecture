import Mathlib

/-!
# Paper 6: exact statement of the depth-eight finite LP certificate

This module fixes, in Lean, the *exact* finite linear-programming statement
whose verification is delegated to exact rational dual certificates in
`research/formalization-paper6/verify_q8lp.py`.  It is the finite bridge
underlying Lemma `lem:q8lp` of `papers/wilf-corrected-concentrated-bound.tex`.

The definitions mirror the paper (Section `sec:depth8`):

* a profile `p : Fin 6 → ℕ` encodes `(p_1,…,p_6)` with `p_7 = 0`;
* a multiset type `τ : Fin 6 → Fin 9` records multiplicities
  `n_u(τ) ∈ {0,…,8}` of levels `u ∈ {1,…,6}`;
* a cell of `α = rho/m` is one of the 36 Farey cells (closed points and open
  intervals) cut out by the breakpoints `a/b` with `1 ≤ b ≤ 7`;
* variables `x τ j : ℕ` are the counts of Apéry elements of type `τ` in level
  `j`, and `z r j : ℕ` are the `{0,1}` support indicators for the β-strata;
* `Q8Feasible` collects the type capacities, degree caps, condensed Macaulay
  band inequalities, scaling rows from Lemma `lem:sc`, and the multi-source
  capacity rows from Lemma `lem:ckpm` (written with the paper's big-M support
  indicators, exactly as in the saved exact certificate packages).

The sole hypothesis `Q8LPCertificate` states that every integer feasible point
of every profile-cell has linear objective `> -1`.  The exact Python verifier
checks it from the saved rational dual certificates and four short support
branch trees.
-/

open scoped BigOperators
open Finset

namespace Paper6Q8

noncomputable section

/-! ## Profiles, types and cells -/

/-- A multiplicity type: `τ u` is the multiplicity of level `u+1`, `0 ≤ τ u ≤ 8`. -/
abbrev Tau := Fin 6 → Fin 9

/-- Size `r(τ) = ∑_u n_u(τ)` of a multiset type. -/
def tauR (τ : Tau) : ℕ := ∑ u : Fin 6, (τ u : ℕ)

/-- Level sum `S_τ = ∑_u (u+1) n_u(τ)` of a multiset type. -/
def tauS (τ : Tau) : ℕ := ∑ u : Fin 6, (u.1 + 1) * (τ u : ℕ)

/-- Number of level-1 summands `n_1(τ)`. -/
def tauN1 (τ : Tau) : ℕ := (τ 0 : ℕ)

/-- The profile of `n = |P ∩ L|` left primitives at depth eight:
`p u = p_{u+1}` for `u = 0,…,5` (and `p_7 = 0`). -/
def profileSum (p : Fin 6 → ℕ) : ℕ := ∑ u : Fin 6, p u

/-- The finite set of `q = 8`, `p_7 = 0`, `3 ≤ n ≤ 8` profiles. -/
def IsQ8Profile (p : Fin 6 → ℕ) : Prop :=
  1 ≤ p 0 ∧ 3 ≤ profileSum p ∧ profileSum p ≤ 8

/-- `b_u`: `b_1 = p_1 - 1` and `b_u = p_u` for `u ≥ 2`. -/
def bCount (p : Fin 6 → ℕ) (u : Fin 6) : ℕ :=
  if u.1 = 0 then p 0 - 1 else p u

/-- A multiset type supported on levels with `b_u > 0` and size `2 ≤ r ≤ 8`. -/
def IsQ8Type (p : Fin 6 → ℕ) (τ : Tau) : Prop :=
  2 ≤ tauR τ ∧ tauR τ ≤ 8 ∧ ∀ u : Fin 6, (τ u : ℕ) ≠ 0 → 0 < bCount p u

/-- Type capacity `c_τ = ∏_u binom(b_u + n_u(τ) - 1, n_u(τ))`. -/
def cap (p : Fin 6 → ℕ) (τ : Tau) : ℕ :=
  ∏ u : Fin 6,
    if (τ u : ℕ) = 0 then 1
    else Nat.choose (bCount p u + (τ u : ℕ) - 1) (τ u : ℕ)

/-- A cell of `α = rho/m ∈ [0,1)`: endpoints `lam ≤ mu`, rounding bonus
`eps` (0 on closed cells, `1/b` on open cells with left end `a/b`), and
`isOpen` distinguishing an open interval from a closed point. -/
structure Cell where
  lam : ℚ
  mu : ℚ
  eps : ℚ
  isOpen : Bool
  deriving Repr, DecidableEq

/-- The 36 Farey cells cut by the breakpoints `a/b` with `1 ≤ b ≤ 7`,
with the exact rounding bonus `ε` of the paper. -/
def cells : List Cell :=
  [ ⟨0/1, 0/1, 0/1, false⟩,
    ⟨0/1, 1/7, 1/1, true⟩,
    ⟨1/7, 1/7, 0/1, false⟩,
    ⟨1/7, 1/6, 1/7, true⟩,
    ⟨1/6, 1/6, 0/1, false⟩,
    ⟨1/6, 1/5, 1/6, true⟩,
    ⟨1/5, 1/5, 0/1, false⟩,
    ⟨1/5, 1/4, 1/5, true⟩,
    ⟨1/4, 1/4, 0/1, false⟩,
    ⟨1/4, 2/7, 1/4, true⟩,
    ⟨2/7, 2/7, 0/1, false⟩,
    ⟨2/7, 1/3, 1/7, true⟩,
    ⟨1/3, 1/3, 0/1, false⟩,
    ⟨1/3, 2/5, 1/3, true⟩,
    ⟨2/5, 2/5, 0/1, false⟩,
    ⟨2/5, 3/7, 1/5, true⟩,
    ⟨3/7, 3/7, 0/1, false⟩,
    ⟨3/7, 1/2, 1/7, true⟩,
    ⟨1/2, 1/2, 0/1, false⟩,
    ⟨1/2, 4/7, 1/2, true⟩,
    ⟨4/7, 4/7, 0/1, false⟩,
    ⟨4/7, 3/5, 1/7, true⟩,
    ⟨3/5, 3/5, 0/1, false⟩,
    ⟨3/5, 2/3, 1/5, true⟩,
    ⟨2/3, 2/3, 0/1, false⟩,
    ⟨2/3, 5/7, 1/3, true⟩,
    ⟨5/7, 5/7, 0/1, false⟩,
    ⟨5/7, 3/4, 1/7, true⟩,
    ⟨3/4, 3/4, 0/1, false⟩,
    ⟨3/4, 4/5, 1/4, true⟩,
    ⟨4/5, 4/5, 0/1, false⟩,
    ⟨4/5, 5/6, 1/5, true⟩,
    ⟨5/6, 5/6, 0/1, false⟩,
    ⟨5/6, 6/7, 1/6, true⟩,
    ⟨6/7, 6/7, 0/1, false⟩,
    ⟨6/7, 1/1, 1/7, true⟩ ]

/-- The left endpoint used in `t_min`: `λ` if `c_1 ≥ 0`, `μ` otherwise. -/
def leftEnd (c : Cell) (τ : Tau) : ℚ :=
  let c1 : ℤ := (tauN1 τ : ℤ) + 1 - (tauR τ : ℤ)
  if 0 ≤ c1 then c.lam else c.mu

/-- The integer `c_1 = n_1(τ) + 1 - r`. -/
def c1 (τ : Tau) : ℤ := (tauN1 τ : ℤ) + 1 - (tauR τ : ℤ)

/-- Lower level window `t_min(τ)` of the paper. -/
def tmin (c : Cell) (τ : Tau) : ℤ :=
  (tauS τ : ℤ) + ⌊(c1 τ : ℚ) * leftEnd c τ⌋

/-- Upper level window `t_max(τ)` of the paper. -/
def tmax (c : Cell) (τ : Tau) : ℤ :=
  (tauS τ : ℤ) + ⌈(tauR τ : ℚ) - ((tauR τ : ℚ) - 1) * c.lam⌉ - 1

/-- The allowed variables `(τ,j)` of the relaxation: levels
`max(r, t_min(τ), 2) ≤ j ≤ min(8, t_max(τ))`. -/
def levelOK (c : Cell) (τ : Tau) (j : ℕ) : Prop :=
  2 ≤ j ∧ j ≤ 8 ∧ (tauR τ : ℤ) ≤ (j : ℤ) ∧
    tmin c τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ tmax c τ

/-- A type-level pair that actually occurs in the model. -/
def stratumExists (p : Fin 6 → ℕ) (c : Cell) (r j : ℕ) : Prop :=
  ∃ τ : Tau, IsQ8Type p τ ∧ tauR τ = r ∧ levelOK c τ j

/-! ## Linear quantities of the relaxation -/

/-- `β_{j,r}(x) = ∑_{τ : |τ|=r} x_{τ,j}` (types allowed at level `j`). -/
def beta (p : Fin 6 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (j r : ℕ) : ℕ := by
  classical
  exact ∑ τ : Tau,
    if IsQ8Type p τ ∧ tauR τ = r ∧ levelOK c τ j then x τ j else 0

/-- The degree-one band number `h_1^{(w)} = ∑_{u+1 ≤ w} p_u - 1`. -/
def h1 (p : Fin 6 → ℕ) (w : ℕ) : ℕ :=
  (∑ u : Fin 6, if u.1 + 1 ≤ w then p u else 0) - 1

/-- The band numbers `h_r^{(w)}` of the relaxation (`r ≥ 2`). -/
def hbar (p : Fin 6 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (r w : ℕ) : ℕ :=
  if r = 1 then h1 p w
  else ∑ j ∈ Finset.Icc r (min 8 (r + w - 1)), beta p c x j r

/-- The weighted profile sum `L_p = ∑_{u} u · p_{u+1}`. -/
def Lp (p : Fin 6 → ℕ) : ℕ :=
  ∑ u : Fin 6, u.1 * p u

/-- `K_8(n) = n(n-1)·7 + binom(n+6,7) - n^2`. -/
def K8 (n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * 7 + (Nat.choose (n + 6) 7 : ℤ) - (n : ℤ) ^ 2

/-- The big constant `M` used in the support-indicator capacity rows. -/
def Mbig (p : Fin 6 → ℕ) : ℕ :=
  (∑ r ∈ Finset.Icc 2 8, Nat.choose (profileSum p + r - 2) r) +
    (∑ u : Fin 6, bCount p u) + 10

/-- The linear objective `Lin` of Lemma `lem:q8lp`. -/
def Lin (p : Fin 6 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) : ℚ :=
  (K8 (profileSum p) : ℚ) - (profileSum p : ℚ) * (Lp p : ℚ) +
    c.lam * (profileSum p : ℚ) + c.eps +
    ∑ τ : Tau, ∑ j ∈ Finset.range 9,
      (((profileSum p * (8 - j) - 8 : ℤ) : ℚ) + c.lam) * (x τ j : ℚ)

/-- The finite set of levels `u ∈ {1,…,6}` with `b_u > 0`. -/
def suppLevels (p : Fin 6 → ℕ) : Finset ℕ :=
  (Finset.Icc 1 6).filter (fun u =>
    if h : 1 ≤ u ∧ u ≤ 6 then 0 < bCount p ⟨u - 1, by omega⟩ else False)

/-- The finite set of `(u,r)` strata used in the capacity rows:
primitive strata `(u,1)` with `b_u > 0`, and nonprimitive strata `(u,r)`
with `2 ≤ r ≤ 8`, `r ≤ u ≤ 8` that occur in the profile-cell model. -/
def StrataSet (p : Fin 6 → ℕ) (c : Cell) : Finset (ℕ × ℕ) := by
  classical
  exact ((suppLevels p).image (fun u => (u, 1))) ∪
    (((Finset.Icc 2 8) ×ˢ (Finset.Icc 2 8)).filter
      (fun ru => ru.1 ≤ ru.2 ∧ stratumExists p c ru.1 ru.2)).image
        (fun ru => (ru.2, ru.1))

/-- Number of primitive elements in level `u` (zero outside `1..6`). -/
def primCount (p : Fin 6 → ℕ) (u : ℕ) : ℕ :=
  if h : 1 ≤ u ∧ u ≤ 6 then bCount p ⟨u - 1, by omega⟩ else 0

/-- Count of a stratum `(u,r)`: `b_u` for `r=1`, `β_{u,r}(x)` for `r ≥ 2`. -/
def stratumCount (p : Fin 6 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (u r : ℕ) : ℕ :=
  if r = 1 then primCount p u else beta p c x u r

/-! ## Feasibility predicate -/

/-- `Q8Feasible p c x z`: the integer point `(x,z)` satisfies all constraints of
the depth-eight relaxation used by the exact certificates:
type capacities, degree caps, condensed Macaulay inequalities, scaling rows
(`lem:sc`), binary support indicators `z_{r,j}` with `β_{j,r} ≤ B_r z_{r,j}`,
and the big-M multi-source capacity rows (`lem:ckpm` specializations). -/
def Q8Feasible (p : Fin 6 → ℕ) (c : Cell)
    (x : Tau → ℕ → ℕ) (z : ℕ → ℕ → ℕ) : Prop :=
  IsQ8Profile p ∧
  -- support of x is contained in the allowed type-level pairs
  (∀ τ j, ¬ (IsQ8Type p τ ∧ levelOK c τ j) → x τ j = 0) ∧
  -- type capacities
  (∀ τ, IsQ8Type p τ →
    (∑ j ∈ Finset.range 9, x τ j) ≤ cap p τ) ∧
  -- degree caps: ∑_j β_{j,r} ≤ B_r
  (∀ r ∈ Finset.Icc 2 8,
    (∑ j ∈ Finset.range 9, beta p c x j r) ≤ Nat.choose (profileSum p + r - 2) r) ∧
  -- condensed Macaulay inequalities: r h_r^{(w)} ≤ (h_1^{(w)}+r-1) h_{r-1}^{(w)}
  (∀ r ∈ Finset.Icc 2 8, ∀ w ∈ Finset.Icc 1 8,
    r * hbar p c x r w ≤ (h1 p w + r - 1) * hbar p c x (r - 1) w) ∧
  -- scaling rows from Lemma lem:sc (h = 0): β_{u,r} + T_{kr} ≤ B_{kr}
  (∀ r ∈ Finset.Icc 2 8, ∀ u ∈ Finset.Icc r 8,
    ∀ k ∈ Finset.Icc 2 (8 / r),
      k * (u - 1) + 1 > 8 →
        beta p c x u r +
          (∑ j ∈ Finset.Icc (k * r) 8, beta p c x j (k * r)) ≤
          Nat.choose (profileSum p + k * r - 2) (k * r)) ∧
  -- binary support indicators
  (∀ r j, z r j = 0 ∨ z r j = 1) ∧
  -- β_{j,r} ≤ B_r z_{r,j}
  (∀ r ∈ Finset.Icc 2 8, ∀ j ∈ Finset.Icc r 8,
    beta p c x j r ≤ Nat.choose (profileSum p + r - 2) r * z r j) ∧
  -- multi-source capacity rows with big-M support indicators
  (∀ a ∈ StrataSet p c, ∀ b ∈ StrataSet p c,
    let u := a.1; let r := a.2; let v := b.1; let s := b.2
    let t := r + s
    let lower := if t ≤ 8 then
      (∑ l ∈ Finset.Icc t (min 8 (u + v - 2)), beta p c x l t) else 0
    let zTerm := (if 2 ≤ r then z r u else 0) + (if 2 ≤ s then z s v else 0)
    let rhsM := (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0)
    stratumCount p c x u r + stratumCount p c x v s + lower +
        Mbig p * zTerm ≤
      Nat.choose (profileSum p + t - 2) t + 1 + Mbig p * rhsM)

/-- The finite LP certificate predicate of Lemma `lem:q8lp`: every integer
feasible point of every profile-cell has objective `> -1`. -/
def Q8LPCertificate : Prop :=
  ∀ p : Fin 6 → ℕ, IsQ8Profile p →
    ∀ c : Cell, c ∈ cells →
      ∀ x : Tau → ℕ → ℕ, ∀ z : ℕ → ℕ → ℕ,
        Q8Feasible p c x z → -1 < Lin p c x

end

end Paper6Q8

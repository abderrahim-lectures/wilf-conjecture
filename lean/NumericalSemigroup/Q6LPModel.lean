import NumericalSemigroup.RichTypes
import NumericalSemigroup.RationalLP

/-!
# The `q = 6` multiset-type linear relaxation

This module defines the finite rational LP data attached to a profile `p`
(`List Nat` of length 4) and a cell `c`.  The column type is
`Fin (numTypes p c) × Fin 7` (a surviving rich multiset type and a level
`j ∈ {0,…,6}`; invalid columns carry zero coefficients and zero primal
value).  The rows are the type-capacity rows, the sumset-capacity rows
(one for each exact length `r = 2,…,6`), and the condensed Macaulay band
rows `(w,r)` with `w = 1,…,6` and `r = 2,…,6`.

The main theorem `cert_sound` is the LP soundness step: a scaled dual
certificate `yn / D` satisfying the semantic dual feasibility and
lower-bound conditions yields `0 ≤ z` whenever the primal objective plus
the open-cell rounding correction equals `z`.
-/

open GeneralProfilesQ6
open scoped BigOperators

namespace Q6LP

noncomputable section

/-- Number of surviving rich types for profile `p` in cell `c`. -/
abbrev Tnum (p : List Nat) (c : Cell) : Nat := (richTypes p c).length

/-- The `t`-th surviving rich type. -/
def RType (p : List Nat) (c : Cell) (t : Fin (Tnum p c)) : RichType :=
  (richTypes p c).get t

/-- Its cell-dependent type interval and capacity. -/
def RInfo (p : List Nat) (c : Cell) (t : Fin (Tnum p c)) : TypeInfo :=
  (RType p c t).info

/-- Its underlying raw multiset state (length, level sum, count vector, cap). -/
def RRaw (p : List Nat) (c : Cell) (t : Fin (Tnum p c)) : Rich :=
  (RType p c t).raw

/-- Column index: surviving type index and level `j ∈ {0,…,6}`. -/
abbrev Col (p : List Nat) (c : Cell) : Type := Fin (Tnum p c) × Fin 7

/-- Row index: type rows, sumset rows (`r = 2..6`), band rows (`w = 1..6`,
`r = 2..6`). -/
abbrev Row (p : List Nat) (c : Cell) : Type :=
  (Fin (Tnum p c) ⊕ Fin 5) ⊕ (Fin 6 × Fin 5)

/-- Validity of a column: its level lies in the allowed interval of its
type. -/
def valid (p : List Nat) (c : Cell) (col : Col p c) : Prop :=
  (RInfo p c col.1).lo ≤ col.2.val ∧ col.2.val ≤ (RInfo p c col.1).hi

/-- Integer coefficient `n(6-j)-6` of a level-`j` decomposable Apéry
count in `W_0 - rho`. -/
def coeffInt (n j : Nat) : ℤ := (n : ℤ) * ((6 : ℤ) - (j : ℤ)) - 6

/-- The matrix `A` of the LP: type rows, sumset rows, band rows. -/
def Amat (p : List Nat) (c : Cell) (row : Row p c) (col : Col p c) : ℚ :=
  let t := col.1
  let j := col.2.val
  let info := RInfo p c t
  if info.lo ≤ j ∧ j ≤ info.hi then
    match row with
    | Sum.inl (Sum.inl t0) =>
        if t = t0 then 1 else 0
    | Sum.inl (Sum.inr r0) =>
        let r := r0.val + 2
        if info.r = r then 1 else 0
    | Sum.inr (w0, r0) =>
        let w := w0.val + 1
        let r := r0.val + 2
        if info.r = r then
          (if j ≤ min 6 (r + w - 1) then (r : ℚ) else 0)
        else if 3 ≤ r ∧ info.r = r - 1 then
          (if j ≤ min 6 ((r - 1) + w - 1) then
            -(((H1 p w : ℕ) : ℚ) + (r : ℚ) - 1) else 0)
        else 0
  else 0

/-- The right-hand side `b` of the LP. -/
def bvec (p : List Nat) (c : Cell) (row : Row p c) : ℚ :=
  match row with
  | Sum.inl (Sum.inl t) =>
      ((RInfo p c t).cap : ℚ)
  | Sum.inl (Sum.inr r0) =>
      let r := r0.val + 2
      (Nat.choose (nOf p + r - 2) r : ℚ)
  | Sum.inr (w0, r0) =>
      let w := w0.val + 1
      let r := r0.val + 2
      if r = 2 then
        (((H1 p w + 1) * H1 p w : ℕ) : ℚ)
      else 0

/-- The objective coefficient `c` of the LP. -/
def cvec (p : List Nat) (c : Cell) (col : Col p c) : ℚ :=
  let info := RInfo p c col.1
  let j := col.2.val
  if info.lo ≤ j ∧ j ≤ info.hi then
    (coeffInt (nOf p) j : ℚ) + (c.ln : ℚ) / (c.ld : ℚ)
  else 0

/-- The cell's open-cell rounding correction `en/ed` (`0` for point
cells). -/
def extra (c : Cell) : ℚ := (c.en : ℚ) / (c.ed : ℚ)

/-- `K_6(n) = 5 n (n-1) + C(n+4,5) - n^2 = 5n(n-1) - Φ_6(n)`. -/
def KfunQ (n : Nat) : ℚ :=
  ((n * (n - 1) * 5 : ℕ) : ℚ) + (Nat.choose (n + 4) 5 : ℚ) - ((n * n : ℕ) : ℚ)

/-- The constant term of the LP objective:
`K_6(n) - n L_p + λ n`. -/
def constQ (p : List Nat) (c : Cell) : ℚ :=
  KfunQ (nOf p) - (nOf p : ℚ) * (LpFun p : ℚ) +
    ((c.ln : ℚ) / (c.ld : ℚ)) * (nOf p : ℚ)

/-- Semantic dual-certificate predicate: there is a positive denominator
`D` and an integer-scaled dual vector `yn ≤ 0` such that the scaled dual
feasibility inequalities `Aᵀ yn ≤ D c` hold, and the certified lower bound
plus the rounding correction is `> -1`. -/
def Certifies (p : List Nat) (c : Cell) : Prop :=
  ∃ (D : ℕ) (yn : Row p c → ℤ),
    0 < D ∧
    (∀ i, yn i ≤ 0) ∧
    (∀ k, (∑ i, (yn i : ℚ) * Amat p c i k) ≤ (D : ℚ) * cvec p c k) ∧
    (-1 : ℚ) <
      constQ p c + (∑ i, (yn i : ℚ) * bvec p c i) / (D : ℚ) + extra c

/-- **LP soundness.**  If a primal feasible vector `x` has objective plus
rounding correction bounded above by an integer `z`, and a dual
certificate proves a lower bound `> -1` after adding the same correction,
then `0 ≤ z`. -/
theorem cert_sound {p : List Nat} {c : Cell} (hcert : Certifies p c)
    {x : Col p c → ℚ} {z : ℤ}
    (hx : RationalLP.PrimalFeasible (Amat p c) (bvec p c) x)
    (hz : constQ p c + RationalLP.dot (cvec p c) x + extra c ≤ (z : ℚ)) :
    0 ≤ z := by
  rcases hcert with ⟨D, yn, hD, hyn, hAty, hgt⟩
  exact RationalLP.integer_nonneg_of_scaled_certificate_add
    (A := Amat p c) (b := bvec p c) (c := cvec p c)
    (const := constQ p c) (extra := extra c)
    D hD yn hyn hAty x hx z hz hgt

end
end Q6LP

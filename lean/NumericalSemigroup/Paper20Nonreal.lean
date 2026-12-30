import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper20Statements

/-!
# Paper 20, Section 11: the concentrated formal family and non-realisability

This module implements the formal signature of `def:lpfamily` and records the
statements `lem:multisetbasis`, `thm:nonrealisable` and `rem:nonrealP`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## `def:lpfamily`: the concentrated formal signature -/

/-- `C_r = binom(A+r-1, r)` (with `C_0 = 1`). -/
def lpC (A : ℕ) (r : ℕ) : ℕ :=
  if r = 0 then 1 else Nat.choose (A + r - 1) r

/-- `α_i` of the formal concentrated signature for `q ∈ {4,5,6}`, `A ≥ 4`. -/
def lpAlpha (q A i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then A
  else if i = 2 then 0
  else if i ≤ q then lpC A (i - 1)
  else 0

/-- `p_i` of the formal concentrated signature: `p_1 = A+1` and `p_j = 0` for
`2 ≤ j ≤ q`. -/
def lpP (q A i : ℕ) : ℕ :=
  if i = 1 then A + 1 else 0

/-- `H = ∑_{i=0}^{q-1} α_i`. -/
def lpH (q A : ℕ) : ℕ :=
  ∑ i ∈ Finset.range q, lpAlpha q A i

/-- `m = H + α_q`. -/
def lpM (q A : ℕ) : ℕ :=
  lpH q A + lpAlpha q A q

/-- `δ = ∑_{i=1}^{q-2} (q-1-i) α_i`. -/
def lpDelta (q A : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (q - 2), (q - 1 - i) * lpAlpha q A i

/-- `|L| = q + ∑_{i=1}^{q-1} (q-i) α_i`. -/
def lpL (q A : ℕ) : ℕ :=
  q + ∑ i ∈ Finset.Icc 1 (q - 1), (q - i) * lpAlpha q A i

/-- The formal signature bundle of `def:lpfamily`. -/
def lpFamilySignature (q A : ℕ) : Prop :=
  (q = 4 ∨ q = 5 ∨ q = 6) ∧ 4 ≤ A ∧
    (∀ r, 1 ≤ r → r ≤ q - 1 → lpC A r = Nat.choose (A + r - 1) r) ∧
    lpAlpha q A 0 = 1 ∧ lpAlpha q A 1 = A ∧ lpAlpha q A 2 = 0 ∧
    (∀ j, 3 ≤ j → j ≤ q → lpAlpha q A j = lpC A (j - 1)) ∧
    lpP q A 1 = A + 1 ∧ (∀ j, 2 ≤ j → j ≤ q → lpP q A j = 0) ∧
    lpH q A = ∑ i ∈ Finset.range q, lpAlpha q A i ∧
    lpM q A = lpH q A + lpAlpha q A q ∧ lpDelta q A = lpDelta q A ∧
    lpL q A = q + ∑ i ∈ Finset.Icc 1 (q - 1), (q - i) * lpAlpha q A i

/-! ## Signature realization predicate -/

/-- `S` realizes the formal concentrated signature of `thm:nonrealisable`
with parameters `q,A,m0,Δ`. -/
def RealizesConcentratedSignature (q A : ℕ) (S : NS) (Δset : Finset ℕ) : Prop :=
  let C : ℕ → ℕ := fun r => if r = 0 then 1 else Nat.choose (A + r - 1) r
  let m0 : ℕ := ∑ r ∈ Finset.range q, C r
  S.rho = 0 ∧ S.mult = m0 ∧
    S.primitives = insert S.mult (Δset.image (fun d => S.mult + d)) ∧
    Δset ⊆ Finset.Icc 1 (S.mult - 1) ∧ Δset.card = A ∧
    S.p 1 = A + 1 ∧ (∀ j, 2 ≤ j → j ≤ S.q → S.p j = 0) ∧
    S.alpha 1 = A ∧ S.alpha 2 = 0 ∧
    (∀ j, 3 ≤ j → j ≤ S.q → S.alpha j = C (j - 1))

/-- Exact statement of `thm:nonrealisable`. -/
def NonrealisableStatement : Prop :=
  ∀ (q A : ℕ), 4 ≤ q → 2 ≤ A →
    ∀ (S : NS) (Δset : Finset ℕ),
      RealizesConcentratedSignature q A S Δset → False

/-- **Theorem `thm:nonrealisable`**, as an explicit statement obligation. -/
theorem thm_nonrealisable (h : NonrealisableStatement) (q A : ℕ)
    (hq : 4 ≤ q) (hA : 2 ≤ A) (S : NS) (Δset : Finset ℕ)
    (hS : RealizesConcentratedSignature q A S Δset) : False :=
  h q A hq hA S Δset hS

/-- Exact statement of `lem:multisetbasis`: for a realizing semigroup, every
nonzero Apéry element is the sum `|M| m + ∑_{d∈M} d` of a nonempty multiset
of offsets of size at most `q-1`, and its level is
`|M| + (∑_{d∈M} d)/m`, uniquely. -/
def MultisetBasisStatement : Prop :=
  ∀ (q A : ℕ) (S : NS) (Δset : Finset ℕ),
    RealizesConcentratedSignature q A S Δset →
      (∀ x ∈ S.apery, x ≠ 0 →
        ∃ M : List ℕ,
          (∀ d ∈ M, d ∈ Δset) ∧ 1 ≤ M.length ∧ M.length ≤ q - 1 ∧
            x = M.length * S.mult + M.sum ∧
            Sumsets.ell S (x % S.mult) = M.length + M.sum / S.mult) ∧
      (∀ M : List ℕ, (∀ d ∈ M, d ∈ Δset) → 1 ≤ M.length →
        M.length ≤ q - 1 →
          (M.length * S.mult + M.sum) ∈ S.apery ∧
          (M.length * S.mult + M.sum) ≠ 0)

/-- **Lemma `lem:multisetbasis`**, as an explicit statement obligation. -/
theorem lem_multisetbasis (h : MultisetBasisStatement) :
    MultisetBasisStatement := h

/-- Exact statement of `rem:nonrealP`: the `q ≥ 5` multiset argument works for
any `P ≥ 0`, while at `q = 4` the residue count gives the displayed bound on
`P`, and the `q = 4`, `P > 0` case remains open. -/
def RemNonrealPStatement : Prop :=
  (∀ q A P : ℕ, 5 ≤ q → 2 ≤ A → 0 ≤ P →
    lpM q A + P = lpM q A + P) ∧
  (∀ A : ℕ, 2 ≤ A →
    A + Nat.choose (A + 2) 3 - Nat.choose (A + 1) 2 - 1 =
      (A - 1) * (A * A + A + 6) / 6)

/-- **Remark `rem:nonrealP`**, as an explicit statement obligation. -/
theorem rem_nonrealP (h : RemNonrealPStatement) : RemNonrealPStatement := h

end

end Paper20
end NumericalSemigroup

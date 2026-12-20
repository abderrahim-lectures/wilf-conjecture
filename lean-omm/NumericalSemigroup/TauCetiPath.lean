import TauCeti.NumberTheory.NumericalSemigroup.Apery
import Mathlib.Data.Set.Card

/-!
# Project numerical-semigroup API on top of TauCeti

The base definitions are Mathlib's `AddSubmonoid ℕ` and TauCeti's
`AddSubmonoid.IsNumericalSemigroup`, `numericalMultiplicity`,
`numericalConductor`, `numericalFrobenius` and `aperySet` (vendored from
TauCeti tag `v4.36.0`).  This file only adds the depth/profile/Wilf API on
top of them; it does not restate or reprove the base.
-/

namespace NumericalSemigroup
namespace TauCetiPath

open AddSubmonoid

/-- Multiplicity from TauCeti. -/
noncomputable def mult (S : AddSubmonoid ℕ) : ℕ := S.numericalMultiplicity

/-- Conductor from TauCeti. -/
noncomputable def conductor (S : AddSubmonoid ℕ) : ℕ := S.numericalConductor

/-- Frobenius number from TauCeti. -/
noncomputable def frob (S : AddSubmonoid ℕ) : ℤ := S.numericalFrobenius

/-- Depth `q = ceil(c/m)`. -/
noncomputable def q (S : AddSubmonoid ℕ) : ℕ :=
  (conductor S + mult S - 1) / mult S

/-- `ρ = q m - c`. -/
noncomputable def rho (S : AddSubmonoid ℕ) : ℕ := q S * mult S - conductor S

/-- The left part `L = S ∩ [0,c)` as a finset. -/
noncomputable def L (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (conductor S)).filter (fun n => n ∈ S)

/-- Apéry set as a finset; uses TauCeti's finiteness theorem when `S` is numerical. -/
noncomputable def apery (S : AddSubmonoid ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact if h : (S.aperySet n).Finite then h.toFinset else ∅

/-- Primitive elements (minimal nonzero generators), on top of `S`. -/
def IsPrimitive (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  x ∈ S ∧ 0 < x ∧ ∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z

noncomputable def primitives (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (conductor S + mult S)).filter (IsPrimitive S)

noncomputable def Pleft (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (primitives S).filter (fun x => x < conductor S)

/-- Level intervals `I_j = [jm-ρ,(j+1)m-ρ)`. -/
def inLevel (S : AddSubmonoid ℕ) (j n : ℕ) : Prop :=
  j * mult S - rho S ≤ n ∧ n < (j + 1) * mult S - rho S

/-- `X_j = Ap(S,m) ∩ I_j`. -/
noncomputable def Xlevel (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (apery S (mult S)).filter (fun x => inLevel S j x)

/-- `d_q = |D ∩ I_q|`. -/
noncomputable def dq (S : AddSubmonoid ℕ) : ℕ := by
  classical
  exact ((Finset.Ico (q S * mult S - rho S) ((q S + 1) * mult S - rho S)).filter
    (fun n => n ∈ S ∧ ¬ IsPrimitive S n)).card

/-- Wilf number `W(S) = e|L| - c`. -/
noncomputable def W (S : AddSubmonoid ℕ) : ℤ :=
  (primitives S).card * (L S).card - (conductor S : ℤ)

/-- Eliahou number `W0(S) = n|L| - q d_q + ρ`. -/
noncomputable def W0 (S : AddSubmonoid ℕ) : ℤ :=
  (Pleft S).card * (L S).card - (q S : ℤ) * (dq S : ℤ) + (rho S : ℤ)

lemma mult_mem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    mult S ∈ S :=
  numericalMultiplicity_mem hS

lemma mult_pos (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 < mult S :=
  numericalMultiplicity_pos hS

lemma mem_L_iff (S : AddSubmonoid ℕ) {n : ℕ} :
    n ∈ L S ↔ n ∈ S ∧ n < conductor S := by
  classical
  unfold L
  simp [Finset.mem_filter, Finset.mem_range, and_comm]

lemma apery_card (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hn : n ∈ S) : (apery S n).card = n := by
  classical
  have hfin : (S.aperySet n).Finite := hS.finite_aperySet
  have hfd : apery S n = hfin.toFinset := by
    unfold apery
    exact dif_pos hfin
  rw [hfd, ← Set.ncard_eq_toFinset_card _ hfin, hS.ncard_aperySet hn]

end TauCetiPath
end NumericalSemigroup

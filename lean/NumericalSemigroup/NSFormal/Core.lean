import Mathlib
import TauCeti.NumberTheory.NumericalSemigroup.Basic
import TauCeti.NumberTheory.NumericalSemigroup.Apery

/-!
# Numerical semigroup fundamentals: core definitions

This module defines the numerical-semigroup invariants of the Wilf/Eliahou
theory on top of Mathlib's `AddSubmonoid ℕ` and TauCeti's
`AddSubmonoid.IsNumericalSemigroup`, `numericalMultiplicity`,
`numericalConductor`, `numericalFrobenius`, `numericalGenus`,
`numericalGaps` and `aperySet`.  No base definition of Mathlib or TauCeti is
restated: every new definition below is an invariant or construction built
from those declarations.
-/

namespace NSFormal

open AddSubmonoid

variable (S : AddSubmonoid ℕ)

/-- Multiplicity `m = min (S \ {0})` (TauCeti's `numericalMultiplicity`). -/
noncomputable def mult (S : AddSubmonoid ℕ) : ℕ := S.numericalMultiplicity

/-- Conductor `c` (TauCeti's `numericalConductor`). -/
noncomputable def cond (S : AddSubmonoid ℕ) : ℕ := S.numericalConductor

/-- Integer-valued Frobenius number `F = c - 1` (TauCeti's `numericalFrobenius`). -/
noncomputable def frob (S : AddSubmonoid ℕ) : ℤ := S.numericalFrobenius

/-- Genus `g`, the number of gaps (TauCeti's `numericalGenus`). -/
noncomputable def genus (S : AddSubmonoid ℕ) : ℕ := S.numericalGenus

/-- The gap set `G = ℕ \ S` (TauCeti's `numericalGaps`). -/
def gaps (S : AddSubmonoid ℕ) : Set ℕ := S.numericalGaps

/-- The left part `L = S ∩ [0, c)` as a finset. -/
noncomputable def L (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (cond S)).filter (fun n => n ∈ S)

/-- Primitive elements (minimal nonzero generators). -/
def IsPrimitive (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  x ∈ S ∧ 0 < x ∧ ∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z

/-- The finite set `P` of primitive elements. -/
noncomputable def primitives (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (cond S + mult S)).filter (IsPrimitive S)

/-- Embedding dimension `e = |P|`. -/
noncomputable def embDim (S : AddSubmonoid ℕ) : ℕ := (primitives S).card

/-- Depth `q = ceil(c / m)`. -/
noncomputable def depth (S : AddSubmonoid ℕ) : ℕ :=
  (cond S + mult S - 1) / mult S

/-- The remainder `ρ = q m - c`. -/
noncomputable def rho (S : AddSubmonoid ℕ) : ℕ := depth S * mult S - cond S

/-- Membership in the level interval `I_j = [jm - ρ, (j+1)m - ρ)`. -/
def inLevel (S : AddSubmonoid ℕ) (j n : ℕ) : Prop :=
  j * mult S - rho S ≤ n ∧ n < (j + 1) * mult S - rho S

/-- The level interval `I_j` as a finset. -/
noncomputable def levelIco (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ :=
  Finset.Ico (j * mult S - rho S) ((j + 1) * mult S - rho S)

/-- The level piece `S_j = S ∩ I_j`. -/
noncomputable def Slevel (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (levelIco S j).filter (fun n => n ∈ S)

/-- Primitive elements in level `j`, `P_j = P ∩ S_j`. -/
noncomputable def Plevel (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Slevel S j).filter (IsPrimitive S)

/-- Profile entry `p_j = |P_j|`. -/
noncomputable def p (S : AddSubmonoid ℕ) (j : ℕ) : ℕ := (Plevel S j).card

/-- Primitive elements below the conductor, `P ∩ L`. -/
noncomputable def Pleft (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (primitives S).filter (fun x => x < cond S)

/-- `n = |P ∩ L|`. -/
noncomputable def nLeft (S : AddSubmonoid ℕ) : ℕ := (Pleft S).card

/-- The profile `(p_1, ..., p_{q-1})`. -/
noncomputable def profile (S : AddSubmonoid ℕ) : Fin (depth S - 1) → ℕ :=
  fun i => p S (i.1 + 1)

/-- `p_q = |P ∩ I_q|`. -/
noncomputable def pq (S : AddSubmonoid ℕ) : ℕ := p S (depth S)

/-- The Apéry set `X = Ap(S, m)` as a finset (TauCeti's `aperySet`). -/
noncomputable def X (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact if h : (S.aperySet (mult S)).Finite then h.toFinset else ∅

/-- Apéry elements in level `j`, `X_j = X ∩ I_j`. -/
noncomputable def Xlevel (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (X S).filter (fun x => inLevel S j x)

/-- Decomposable Apéry elements in the last level: `X_q \ P`. -/
noncomputable def XqDec (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Xlevel S (depth S)).filter (fun x => ¬ IsPrimitive S x)

/-- Decomposable elements in the last level: `D ∩ I_q = S_q \ P`. -/
noncomputable def Dq (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Slevel S (depth S)).filter (fun x => ¬ IsPrimitive S x)

/-- `d_q = |D ∩ I_q|`. -/
noncomputable def dq (S : AddSubmonoid ℕ) : ℕ := (Dq S).card

/-- Eliahou's `α_i`: `|X_i|` for `i < q`, `|X_q \ P|` for `i = q`, `0` otherwise. -/
noncomputable def alpha (S : AddSubmonoid ℕ) (i : ℕ) : ℕ :=
  if i < depth S then (Xlevel S i).card
  else if i = depth S then (XqDec S).card else 0

/-- The Wilf number `W = e |L| - c`, as an integer. -/
noncomputable def W (S : AddSubmonoid ℕ) : ℤ :=
  (embDim S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)

/-- Eliahou's number `W₀ = n |L| - q d_q + ρ`. -/
noncomputable def W0 (S : AddSubmonoid ℕ) : ℤ :=
  (nLeft S : ℤ) * ((L S).card : ℤ) - (depth S : ℤ) * (dq S : ℤ) + (rho S : ℤ)

/-- The unique Apéry representative of a residue class `i : Fin m`. -/
noncomputable def aperyRep (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (i : Fin (mult S)) : ℕ :=
  Classical.choose
    (hS.exists_mem_aperySet_modEq (n := mult S)
      (AddSubmonoid.numericalMultiplicity_pos hS).ne' i.1)

/-- Kunz coordinate `k_i = (w_i - i) / m`. -/
noncomputable def kunz (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (i : Fin (mult S)) : ℕ :=
  (aperyRep S hS i - i.1) / mult S

/-- Apéry quotient `f_i = floor(w_i / m)` (Chatterjee–Mandal–Mohan). -/
noncomputable def aperyQuotient (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (i : Fin (mult S)) : ℕ :=
  aperyRep S hS i / mult S

/-- Pseudo-Frobenius numbers: gaps `x` with `x + s ∈ S` for every `0 < s ∈ S`. -/
def IsPseudoFrobenius (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  x ∉ S ∧ ∀ s : ℕ, s ∈ S → 0 < s → x + s ∈ S

/-- The finite set `PF(S)` of pseudo-Frobenius numbers (all lie in `[0,c)`). -/
noncomputable def PF (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (cond S)).filter (IsPseudoFrobenius S)

/-- Type `t = |PF(S)|`. -/
noncomputable def ptype (S : AddSubmonoid ℕ) : ℕ := (PF S).card

/-- `d = c - 2|L| = 2g - c`, as an integer. -/
noncomputable def d (S : AddSubmonoid ℕ) : ℤ :=
  (cond S : ℤ) - 2 * ((L S).card : ℤ)

/-- The both-gap set `D_set = {g ∈ G : F - g ∈ G}` in `[0,F]`. -/
noncomputable def Dset (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (cond S)).filter
    (fun x => x ∉ S ∧ (cond S - 1 - x) ∉ S)

/-- `δ = d - (t - 1) = 2g - F - t`. -/
noncomputable def delta (S : AddSubmonoid ℕ) : ℤ :=
  d S - ((ptype S : ℤ) - 1)

end NSFormal

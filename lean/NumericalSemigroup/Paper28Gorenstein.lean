import NumericalSemigroup.Paper28Edim

/-!
# Gorenstein two-branch value semigroups: checked reduction

`thm:gorensteinvalue` in the paper is a theorem about a complete local reduced
one-dimensional k-algebra `R` with two minimal primes, normalization
`k[[t]] × k[[u]]`, and its value semigroup `S = v(R)`.  Mathlib has no theory of
canonical modules, local duality or Gorenstein local rings, so we isolate the
three external ring-theoretic inputs as explicit fields of a data structure
and prove the numerical conclusions from them in the kernel.

The external inputs are:
* D'Anna's length formula: `ℓ(S) = length_R(R/C)` and
  `c_S = length_R(\bar R/C)` (D'Anna 1997, quoted in Maugeri--Zito 2019);
* additivity for `0 → R → \bar R → \bar R/R → 0`:
  `length(\bar R/C) = length(R/C) + length(\bar R/R)`;
* Gorenstein local duality: `length(R/C) = length(\bar R/R) = δ(R)`;
* the Maugeri--Zito ring-embedding-dimension bound `edim(S) ≥ edim(R) ≥ 2`.
-/

namespace Wilf28

/-- Abstract numerical data attached to a Gorenstein two-branch value ring. -/
structure GorensteinTwoBranchInvariants where
  /-- The value semigroup `S = v(R) ⊆ ℕ²`. -/
  S : GoodSemigroup
  /-- `length_R(R/C)`. -/
  lenRC : ℕ
  /-- `length_R(\bar R/C)`. -/
  lenRbarC : ℕ
  /-- `δ(R) = length_R(\bar R/R)`. -/
  delta : ℕ
  /-- D'Anna's length formula. -/
  h_Danna_length : S.length = lenRC
  /-- D'Anna's conductor formula. -/
  h_Danna_conductor : S.cS = lenRbarC
  /-- Additivity along `0 → R → \bar R → \bar R/R → 0`. -/
  h_exact_sequence : lenRbarC = lenRC + delta
  /-- Gorenstein local duality. -/
  h_local_duality : lenRC = delta
  /-- Maugeri--Zito: `edim(S) ≥ edim(R) ≥ 2`. -/
  h_edim : 2 ≤ edim S

/-- Theorem `thm:gorensteinvalue` (checked reduction): for a Gorenstein
two-branch value semigroup, `g(S) = ℓ(S) = δ(R)` and `c_S = 2δ(R)`. -/
theorem gorenstein_value (D : GorensteinTwoBranchInvariants) :
    D.S.genus = D.delta ∧ D.S.length = D.delta ∧ D.S.cS = 2 * D.delta := by
  have hlength : D.S.length = D.delta := by
    rw [D.h_Danna_length, D.h_local_duality]
  have hcS : D.S.cS = D.delta + D.delta := by
    rw [D.h_Danna_conductor, D.h_exact_sequence, D.h_local_duality]
  have hgenus : D.S.genus = D.delta := by
    unfold GoodSemigroup.genus
    rw [hcS, hlength]
    omega
  exact ⟨hgenus, hlength, by omega⟩

/-- Corollary `cor:gorensteinvalue` (checked reduction): `edim(S) ≥ 2` and the
good Wilf number is nonnegative. -/
theorem gorenstein_value_corollary (D : GorensteinTwoBranchInvariants) :
    2 ≤ edim D.S ∧ 0 ≤ goodWilf D.S := by
  obtain ⟨hgen, hlen, hcS⟩ := gorenstein_value D
  constructor
  · exact D.h_edim
  · unfold goodWilf
    rw [hlen, hcS]
    push_cast
    have hedim : (2 : ℤ) ≤ (edim D.S : ℤ) := by exact_mod_cast D.h_edim
    have hdelta : (0 : ℤ) ≤ (D.delta : ℤ) := by exact_mod_cast Nat.zero_le D.delta
    nlinarith

end Wilf28

import NumericalSemigroup.TauCetiTransport
import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.Depth5General

/-!
# Generic TauCeti transport schemas for depth-five theorems

These wrappers let any depth-five statement proved on the project `NS` base
transport to the axioms-first `AddSubmonoid ℕ` base, with the profile predicate
`P` supplied by the caller.  They are intended for the upcoming all-profile
`q = 5` assembly and its `p₁ ≥ 2` / `p₄ = 0` branches.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace TauCetiTransport

open AddSubmonoid TauCetiPath

/-- Transport `W₀ ≥ Φ₅(n)` (rational form) for any `NS`-predicate `P`. -/
theorem depth5_W0_transfer
    (P : NS → Prop)
    (h : ∀ S : NS, S.q = 5 → P S →
      Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ))
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hP : P (TauCetiPath.toNS S hS (TauCetiPath.ne_top_of_two_le_q S (by omega)))) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤ (TauCetiPath.W0 S : ℚ) := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  have hqT : (TauCetiPath.toNS S hS hproper).q = 5 := by
    rw [TauCetiPath.q_toNS]; exact hq
  have hres := h (TauCetiPath.toNS S hS hproper) hqT hP
  simpa [TauCetiPath.Pleft_toNS, TauCetiPath.W0_toNS, TauCetiPath.nLeft] using hres

/-- Transport `W₀ - ρ ≥ Φ₅(n)` (rational form) for any `NS`-predicate `P`. -/
theorem depth5_W0_sub_rho_transfer
    (P : NS → Prop)
    (h : ∀ S : NS, S.q = 5 → P S →
      Depth5P4.phi S.Pleft.card ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ))
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hP : P (TauCetiPath.toNS S hS (TauCetiPath.ne_top_of_two_le_q S (by omega)))) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤
      ((TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) : ℤ) : ℚ) := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  have hqT : (TauCetiPath.toNS S hS hproper).q = 5 := by
    rw [TauCetiPath.q_toNS]; exact hq
  have hres := h (TauCetiPath.toNS S hS hproper) hqT hP
  simpa [TauCetiPath.Pleft_toNS, TauCetiPath.W0_toNS, TauCetiPath.rho_toNS,
    TauCetiPath.nLeft] using hres

/-- Transport the integer binomial form `W₀ ≥ Φ₅(n)` for any `NS`-predicate `P`. -/
theorem depth5_PhiInt_transfer
    (P : NS → Prop)
    (h : ∀ S : NS, S.q = 5 → P S →
      NumericalSemigroup.FinalConditional.Phi 5 S.Pleft.card ≤ S.W0)
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hP : P (TauCetiPath.toNS S hS (TauCetiPath.ne_top_of_two_le_q S (by omega)))) :
    NumericalSemigroup.FinalConditional.Phi 5 (TauCetiPath.nLeft S) ≤ TauCetiPath.W0 S := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  have hqT : (TauCetiPath.toNS S hS hproper).q = 5 := by
    rw [TauCetiPath.q_toNS]; exact hq
  have hres := h (TauCetiPath.toNS S hS hproper) hqT hP
  simpa [TauCetiPath.Pleft_toNS, TauCetiPath.W0_toNS, TauCetiPath.nLeft] using hres

/-- Transport the integer `W₀ - ρ ≥ Φ₅(n)` form for any `NS`-predicate `P`. -/
theorem depth5_PhiInt_sub_rho_transfer
    (P : NS → Prop)
    (h : ∀ S : NS, S.q = 5 → P S →
      NumericalSemigroup.FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 - (S.rho : ℤ))
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hP : P (TauCetiPath.toNS S hS (TauCetiPath.ne_top_of_two_le_q S (by omega)))) :
    NumericalSemigroup.FinalConditional.Phi 5 (TauCetiPath.nLeft S) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  have hqT : (TauCetiPath.toNS S hS hproper).q = 5 := by
    rw [TauCetiPath.q_toNS]; exact hq
  have hres := h (TauCetiPath.toNS S hS hproper) hqT hP
  simpa [TauCetiPath.Pleft_toNS, TauCetiPath.W0_toNS, TauCetiPath.rho_toNS,
    TauCetiPath.nLeft] using hres

/-- If the `NS`-base all-profile depth-five theorem holds, then its TauCeti
counterpart holds for all TauCeti numerical semigroups of depth five. -/
theorem depth5_general_tauCeti_of_NS
    (h : ∀ S : NS, S.q = 5 → Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ))
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤ (TauCetiPath.W0 S : ℚ) :=
  depth5_W0_transfer (fun _ => True) (fun S hq _ => h S hq) S hS hq trivial

#print axioms depth5_W0_transfer
#print axioms depth5_W0_sub_rho_transfer
#print axioms depth5_PhiInt_transfer
#print axioms depth5_PhiInt_sub_rho_transfer
#print axioms depth5_general_tauCeti_of_NS

end TauCetiTransport
end NumericalSemigroup

import NumericalSemigroup.NSBridge
import NumericalSemigroup.N2Semigroup

/-!
# Elementwise level additivity on the TauCeti base

The previous `LevelAdditivityTauCeti` layer transported the quantitative
pairwise capacity inequality.  This small file also transports the elementwise
three-band incidence and the first-step inequality (`N2Semigroup`) to the
axioms-first `AddSubmonoid ℕ / IsNumericalSemigroup` base.
-/

namespace LevelAdditivityTauCeti

open NumericalSemigroup TauCetiPath

lemma inLevel_toNS_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) {j x : ℕ} :
    TauCetiPath.inLevel S j x ↔ (TauCetiPath.toNS S hS hproper).inLevel j x := by
  have h := NS.inLevel_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper) (j := j) (n := x)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h

lemma mult_toNS_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).mult = TauCetiPath.mult S := by
  rw [← NS.mult_toAddSubmonoid (TauCetiPath.toNS S hS hproper),
    TauCetiPath.toAddSubmonoid_toNS]

/-- Three-band incidence on the TauCeti base. -/
theorem level_add_bounds_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) {u v t x y : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t)
    (hx : TauCetiPath.inLevel S u x) (hy : TauCetiPath.inLevel S v y)
    (hsum : TauCetiPath.inLevel S t (x + y)) :
    u + v ≤ t + 1 ∧ t ≤ u + v + 1 := by
  have hx' := (inLevel_toNS_iff S hS hproper).1 hx
  have hy' := (inLevel_toNS_iff S hS hproper).1 hy
  have hsum' := (inLevel_toNS_iff S hS hproper).1 hsum
  exact N2Semigroup.level_add_bounds hu hv ht hx' hy' hsum'

/-- Adding a first-level generator above the multiplicity advances the level by
one or two, on the TauCeti base. -/
theorem level_add_first_step_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) {u t z x : ℕ}
    (hu : 1 ≤ u) (ht : 1 ≤ t) (hx : TauCetiPath.inLevel S u z)
    (hx1 : TauCetiPath.inLevel S 1 x) (hmx : TauCetiPath.mult S < x)
    (hsum : TauCetiPath.inLevel S t (z + x)) :
    u + 1 ≤ t ∧ t ≤ u + 2 := by
  have hx' := (inLevel_toNS_iff S hS hproper).1 hx
  have hx1' := (inLevel_toNS_iff S hS hproper).1 hx1
  have hsum' := (inLevel_toNS_iff S hS hproper).1 hsum
  have hmx' : (TauCetiPath.toNS S hS hproper).mult < x := by
    rwa [mult_toNS_eq S hS hproper]
  exact N2Semigroup.level_add_first_step hu ht hx' hx1' hmx' hsum'

#print axioms inLevel_toNS_iff
#print axioms level_add_bounds_tauCeti
#print axioms level_add_first_step_tauCeti

end LevelAdditivityTauCeti

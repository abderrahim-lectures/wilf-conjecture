import NumericalSemigroup.NSBridge
import NumericalSemigroup.ConcentratedIdentities
import NumericalSemigroup.Depth5Bands

/-!
# TauCeti endpoint for the concentrated depth-five band development

The combinatorics and arithmetic are proved on `Basic.NS` in `Depth5Bands`.
This file transfers that result to the axioms-first `AddSubmonoid ℕ` base via
`NSBridge.toNS`, and supplies the exact `W0-rho` expansion from Proposition 4.5
via `ConcentratedIdentities`.  Only the graded-algebra band bound remains an
explicit premise.
-/

namespace NumericalSemigroup
namespace Depth5TauCeti

open AddSubmonoid
open TauCetiPath

/-- **Theorem `thm:depth5concentrated` on the axioms-first TauCeti base.** -/
theorem concentrated (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : q S = 5) (hconc : IsConcentrated S)
    (hM : ∃ hproper : S ≠ ⊤,
      Depth5Bands.BandMacaulayFor (toNS S hS hproper)) :
    ((W0 S - (rho S : ℤ) : ℤ) : ℚ) ≥ Depth5P4.phi (nLeft S) := by
  rcases hM with ⟨hproper, hM⟩
  let T := toNS S hS hproper
  have hqT : T.q = 5 := by
    dsimp only [T]
    rw [q_toNS, hq]
  have hconcT : T.Pleft = Section5.firstLevelPrims T :=
    concentrated_toNS S hS hproper hconc
  have hFZ := q5_W0_sub_rho S hS hq hconc
  have hF : (T.W0 : ℚ) - (T.rho : ℚ) =
      4 * (T.Pleft.card : ℚ) * ((T.Pleft.card : ℚ) - 1) +
        (3 * (T.Pleft.card : ℚ) - 5) * (T.alpha 2 : ℚ) +
        (2 * (T.Pleft.card : ℚ) - 5) * (T.alpha 3 : ℚ) +
        ((T.Pleft.card : ℚ) - 5) * (T.alpha 4 : ℚ) -
          5 * (T.alpha 5 : ℚ) := by
    dsimp only [T]
    rw [W0_toNS, rho_toNS, Pleft_toNS,
      alpha_toNS, alpha_toNS, alpha_toNS, alpha_toNS]
    exact_mod_cast hFZ
  have h := Depth5Bands.depth5concentrated hqT hconcT hM hF
  dsimp only [T] at h
  rw [Pleft_toNS, W0_toNS, rho_toNS] at h
  exact_mod_cast h

/-- At depth five, vanishing of the higher profile entries is equivalent to the
paper's concentrated form `P ∩ L = {m} ∪ X1`; this is the forward implication
needed by the theorem. -/
lemma isConcentrated_of_zeroHigherProfile (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : q S = 5)
    (hzero : ZeroHigherProfile S) : IsConcentrated S := by
  classical
  have hm : 0 < mult S := mult_pos S hS
  have hr : rho S < mult S := rho_lt_mult S hS
  have hmprim : IsPrimitive S (mult S) := by
    refine ⟨mult_mem S hS, hm, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hmy := numericalMultiplicity_le (S := S) hy hypos
    have hmz := numericalMultiplicity_le (S := S) hz hzpos
    change mult S ≤ y at hmy
    change mult S ≤ z at hmz
    omega
  have hmc : mult S < conductor S := by
    rw [conductor_eq_q_mul_sub_rho S hS, hq]
    omega
  have hmP : mult S ∈ Pleft S := by
    unfold Pleft primitives
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hmprim⟩, hmc⟩
  unfold IsConcentrated
  ext x
  constructor
  · intro hxP
    change x ∈ (primitives S).filter (fun x => x < conductor S) at hxP
    have hxP' := Finset.mem_filter.mp hxP
    have hxc : x < conductor S := hxP'.2
    have hxprim : IsPrimitive S x := (Finset.mem_filter.mp hxP'.1).2
    have hxS : x ∈ S := hxprim.1
    have hxpos : 0 < x := hxprim.2.1
    have hmx : mult S ≤ x := numericalMultiplicity_le hxS hxpos
    by_cases hxm : x = mult S
    · simp [hxm]
    apply Finset.mem_insert_of_mem
    have hmx' : mult S < x := lt_of_le_of_ne hmx (Ne.symm hxm)
    have hxnot : x - mult S ∉ S := by
      intro hsub
      have hsubpos : 0 < x - mult S := Nat.sub_pos_of_lt hmx'
      have hdecomp : x = (x - mult S) + mult S := by omega
      exact hxprim.2.2 (x - mult S) (mult S) hsub (mult_mem S hS)
        hsubpos hm hdecomp
    have hxap : x ∈ S.aperySet (mult S) := by
      rw [AddSubmonoid.mem_aperySet_iff_sub_notMem]
      exact ⟨hxS, fun _ => hxnot⟩
    obtain ⟨j, hjle, hxj⟩ := exists_mem_Xlevel S hS hxap
    have hlevel := ((mem_Xlevel' S hS).mp hxj).2
    have hjpos : 1 ≤ j := by
      by_contra hj
      have hj0 : j = 0 := by omega
      subst j
      have hu := hlevel.2
      omega
    have hjq : j < q S := by
      by_contra hj
      have hjeq : j = q S := by omega
      subst j
      have hlow := hlevel.1
      have hc := conductor_eq_q_mul_sub_rho S hS
      omega
    by_cases hj1 : j = 1
    · simpa [hj1] using hxj
    have hj2 : 2 ≤ j := by omega
    have hxSl : x ∈ Slevel S j := (mem_Slevel S).mpr
      ⟨hxS, (mem_levelIco S).mpr hlevel⟩
    have hxPj : x ∈ Plevel S j := (mem_Plevel S).mpr ⟨hxSl, hxprim⟩
    have hp0card : (Plevel S j).card = 0 := hzero j hj2 hjq
    have hp0 : Plevel S j = ∅ := Finset.card_eq_zero.mp hp0card
    rw [hp0] at hxPj
    exact (Finset.notMem_empty x hxPj).elim
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · exact hmP
    · have hx' := (mem_Xlevel' S hS).mp hxX
      have hxS : x ∈ S := hx'.1.1
      have hlevel := hx'.2
      have hxpos : 0 < x := by
        have hl := hlevel.1
        omega
      have hxprim : IsPrimitive S x := by
        refine ⟨hxS, hxpos, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hmy := numericalMultiplicity_le (S := S) hy hypos
        have hmz := numericalMultiplicity_le (S := S) hz hzpos
        change mult S ≤ y at hmy
        change mult S ≤ z at hmz
        have hu := hlevel.2
        have hu' : x < 2 * mult S := lt_of_lt_of_le hu (Nat.sub_le _ _)
        omega
      have hxc : x < conductor S := by
        have hu := hlevel.2
        rw [conductor_eq_q_mul_sub_rho S hS, hq]
        omega
      unfold Pleft primitives
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hxprim⟩, hxc⟩

/-- Literal statement wrapper: `q=5` and profile `(n,0,0,0)` imply the
concentrated depth-five bound, with only the graded band input remaining. -/
theorem concentrated_statement (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hM : ∃ hproper : S ≠ ⊤,
      Depth5Bands.BandMacaulayFor (toNS S hS hproper)) :
    Depth5ConcentratedStatement S := by
  intro hq hzero
  exact concentrated S hS hq (isConcentrated_of_zeroHigherProfile S hS hq hzero) hM

#print axioms Depth5TauCeti.concentrated
#print axioms Depth5TauCeti.isConcentrated_of_zeroHigherProfile
#print axioms Depth5TauCeti.concentrated_statement

end Depth5TauCeti
end NumericalSemigroup

import NumericalSemigroup.Paper16FamilyLabels
import NumericalSemigroup.Paper16M4DepthTwoW0

open scoped BigOperators
open Finset
open _root_.Paper16

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma family_Xlevel_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (familyNS a b ha).Xlevel 1 =
      (Finset.Icc 1 a).image (fun i => (a + b + 1) + i) := by
  ext x
  rw [NS.mem_Xlevel]
  constructor
  · rintro ⟨hxap, hxlev⟩
    have hx : x ∈ familyApery a b := by
      rw [← familyNS_apery a b ha hb]; exact hxap
    have hq := familyNS_q a b ha hb
    have hrho := familyNS_rho a b ha hb
    have hm := familyNS_mult a b ha
    change (familyNS a b ha).inLevel 1 x at hxlev
    unfold NS.inLevel at hxlev
    rw [hm, hrho] at hxlev
    rw [familyApery] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp at hxlev
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_Icc.mp hj
      simp at hxlev
      omega
  · intro hximg
    rcases Finset.mem_image.mp hximg with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_Icc.mp hi
    refine ⟨?_, ?_⟩
    · rw [familyNS_apery a b ha hb, familyApery]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    · change (familyNS a b ha).inLevel 1 ((a + b + 1) + i)
      unfold NS.inLevel
      rw [familyNS_mult a b ha, familyNS_rho a b ha hb]
      simp only [one_mul, Nat.sub_zero]
      omega

lemma family_Xlevel_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (familyNS a b ha).Xlevel 2 =
      (Finset.Icc 1 b).image (fun j => 2 * (a + b + 1) + a + j) := by
  ext x
  rw [NS.mem_Xlevel]
  constructor
  · rintro ⟨hxap, hxlev⟩
    have hx : x ∈ familyApery a b := by
      rw [← familyNS_apery a b ha hb]; exact hxap
    have hm := familyNS_mult a b ha
    have hrho := familyNS_rho a b ha hb
    change (familyNS a b ha).inLevel 2 x at hxlev
    unfold NS.inLevel at hxlev
    rw [hm, hrho] at hxlev
    rw [familyApery] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp at hxlev
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_Icc.mp hi
      simp at hxlev
      omega
    · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  · intro hximg
    rcases Finset.mem_image.mp hximg with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_Icc.mp hj
    refine ⟨?_, ?_⟩
    · rw [familyNS_apery a b ha hb, familyApery]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
    · change (familyNS a b ha).inLevel 2 (2 * (a + b + 1) + a + j)
      unfold NS.inLevel
      rw [familyNS_mult a b ha, familyNS_rho a b ha hb]
      simp only [Nat.sub_zero]
      omega

/-- **Paper 16, `prop:depth2`**: the explicit depth-two family, with all
displayed invariants. -/
theorem prop_depth2 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let S := familyNS a b ha
    S.q = 2 ∧ S.rho = 0 ∧ S.conductor = 2 * (a + b + 1) ∧
    S.apery = familyApery a b ∧
    (S.Xlevel 1).card = a ∧ (S.Xlevel 2).card = b ∧
    S.L.card = a + 2 ∧ S.Pleft.card = a + 1 ∧
    S.p 2 = max 0 (b - a) ∧ S.embeddingDim = a + 1 + max 0 (b - a) ∧
    S.dq = a + b + 1 - max 0 (b - a) := by
  intro S
  have hm := familyNS_mult a b ha
  have hq := familyNS_q a b ha hb
  have hrho := familyNS_rho a b ha hb
  have hc := familyNS_conductor a b ha hb
  have hap := familyNS_apery a b ha hb
  have hmemU : familyU a = Finset.Icc 1 a := rfl
  have hUsub : familyU a ⊆ Finset.Icc 1 ((a + b) - 1) := by
    intro u hu; simp only [familyU, Finset.mem_Icc] at hu ⊢; omega
  have hN : 0 < a + b := by omega
  have hNU : a + b ∉ familyU a := by simp [familyU]; omega
  have hhm : 2 ≤ a + b + 1 := by omega
  have hL := depthTwo_L_card (a + b) 0 (familyU a) hhm hN hNU hUsub
  have hP := depthTwo_Pleft_card (a + b) 0 (familyU a) hhm hN hNU hUsub
  have hdq := depthTwo_dq (a + b) 0 (familyU a) hhm hN hNU hUsub
  have halpha := family_alpha (b := b) ha
  have hX1 := family_Xlevel_one a b ha hb
  have hX2 := family_Xlevel_two a b ha hb
  have hX1card : (S.Xlevel 1).card = a := by
    rw [hX1]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h; exact Nat.add_left_cancel h
  have hX2card : (S.Xlevel 2).card = b := by
    rw [hX2]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      change 2 * (a + b + 1) + a + i = 2 * (a + b + 1) + a + j at h
      omega
  have hScardL : S.L.card = a + 2 := by
    have := hL
    simpa [S, familyNS, familyU, Nat.card_Icc] using this
  have hScardP : S.Pleft.card = a + 1 := by
    have := hP
    simpa [S, familyNS, familyU, Nat.card_Icc] using this
  have hSdq : S.dq = a + min a b + 1 := by
    have := hdq
    change (depthTwoNS (a + b) 0 (familyU a) (family_hm (b := b) ha)).dq = _ at this
    have hcardU : (familyU a).card = a := by simp [familyU, Nat.card_Icc]
    have hval : (depthTwoNS (a + b) 0 (familyU a) (family_hm (b := b) ha)).dq =
        a + min a b + 1 := by
      rw [this, hcardU, halpha]
    simpa [S, familyNS] using hval
  have hsum : S.p 2 + S.dq = S.mult := by
    have := S.p_q_add_dq
    rwa [hq] at this
  have hp : S.p 2 = max 0 (b - a) := by
    have hpm : S.p 2 = S.mult - S.dq := by omega
    rw [hpm, hm, hSdq]
    omega
  have he : S.embeddingDim = a + 1 + max 0 (b - a) := by
    rw [S.embeddingDim_eq_Pleft_add_pq, hScardP, hq, hp]
  have hdq2 : S.dq = a + b + 1 - max 0 (b - a) := by
    have hdm : S.dq = S.mult - S.p 2 := by omega
    rw [hdm, hm, hp]
  refine ⟨hq, hrho, hc, hap, hX1card, hX2card, hScardL, hScardP, hp, he, hdq2⟩

lemma familyE_piecewise (a b : ℕ) :
    familyE a b =
      if b ≤ a then b * (2 * a - b + 1) / 2 else a * (a + 1) / 2 := by
  by_cases hba : b ≤ a
  · rw [if_pos hba]
    have h := twice_familyE (a := a) (b := b) hba
    omega
  · rw [if_neg hba]
    have h := twice_familyE_of_lt (a := a) (b := b) (by omega)
    omega

/-- **Paper 16, `prop:depth2comp`**: exact comparability structure of the
explicit family and its strict-comparability count. -/
theorem prop_depth2comp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let S := familyNS a b ha
    (∀ x y : QType S, x < y ↔
      ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.Icc 1 b,
        x.1 = (a + b + 1) + i ∧ y.1 = 2 * (a + b + 1) + a + j ∧ j ≤ i) ∧
    (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)).card = familyE a b ∧
    familyE a b = if b ≤ a then b * (2 * a - b + 1) / 2 else a * (a + 1) / 2 := by
  intro S
  refine ⟨?_, ?_, familyE_piecewise a b⟩
  · intro x y
    constructor
    · intro hlt
      have hlev := family_lt_levels a b ha hb hlt
      rcases hlev.1 with ⟨i, hi, hix⟩
      rcases hlev.2 with ⟨j, hj, hjx⟩
      have hs := (family_qtype_lt_iff a b ha x y).mp hlt
      have hcomp : j ≤ i := by
        rw [hix, hjx] at hs
        exact (family_comparability_iff a b ha hi hj).mp hs
      exact ⟨i, hi, j, hj, hix, hjx, hcomp⟩
    · rintro ⟨i, hi, j, hj, hix, hjx, hcomp⟩
      have hs : StrictSemigroupOrder S ((a + b + 1) + i)
          (2 * (a + b + 1) + a + j) :=
        (family_comparability_iff a b ha hi hj).mpr hcomp
      have hlt := (family_qtype_lt_iff a b ha x y).mpr (by
        rw [hix, hjx]; exact hs)
      exact hlt
  · exact family_strictComparable_card a b ha hb

end

end Paper16
end NumericalSemigroup

import NumericalSemigroup.Paper15Additive
import NumericalSemigroup.Paper15Obstruction
/-!
# Direct level-two and level-three interpretation of the additive obstruction
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

lemma mem_pairSums_iff (Δ : Finset ℕ) {s : ℕ} :
    s ∈ pairSums Δ ↔ ∃ a ∈ Δ, ∃ b ∈ Δ, a + b = s := by
  classical
  rw [pairSums, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    induction p using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sym2_iff] at hp
      refine ⟨a, hp a (by simp), b, hp b (by simp), ?_⟩
      simp [pairSum]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Sym2.mk a b, ?_, ?_⟩
    · rw [Finset.mem_sym2_iff]
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [pairSum]

/-- A triple symmetric power with named entries. -/
def addOffsetTriple (a b c : ℕ) : Sym ℕ 3 := a ::ₛ b ::ₛ c ::ₛ Sym.nil

lemma tripleSum_offsetTriple (a b c : ℕ) :
    tripleSum (addOffsetTriple a b c) = a + b + c := by
  simp [addOffsetTriple, tripleSum, Sym.coe_cons]
  ring

lemma addOffsetTriple_mem_sym {Δ : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ Δ) (hb : b ∈ Δ) (hc : c ∈ Δ) : addOffsetTriple a b c ∈ Δ.sym 3 := by
  rw [Finset.mem_sym_iff]
  intro d hd
  simp [addOffsetTriple] at hd
  rcases hd with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

lemma levelOne_generator_mem {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) {d : ℕ} (hd : d ∈ Δ) : S.mult + d ∈ S := by
  have hP : S.mult + d ∈ S.Pleft := by
    rw [hΔ.2.2, Finset.mem_insert]
    exact Or.inr (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 hP).1).1

lemma levelOne_mult_mem (S : NS) : S.mult + 0 ∈ S := by simpa using S.mult_mem

lemma levelOne_pair_offset_mem {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) {s : ℕ}
    (hs : s = 0 ∨ s ∈ Δ ∨ s ∈ pairSums Δ) : 2 * S.mult + s ∈ S := by
  change 2 * S.mult + s ∈ S.carrier
  rcases hs with rfl | hs | hs
  · have h := S.mul_mult_mem 2
    change 2 * S.mult ∈ S.carrier at h
    convert h using 1 <;> ring
  · have h := S.add_mem S.mult_mem (levelOne_generator_mem hΔ hs)
    convert h using 1 <;> ring
  · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_pairSums_iff Δ).mp hs
    have h := S.add_mem (levelOne_generator_mem hΔ ha) (levelOne_generator_mem hΔ hb)
    convert h using 1 <;> ring

lemma levelOne_mult_offset_not_mem {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) {s : ℕ}
    (hs0 : s ≠ 0) (hsΔ : s ∉ Δ) (hsτ : s < S.mult - S.rho) :
    S.mult + s ∉ S := by
  intro hx
  have hspos : 0 < s := Nat.pos_of_ne_zero hs0
  have hxpos : 0 < S.mult + s := by omega
  have hsρ : s + S.rho < S.mult := Nat.lt_sub_iff_add_lt.mp hsτ
  have hsm : s < S.mult := by omega
  have hp : S.IsPrimitive (S.mult + s) := by
    refine ⟨hx, hxpos, ?_⟩
    intro y z hy hz hypos hzpos hsum
    have hym := S.mult_le hy hypos
    have hzm := S.mult_le hz hzpos
    omega
  have hxc : S.mult + s < S.conductor := by
    have hc := S.conductor_eq_q_mul_sub_rho
    have hmul : 3 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult (by omega)
    have hrho := S.rho_lt_mult
    omega
  have hP := (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hp, hxc⟩
  rw [hΔ.2.2, Finset.mem_insert] at hP
  rcases hP with heq | him
  · exact hs0 (by omega)
  · obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp him
    have hds : d = s := by omega
    subst d
    exact hsΔ hd

lemma levelOne_Xlevel_two_eq_image {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) :
    S.Xlevel 2 = (goodPairSums Δ (S.mult - S.rho)).image
      (fun s => 2 * S.mult + s) := by
  have hconc := levelOnePleft_eq_firstLevelPrims hΔ hq
  ext x
  rw [S.mem_Xlevel]
  constructor
  · rintro ⟨hx, hlev⟩
    have hxX := S.mem_Xlevel.mpr ⟨hx, hlev⟩
    have hnon := Depth5Bands.not_primitive_of_aperyLevel_lt_q hconc
      (j := 2) (by omega) (by omega) hxX
    obtain ⟨r, hr2, hrj, hxr⟩ := Depth5Bands.exists_exact_X1 hconc
      (j := 2) (by omega) hxX hnon
    have hr : r = 2 := by omega
    subst r
    rw [show (2 : ℕ) = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    obtain ⟨y, hy, a, ha, hxy⟩ := hxr
    rw [Section5.mem_sumExact_one] at hy
    obtain ⟨d, hd, hdy⟩ := offset_of_mem_Xlevel_one hΔ hq hy
    obtain ⟨e, he, hae⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst y
    subst a
    subst x
    let s := d + e
    have hpair : s ∈ pairSums Δ := (mem_pairSums_iff Δ).mpr ⟨d, hd, e, he, rfl⟩
    have hsτ : s < S.mult - S.rho := by
      dsimp [NS.inLevel] at hlev
      dsimp [s]
      omega
    have hxap := hx
    have hxm : (2 * S.mult + (d + e)) - S.mult ∉ S := by
      have hx' := (S.mem_apery).1 hxap
      have heq : 2 * S.mult + (d + e) = S.mult + d + (S.mult + e) := by ring
      rw [heq]
      exact hx'.2.resolve_left (by
        have hdpos := (hΔ.2.1 d hd).1
        have hm := S.mult_pos
        omega)
    have hs0 : s ≠ 0 := by
      intro hs0
      apply hxm
      dsimp [s] at hs0 ⊢
      have heq : 2 * S.mult + (d + e) - S.mult = S.mult + (d + e) := by omega
      rw [heq, hs0]
      simpa using S.mult_mem
    have hsΔ : s ∉ Δ := by
      intro hsΔ
      apply hxm
      have hm := levelOne_generator_mem hΔ hsΔ
      have heq : 2 * S.mult + (d + e) - S.mult = S.mult + (d + e) := by omega
      rw [heq]
      exact hm
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, by dsimp [s]; ring⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpair, hsτ⟩, hsΔ⟩
  · intro hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hs' : s ∈ lowPairSums Δ (S.mult - S.rho) ∧ s ∉ Δ :=
      Finset.mem_sdiff.mp hs
    have hsτ : s < S.mult - S.rho := (Finset.mem_filter.mp hs'.1).2
    have hpair : s ∈ pairSums Δ := (Finset.mem_filter.mp hs'.1).1
    have hs0 : s ≠ 0 := by
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_pairSums_iff Δ).mp hpair
      have ha0 := (hΔ.2.1 a ha).1
      have hb0 := (hΔ.2.1 b hb).1
      omega
    have hxS : 2 * S.mult + s ∈ S := levelOne_pair_offset_mem hΔ (Or.inr (Or.inr hpair))
    refine ⟨(S.mem_apery).2 ⟨hxS, Or.inr ?_⟩, ?_⟩
    · have hn := levelOne_mult_offset_not_mem hΔ hq hs0 hs'.2 hsτ
      have heq : 2 * S.mult + s - S.mult = S.mult + s := by omega
      rw [heq]
      exact hn
    · unfold NS.inLevel
      have hsρ : s + S.rho < S.mult := Nat.lt_sub_iff_add_lt.mp hsτ
      omega

lemma levelOne_alpha_two {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) :
    S.alpha 2 = (goodPairSums Δ (S.mult - S.rho)).card := by
  have hset := levelOne_Xlevel_two_eq_image hΔ hq
  have hcard : (S.Xlevel 2).card = (goodPairSums Δ (S.mult - S.rho)).card := by
    rw [hset, Finset.card_image_of_injective]
    intro a b hab
    exact Nat.add_left_cancel hab
  simpa [NS.alpha, show 2 < S.q by omega] using hcard

lemma levelOne_Xlevel_three_subset {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) :
    S.Xlevel 3 ⊆
      (newTripleSums Δ (S.mult - S.rho)).image (fun s => 3 * S.mult + s) ∪
        (pairSums Δ).image (fun s => 2 * S.mult + s) := by
  have hconc := levelOnePleft_eq_firstLevelPrims hΔ hq
  intro x hx
  have hnon := Depth5Bands.not_primitive_of_aperyLevel_lt_q hconc
    (j := 3) (by omega) (by omega) hx
  obtain ⟨r, hr2, hrj, hxr⟩ := Depth5Bands.exists_exact_X1 hconc
    (j := 3) (by omega) hx hnon
  have hr : r = 2 ∨ r = 3 := by omega
  have hlev := ((S.mem_Xlevel).1 hx).2
  have hxap := ((S.mem_Xlevel).1 hx).1
  rcases hr with rfl | rfl
  · rw [show (2 : ℕ) = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    obtain ⟨y, hy, a, ha, hxy⟩ := hxr
    rw [Section5.mem_sumExact_one] at hy
    obtain ⟨d, hd, hdy⟩ := offset_of_mem_Xlevel_one hΔ hq hy
    obtain ⟨e, he, hae⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst y
    subst a
    subst x
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨d + e, (mem_pairSums_iff Δ).mpr ⟨d, hd, e, he, rfl⟩,
      by ring⟩
  · rw [show (3 : ℕ) = 2 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    obtain ⟨y, hy, a, ha, hxy⟩ := hxr
    rw [show (2 : ℕ) = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hy
    obtain ⟨z, hz, b, hb, hyz⟩ := hy
    rw [Section5.mem_sumExact_one] at hz
    obtain ⟨d, hd, hdz⟩ := offset_of_mem_Xlevel_one hΔ hq hz
    obtain ⟨e, he, heb⟩ := offset_of_mem_Xlevel_one hΔ hq hb
    obtain ⟨f, hf, fha⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst z
    subst b
    subst y
    subst a
    subst x
    let s := d + e + f
    have ht : s ∈ tripleSums Δ := by
      exact Finset.mem_image.mpr ⟨addOffsetTriple d e f, addOffsetTriple_mem_sym hd he hf,
        tripleSum_offsetTriple d e f⟩
    have hsτ : s < S.mult - S.rho := by
      dsimp [NS.inLevel] at hlev
      dsimp [s]
      omega
    have hxm : (3 * S.mult + (d + e + f)) - S.mult ∉ S := by
      have hx' := (S.mem_apery).1 hxap
      have heq : 3 * S.mult + (d + e + f) = S.mult + d + (S.mult + e) + (S.mult + f) := by ring
      rw [heq]
      exact hx'.2.resolve_left (by
        have hdpos := (hΔ.2.1 d hd).1
        have hm := S.mult_pos
        omega)
    have hs0 : s ≠ 0 := by
      intro hs0
      apply hxm
      have hm := levelOne_pair_offset_mem (S := S) (Δ := Δ) hΔ
        (s := d + e + f) (Or.inl hs0)
      have heq : 3 * S.mult + (d + e + f) - S.mult = 2 * S.mult + (d + e + f) := by omega
      rw [heq]
      exact hm
    have hsΔ : s ∉ Δ := by
      intro hsΔ
      apply hxm
      have hm := levelOne_pair_offset_mem hΔ (s := s) (Or.inr (Or.inl hsΔ))
      have heq : 3 * S.mult + (d + e + f) - S.mult = 2 * S.mult + (d + e + f) := by omega
      rw [heq]
      exact hm
    have hspair : s ∉ lowPairSums Δ (S.mult - S.rho) := by
      intro hsP
      apply hxm
      have hp : s ∈ pairSums Δ := (Finset.mem_filter.mp hsP).1
      have hm := levelOne_pair_offset_mem hΔ (s := s) (Or.inr (Or.inr hp))
      have heq : 3 * S.mult + (d + e + f) - S.mult = 2 * S.mult + (d + e + f) := by omega
      rw [heq]
      exact hm
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, by dsimp [s]; ring⟩
    show s ∈ newTripleSums Δ (S.mult - S.rho)
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨ht, hsτ⟩, ?_⟩
    simp only [Finset.mem_union]
    exact fun h => h.elim hsΔ hspair

lemma levelOne_alpha_three_bound {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) :
    S.alpha 3 ≤ (newTripleSums Δ (S.mult - S.rho)).card + pairCount Δ := by
  have hsub := levelOne_Xlevel_three_subset hΔ hq
  have hcard : (S.Xlevel 3).card ≤
      (newTripleSums Δ (S.mult - S.rho)).card + pairCount Δ := by
    calc
      (S.Xlevel 3).card ≤
          ((newTripleSums Δ (S.mult - S.rho)).image (fun s => 3 * S.mult + s) ∪
            (pairSums Δ).image (fun s => 2 * S.mult + s)).card :=
        Finset.card_le_card hsub
      _ ≤ ((newTripleSums Δ (S.mult - S.rho)).image (fun s => 3 * S.mult + s)).card +
          ((pairSums Δ).image (fun s => 2 * S.mult + s)).card := Finset.card_union_le _ _
      _ ≤ (newTripleSums Δ (S.mult - S.rho)).card + (pairSums Δ).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (newTripleSums Δ (S.mult - S.rho)).card + pairCount Δ := by
        unfold pairCount
        exact Nat.add_le_add_left Finset.card_image_le _
  have hα : S.alpha 3 = (S.Xlevel 3).card := by
    simp [NS.alpha, show 3 < S.q by omega]
  omega

/-- Direct proof of the semantic input to `prop:additive`. -/
theorem levelOneAdditiveInterpretation_proved : LevelOneAdditiveInterpretation := by
  intro S Δ hq hΔcard hΔlt hPleft
  have hΔ : LevelOneOffsets S Δ := ⟨hΔcard, hΔlt, hPleft⟩
  exact ⟨levelOne_alpha_two hΔ hq, levelOne_alpha_three_bound hΔ hq⟩

end

end Paper15
end NumericalSemigroup

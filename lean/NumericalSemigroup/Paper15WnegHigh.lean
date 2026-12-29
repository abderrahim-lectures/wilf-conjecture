import NumericalSemigroup.Paper15Wneg
import NumericalSemigroup.Paper15TopLevel
import NumericalSemigroup.Depth5Bands

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

variable {S : NS} {Δ : Finset ℕ}

/-- Offsets of left primitives: `{0} ∪ Δ`. -/
def HighOff (Δ : Finset ℕ) : Finset ℕ := insert 0 Δ

lemma zero_mem_highOff (Δ : Finset ℕ) : 0 ∈ HighOff Δ := by
  simp [HighOff]

lemma mem_highOff {a : ℕ} : a ∈ HighOff Δ ↔ a = 0 ∨ a ∈ Δ := by
  simp [HighOff]

lemma card_highOff (hΔrange : ∀ d ∈ Δ, 1 ≤ d) : (HighOff Δ).card = Δ.card + 1 := by
  have h0 : (0 : ℕ) ∉ Δ := by
    intro h; have := hΔrange 0 h; omega
  simp [HighOff, h0]

lemma Pleft_eq_highP (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d))) :
    ∀ p ∈ S.Pleft, ∃ a ∈ HighOff Δ, p = S.mult + a := by
  intro p hp
  rw [hPleft] at hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact ⟨0, mem_highOff.mpr (Or.inl rfl), by simp⟩
  · rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    exact ⟨d, mem_highOff.mpr (Or.inr hd), rfl⟩

lemma not_mem_image_of_pos (hΔrange : ∀ d ∈ Δ, 1 ≤ d) :
    S.mult ∉ Δ.image (fun d => S.mult + d) := by
  intro h
  rcases Finset.mem_image.mp h with ⟨d, hd, heq⟩
  have := hΔrange d hd
  omega

lemma Pleft_mem_S {p : ℕ} (hp : p ∈ S.Pleft) : p ∈ S :=
  (S.mem_primitives.mp (S.mem_Pleft.mp hp).1).1

lemma Pleft_isPrimitive {p : ℕ} (hp : p ∈ S.Pleft) : S.IsPrimitive p :=
  S.mem_primitives.mp (S.mem_Pleft.mp hp).1

lemma Pleft_card_of_high (hΔrange : ∀ d ∈ Δ, 1 ≤ d)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d))) :
    nLeft S = Δ.card + 1 := by
  unfold nLeft
  rw [hPleft, Finset.card_insert_of_notMem (not_mem_image_of_pos hΔrange),
    Finset.card_image_of_injective _ (fun a b h => by omega)]

/-- The ceiling `T = ceil(τ/2)` with `τ = m - ρ`. -/
def HighT (S : NS) : ℕ := (S.mult - S.rho + 1) / 2

lemma highT_le_of_high (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d) {d : ℕ} (hd : d ∈ Δ) :
    HighT S ≤ d := by
  unfold HighT
  have := hhigh d hd
  omega

lemma high_tau_le_of_mem_delta (hΔrange : ∀ d ∈ Δ, d < S.mult - S.rho) {d : ℕ} (hd : d ∈ Δ) :
    d < S.mult - S.rho := hΔrange d hd

lemma high_tau_split (hmρ : S.rho < S.mult) :
    S.mult = (S.mult - S.rho) + S.rho := by omega

/-! ### Empty second level -/

lemma multiset_sum_ge_card_mul {ms : Multiset ℕ} {m : ℕ}
    (h : ∀ p ∈ ms, m ≤ p) : ms.card * m ≤ ms.sum := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : m ≤ a := h a (by simp)
      have hs : ∀ p ∈ s, m ≤ p := fun p hp => h p (by simp [hp])
      have := ih hs
      rw [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
      omega

lemma not_inLevel_two_mult (hmρ : S.rho < S.mult) : ¬ S.inLevel 2 S.mult := by
  unfold NS.inLevel
  omega

lemma not_inLevel_two_mult_add (hmρ : S.rho < S.mult) {d : ℕ}
    (hd : d < S.mult - S.rho) : ¬ S.inLevel 2 (S.mult + d) := by
  unfold NS.inLevel
  omega

lemma Xlevel_two_empty (hq4 : S.q = 4)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d) :
    S.Xlevel 2 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' := (S.mem_Xlevel).1 hx
  have hxap : x ∈ S.apery := hx'.1
  have hlev : S.inLevel 2 x := hx'.2
  have hxS : x ∈ S := (S.mem_apery).1 hxap |>.1
  have hxpos : 0 < x := by
    unfold NS.inLevel at hlev
    have hm := S.mult_pos
    have hr := S.rho_lt_mult
    omega
  obtain ⟨ms, hmsP, hmsum⟩ := Paper9.exists_primitive_multiset S hxS hxpos
  have hlev_x : S.inLevel 2 x := hx'.2
  have hms_left : ∀ p ∈ ms, p ∈ S.Pleft := by
    intro p hp
    have hpP := hmsP p hp
    have hpS : p ∈ S := (S.mem_primitives).mp hpP |>.1
    have hppos : 0 < p := (S.mem_primitives).mp hpP |>.2.1
    have hple : p ≤ x := by
      rw [← hmsum]
      exact Multiset.le_sum_of_mem hp
    have hpc : p < S.conductor := by
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hq4] at hc
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      unfold NS.inLevel at hlev
      have : x < 4 * S.mult - S.rho := by omega
      omega
    exact (S.mem_Pleft).2 ⟨hpP, hpc⟩
  have hcard_le : ms.card ≤ 2 := by
    by_contra hgt
    have hge : 3 ≤ ms.card := by omega
    have hsum_ge : ms.card * S.mult ≤ x := by
      rw [← hmsum]
      exact multiset_sum_ge_card_mul (fun p hp => by
        have hpP := hmsP p hp
        have hpS : p ∈ S := (S.mem_primitives).mp hpP |>.1
        have hppos : 0 < p := (S.mem_primitives).mp hpP |>.2.1
        exact S.mult_le hpS hppos)
    have hmul : 3 * S.mult ≤ ms.card * S.mult := Nat.mul_le_mul_right S.mult hge
    unfold NS.inLevel at hlev
    have hr := S.rho_lt_mult
    omega
  have hcard_ne0 : ms.card ≠ 0 := by
    intro h0
    rw [Multiset.card_eq_zero.mp h0] at hmsum
    simp at hmsum
    omega
  have hcard_ne1 : ms.card ≠ 1 := by
    intro h1
    obtain ⟨p, hp_eq⟩ := Multiset.card_eq_one.mp h1
    have hp : p ∈ ms := by rw [hp_eq]; simp
    have hpP := hmsP p hp
    have hp_mem_left := hms_left p hp
    have hp_le := (S.mem_Pleft).1 hp_mem_left
    rw [hPleft, Finset.mem_insert] at hp_mem_left
    have hsum_p : p = x := by
      rw [hp_eq] at hmsum
      simpa using hmsum
    rcases hp_mem_left with hp_eq_m | hp_img
    · have hx_eq : x = S.mult := by omega
      rw [hx_eq] at hlev_x
      exact not_inLevel_two_mult S.rho_lt_mult hlev_x
    · rcases Finset.mem_image.mp hp_img with ⟨d, hd, hd_eq⟩
      have hx_eq : x = S.mult + d := by omega
      rw [hx_eq] at hlev_x
      exact not_inLevel_two_mult_add S.rho_lt_mult (hΔrange d hd).2 hlev_x
  have hcard_eq2 : ms.card = 2 := by omega
  obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.mp hcard_eq2
  have hp : p ∈ ms := by rw [hpq]; simp
  have hq : q ∈ ms := by rw [hpq]; simp
  obtain ⟨a, haOff, hp_eq⟩ := Pleft_eq_highP hPleft p (hms_left p hp)
  obtain ⟨b, hbOff, hq_eq⟩ := Pleft_eq_highP hPleft q (hms_left q hq)
  have hx_eq : x = 2 * S.mult + (a + b) := by
    rw [← hmsum, hpq, Multiset.sum_pair, hp_eq, hq_eq]
    ring
  simp only [HighOff, Finset.mem_insert, Finset.mem_singleton] at haOff hbOff
  rcases haOff with rfl | haΔ
  · rcases hbOff with rfl | hbΔ
    · -- x = 2m, contradict Apéry
      have hxmS : x - S.mult ∈ S := by
        have hx2m : x = 2 * S.mult := by omega
        have hsub : 2 * S.mult - S.mult = S.mult := by omega
        rw [hx2m, hsub]
        exact S.mult_mem
      have hxap' := (S.mem_apery).1 hxap
      have hgt : S.mult ≤ x := by
        unfold NS.inLevel at hlev; omega
      rcases hxap'.2 with hlt | hnot
      · omega
      · exact hnot hxmS
    · -- x = 2m + b, x-m = m+b ∈ S
      have hxmS : x - S.mult ∈ S := by
        have hx2mb : x = 2 * S.mult + b := by omega
        have hsub : 2 * S.mult + b - S.mult = S.mult + b := by omega
        rw [hx2mb, hsub]
        exact Pleft_mem_S (by
          rw [hPleft, Finset.mem_insert]
          right
          exact Finset.mem_image.mpr ⟨b, hbΔ, rfl⟩)
      have hxap' := (S.mem_apery).1 hxap
      have hgt : S.mult ≤ x := by unfold NS.inLevel at hlev; omega
      rcases hxap'.2 with hlt | hnot
      · omega
      · exact hnot hxmS
  · rcases hbOff with rfl | hbΔ
    · have hxmS : x - S.mult ∈ S := by
        have hx2ma : x = 2 * S.mult + a := by omega
        have hsub : 2 * S.mult + a - S.mult = S.mult + a := by omega
        rw [hx2ma, hsub]
        exact Pleft_mem_S (by
          rw [hPleft, Finset.mem_insert]
          right
          exact Finset.mem_image.mpr ⟨a, haΔ, rfl⟩)
      have hxap' := (S.mem_apery).1 hxap
      have hgt : S.mult ≤ x := by unfold NS.inLevel at hlev; omega
      rcases hxap'.2 with hlt | hnot
      · omega
      · exact hnot hxmS
    · have hpair_ge : S.mult - S.rho ≤ a + b := by
        have ha := hhigh a haΔ
        have hb := hhigh b hbΔ
        omega
      unfold NS.inLevel at hlev
      have hr := S.rho_lt_mult
      omega

/-! ### Lower bound on the third level -/

lemma sumExact_one_eq (A : Finset ℕ) : Section5.sumExact A 1 = A := by
  ext x
  rw [Section5.mem_sumExact_succ]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    rw [Section5.mem_sumExact_zero] at hy
    subst y
    simpa using ha
  · intro hx
    exact ⟨0, Section5.mem_sumExact_zero.mpr rfl, x, hx, by simp⟩

lemma sumExact_two_spec {s : ℕ} :
    s ∈ Section5.sumExact Δ 2 ↔ ∃ a ∈ Δ, ∃ b ∈ Δ, a + b = s := by
  rw [Section5.mem_sumExact_succ, sumExact_one_eq]

lemma high_pair_ge (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d) {s : ℕ}
    (hs : s ∈ Section5.sumExact Δ 2) :
    S.mult - S.rho ≤ s ∧ s < 2 * (S.mult - S.rho) := by
  rw [sumExact_two_spec] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  have ha1 := hΔrange a ha
  have hb1 := hΔrange b hb
  have hha := hhigh a ha
  have hhb := hhigh b hb
  constructor <;> omega

lemma mem_Pleft_iff_high
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d))) {p : ℕ} :
    p ∈ S.Pleft ↔ p = S.mult ∨ ∃ d ∈ Δ, p = S.mult + d := by
  rw [hPleft, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · rcases Finset.mem_image.mp h with ⟨d, hd, rfl⟩
      exact Or.inr ⟨d, hd, rfl⟩
  · rintro (h | ⟨d, hd, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr ⟨d, hd, rfl⟩)

lemma high_x_mem_X3 (hq4 : S.q = 4) (hmρ : S.rho < S.mult)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d)
    {s : ℕ} (hs : s ∈ Section5.sumExact Δ 2)
    (hnot : s ∉ insert S.mult (Δ.image (fun d => S.mult + d))) :
    2 * S.mult + s ∈ S.Xlevel 3 := by
  obtain ⟨a0, ha0, b0, hb0, hsab⟩ := sumExact_two_spec.mp hs
  have hΔpos : ∀ d ∈ Δ, 1 ≤ d := fun d hd => (hΔrange d hd).1
  have hΔlt : ∀ d ∈ Δ, d < S.mult - S.rho := fun d hd => (hΔrange d hd).2
  have hpair := high_pair_ge hΔrange hhigh hs
  have hτpos : 0 < S.mult - S.rho := by omega
  have hmaS : S.mult + a0 ∈ S := by
    apply Pleft_mem_S
    rw [mem_Pleft_iff_high hPleft]
    exact Or.inr ⟨a0, ha0, rfl⟩
  have hmbS : S.mult + b0 ∈ S := by
    apply Pleft_mem_S
    rw [mem_Pleft_iff_high hPleft]
    exact Or.inr ⟨b0, hb0, rfl⟩
  have hxS : 2 * S.mult + s ∈ S := by
    have hsum : (S.mult + a0) + (S.mult + b0) = 2 * S.mult + s := by omega
    rw [← hsum]
    exact S.add_mem hmaS hmbS
  have hxlevel : S.inLevel 3 (2 * S.mult + s) := by
    unfold NS.inLevel
    have := hpair.1
    have := hpair.2
    omega
  have hxm_not : (2 * S.mult + s) - S.mult ∉ S := by
    have hsub : (2 * S.mult + s) - S.mult = S.mult + s := by omega
    rw [hsub]
    intro hyS
    have hypos : 0 < S.mult + s := by omega
    have hyc : S.mult + s < S.conductor := by
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hq4] at hc
      have h2 := hpair.2
      omega
    have hy_lt_3m : S.mult + s < 3 * S.mult := by
      have h2 := hpair.2
      omega
    obtain ⟨ms, hmsP, hmsum⟩ := Paper9.exists_primitive_multiset S hyS hypos
    have hms_left : ∀ p ∈ ms, p ∈ S.Pleft := by
      intro p hp
      have hpP := hmsP p hp
      have hple : p ≤ S.mult + s := by
        rw [← hmsum]
        exact Multiset.le_sum_of_mem hp
      have hpc : p < S.conductor := lt_of_le_of_lt hple hyc
      exact (S.mem_Pleft).2 ⟨hpP, hpc⟩
    have hcard_le : ms.card ≤ 2 := by
      by_contra hgt
      have hge : 3 ≤ ms.card := by omega
      have hsum_ge : ms.card * S.mult ≤ S.mult + s := by
        rw [← hmsum]
        exact multiset_sum_ge_card_mul (fun p hp => by
          have hpP := hmsP p hp
          have hpS : p ∈ S := (S.mem_primitives.mp hpP).1
          have hppos : 0 < p := (S.mem_primitives.mp hpP).2.1
          exact S.mult_le hpS hppos)
      have hmul : 3 * S.mult ≤ ms.card * S.mult := Nat.mul_le_mul_right S.mult hge
      omega
    have hcard_ne0 : ms.card ≠ 0 := by
      intro h0
      rw [Multiset.card_eq_zero.mp h0] at hmsum
      simp at hmsum
      omega
    have hcard_ne1 : ms.card ≠ 1 := by
      intro h1
      obtain ⟨p, hp_eq⟩ := Multiset.card_eq_one.mp h1
      have hp : p ∈ ms := by rw [hp_eq]; simp
      have hp_left := hms_left p hp
      have hpy : p = S.mult + s := by
        rw [hp_eq] at hmsum
        simpa using hmsum
      have hp_high := (mem_Pleft_iff_high hPleft).mp hp_left
      rcases hp_high with hp_m | ⟨d, hd, hp_md⟩
      · omega
      · have hdlt := hΔlt d hd
        have hsge := hpair.1
        omega
    have hcard_eq2 : ms.card = 2 := by omega
    obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.mp hcard_eq2
    have hp : p ∈ ms := by rw [hpq]; simp
    have hq : q ∈ ms := by rw [hpq]; simp
    have hp_left := hms_left p hp
    have hq_left := hms_left q hq
    obtain ⟨a, haOff, hp_eq⟩ : ∃ a ∈ HighOff Δ, p = S.mult + a := by
      rcases (mem_Pleft_iff_high hPleft).mp hp_left with h | ⟨d, hd, h⟩
      · exact ⟨0, by simp [HighOff], by omega⟩
      · exact ⟨d, by simp [HighOff, hd], h⟩
    obtain ⟨b, hbOff, hq_eq⟩ : ∃ b ∈ HighOff Δ, q = S.mult + b := by
      rcases (mem_Pleft_iff_high hPleft).mp hq_left with h | ⟨d, hd, h⟩
      · exact ⟨0, by simp [HighOff], by omega⟩
      · exact ⟨d, by simp [HighOff, hd], h⟩
    have hy_eq : S.mult + s = 2 * S.mult + (a + b) := by
      rw [← hmsum, hpq, Multiset.sum_pair, hp_eq, hq_eq]
      ring
    have hs_eq : s = S.mult + (a + b) := by omega
    have hsm : s ≤ S.mult + (a + b) := by omega
    simp only [HighOff, Finset.mem_insert] at haOff hbOff
    rcases haOff with rfl | haΔ
    · rcases hbOff with rfl | hbΔ
      · apply hnot
        simp only [Finset.mem_insert]
        left
        omega
      · apply hnot
        simp only [Finset.mem_insert]
        right
        exact Finset.mem_image.mpr ⟨b, hbΔ, by omega⟩
    · rcases hbOff with rfl | hbΔ
      · apply hnot
        simp only [Finset.mem_insert]
        right
        exact Finset.mem_image.mpr ⟨a, haΔ, by omega⟩
      · have hha := hhigh a haΔ
        have hhb := hhigh b hbΔ
        have hs_lt := hpair.2
        omega
  have hxap : 2 * S.mult + s ∈ S.apery := by
    rw [S.mem_apery]
    exact ⟨hxS, Or.inr hxm_not⟩
  exact (S.mem_Xlevel).2 ⟨hxap, hxlevel⟩

lemma alpha3_lower_high (hq4 : S.q = 4) (hmρ : S.rho < S.mult)
    (hΔcard : 1 ≤ Δ.card)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d) :
    (Section5.sumExact Δ 2).card - nLeft S ≤ S.alpha 3 := by
  classical
  let Dset := Section5.sumExact Δ 2
  let Bad := Dset ∩ insert S.mult (Δ.image (fun d => S.mult + d))
  let Good := Dset \ Bad
  have hGood : ∀ s ∈ Good, 2 * S.mult + s ∈ S.Xlevel 3 := by
    intro s hs
    have hsD : s ∈ Dset := (Finset.mem_sdiff.mp hs).1
    have hsnotbad : s ∉ Bad := (Finset.mem_sdiff.mp hs).2
    have hsnot : s ∉ insert S.mult (Δ.image (fun d => S.mult + d)) := by
      intro h
      exact hsnotbad (Finset.mem_inter.mpr ⟨hsD, h⟩)
    exact high_x_mem_X3 hq4 hmρ hΔrange hPleft hhigh hsD hsnot
  have hinj : Set.InjOn (fun s => 2 * S.mult + s) (↑Good : Set ℕ) := by
    intro a ha b hb hab
    dsimp at hab
    omega
  have hcard_image : (Good.image (fun s => 2 * S.mult + s)).card = Good.card :=
    Finset.card_image_of_injOn hinj
  have hsubX : Good.image (fun s => 2 * S.mult + s) ⊆ S.Xlevel 3 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    exact hGood s hs
  have hXcard : Good.card ≤ (S.Xlevel 3).card := by
    rw [← hcard_image]
    exact Finset.card_le_card hsubX
  have hBad_card : Bad.card ≤ nLeft S := by
    have hBad_sub : Bad ⊆ insert S.mult (Δ.image (fun d => S.mult + d)) :=
      Finset.inter_subset_right
    have hEq : (insert S.mult (Δ.image (fun d => S.mult + d))).card = nLeft S := by
      unfold nLeft
      rw [hPleft]
    rw [← hEq]
    exact Finset.card_le_card hBad_sub
  have hGood_card : Good.card = Dset.card - Bad.card := by
    rw [Finset.card_sdiff]
    have hInter : Bad ∩ Dset = Bad := Finset.inter_eq_left.mpr Finset.inter_subset_left
    rw [hInter]
  have halpha : S.alpha 3 = (S.Xlevel 3).card := by
    unfold NS.alpha
    simp [show 3 < S.q by omega]
  rw [halpha]
  have hGood_card' : Good.card = (Section5.sumExact Δ 2).card - Bad.card := by
    simpa [Dset] using hGood_card
  have h1 : (Section5.sumExact Δ 2).card - nLeft S ≤
      (Section5.sumExact Δ 2).card - Bad.card :=
    Nat.sub_le_sub_left hBad_card (Section5.sumExact Δ 2).card
  rw [← hGood_card'] at h1
  exact le_trans h1 hXcard

/-! ### Lower bound on the top-layer primitive count -/

/-- The interval of extra three-offset sums. -/
def HighA3 (S : NS) : Finset ℕ :=
  Finset.Icc (3 * HighT S) (2 * (S.mult - S.rho) + S.rho - 1)

/-- The finite set containing every offset sum that can occur below `c+m`. -/
def HighOffsets (S : NS) (Δ : Finset ℕ) : Finset ℕ :=
  HighOff Δ ∪ Section5.sumExact Δ 2 ∪ HighA3 S

lemma highTau_sub_half (τ : ℕ) : τ - τ / 2 = (τ + 1) / 2 := by omega

lemma highT_two_mul_ge (S : NS) : S.mult - S.rho ≤ 2 * HighT S := by
  unfold HighT
  have hmod := Nat.mod_two_eq_zero_or_one (S.mult - S.rho)
  rcases hmod with h | h <;> omega

lemma highT_three_mul (S : NS) : 3 * HighT S ≤ 2 * (S.mult - S.rho) + 1 := by
  unfold HighT
  have hmod := Nat.mod_two_eq_zero_or_one (S.mult - S.rho)
  rcases hmod with h | h <;> omega

lemma highA3_arith (τ ρ : ℕ) : 2 * τ + ρ - 3 * ((τ + 1) / 2) ≤ τ / 2 + ρ := by
  rcases Nat.mod_two_eq_zero_or_one τ with h | h
  · have h1 : (τ + 1) / 2 = τ / 2 := by omega
    have hτ2 : τ = 2 * (τ / 2) := by omega
    omega
  · have h1 : (τ + 1) / 2 = τ / 2 + 1 := by omega
    have hτ2 : τ = 2 * (τ / 2) + 1 := by omega
    omega

lemma highA3_card_le (S : NS) (hτ : 0 < S.mult - S.rho) :
    (HighA3 S).card ≤ (S.mult - S.rho) / 2 + S.rho := by
  classical
  unfold HighA3 HighT
  rw [Nat.card_Icc]
  have h := highA3_arith (S.mult - S.rho) S.rho
  have hpos : 1 ≤ 2 * (S.mult - S.rho) + S.rho := by omega
  rw [Nat.sub_add_cancel hpos]
  exact h

lemma sum2_highOff_mem {a b : ℕ} (ha : a ∈ HighOff Δ) (hb : b ∈ HighOff Δ) :
    a + b ∈ HighOff Δ ∪ Section5.sumExact Δ 2 := by
  simp only [HighOff, Finset.mem_insert] at ha hb
  rw [Finset.mem_union]
  rcases ha with rfl | haΔ
  · rcases hb with rfl | hbΔ
    · left; simp [HighOff]
    · left; simp [HighOff, hbΔ]
  · rcases hb with rfl | hbΔ
    · left; simp [HighOff, haΔ]
    · right
      exact sumExact_two_spec.mpr ⟨a, haΔ, b, hbΔ, rfl⟩

lemma sum_le2_highOff_or_sumExact {m0 : Multiset ℕ}
    (hm0 : ∀ a ∈ m0, a ∈ HighOff Δ) (hc : m0.card ≤ 2) :
    m0.sum ∈ HighOff Δ ∪ Section5.sumExact Δ 2 := by
  rw [Finset.mem_union]
  interval_cases h : m0.card
  · have hmempty : m0 = 0 := Multiset.card_eq_zero.mp h
    rw [hmempty]; simp [HighOff]
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h
    have ha : a ∈ HighOff Δ := hm0 a (by simp)
    simp only [Multiset.sum_singleton]
    exact Or.inl ha
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h
    have ha : a ∈ HighOff Δ := hm0 a (by simp)
    have hb : b ∈ HighOff Δ := hm0 b (by simp)
    rw [Multiset.sum_pair]
    exact Finset.mem_union.mp (sum2_highOff_mem ha hb)

lemma offsets_sum_mem_allowed
    (hmρ : S.rho < S.mult)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d)
    {k : ℕ} (hk : k ≤ 4) {offs : Multiset ℕ}
    (hoffs : ∀ a ∈ offs, a ∈ HighOff Δ) (hcard : offs.card = k)
    (hbound : offs.sum < (5 - k) * S.mult - S.rho) :
    offs.sum ∈ HighOffsets S Δ := by
  classical
  have hhighT : ∀ d ∈ Δ, HighT S ≤ d := fun d hd => highT_le_of_high hhigh hd
  have hm_eq : S.mult = (S.mult - S.rho) + S.rho := by omega
  let pos : Multiset ℕ := offs.filter (fun a => a ≠ 0)
  have hpos_mem : ∀ a ∈ pos, a ∈ Δ := by
    intro a ha
    have ham : a ∈ offs := (Multiset.mem_filter.mp ha).1
    have hne : a ≠ 0 := (Multiset.mem_filter.mp ha).2
    have hOff := hoffs a ham
    simp only [HighOff, Finset.mem_insert] at hOff
    rcases hOff with h | h
    · exact absurd h hne
    · exact h
  have hpos_sum : pos.sum = offs.sum := by
    have hf := Multiset.sum_filter_add_sum_filter_not (s := offs) (p := fun a => a ≠ 0)
    have hz : (Multiset.filter (fun a : ℕ => ¬ a ≠ 0) offs).sum = 0 := by
      apply Multiset.sum_eq_zero_iff.mpr
      intro a ha
      have := (Multiset.mem_filter.mp ha).2
      simpa using this
    rw [hz, add_zero] at hf
    exact hf
  have hpos_sum_ge : pos.card * HighT S ≤ offs.sum := by
    rw [← hpos_sum]
    exact multiset_sum_ge_card_mul (fun a ha => hhighT a (hpos_mem a ha))
  have hkcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hkcase with rfl | rfl | rfl | rfl | rfl
  · have hmempty : offs = 0 := Multiset.card_eq_zero.mp hcard
    rw [hmempty]
    simp [HighOffsets, HighOff]
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    have ha : a ∈ HighOff Δ := hoffs a (by simp)
    simp only [Multiset.sum_singleton]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
    have ha : a ∈ HighOff Δ := hoffs a (by simp)
    have hb : b ∈ HighOff Δ := hoffs b (by simp)
    rw [Multiset.sum_pair]
    exact Finset.mem_union_left _ (sum2_highOff_mem ha hb)
  · -- k = 3
    by_cases hpc : pos.card ≤ 2
    · have hpos_off : ∀ a ∈ pos, a ∈ HighOff Δ := by
        intro a ha
        have := hpos_mem a ha
        simp [HighOff, this]
      have hmem := sum_le2_highOff_or_sumExact hpos_off hpc
      rw [hpos_sum] at hmem
      exact Finset.mem_union_left _ hmem
    · have hpc3 : 3 ≤ pos.card := by omega
      have hge : 3 * HighT S ≤ offs.sum := by
        have hm := Nat.mul_le_mul_right (HighT S) hpc3
        omega
      have hbound' : offs.sum < 2 * (S.mult - S.rho) + S.rho := by
        have hrel : (5 - 3) * S.mult - S.rho =
            2 * (S.mult - S.rho) + S.rho := by omega
        rwa [hrel] at hbound
      have hhi : offs.sum ≤ 2 * (S.mult - S.rho) + S.rho - 1 := by omega
      exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hge, hhi⟩)
  · -- k = 4
    have hbound' : offs.sum < S.mult - S.rho := by
      have hrel : (5 - 4) * S.mult - S.rho = S.mult - S.rho := by omega
      rwa [hrel] at hbound
    have hpc_le : pos.card ≤ 1 := by
      by_contra hnot
      have hpc2 : 2 ≤ pos.card := by omega
      have hmul : 2 * HighT S ≤ pos.card * HighT S := Nat.mul_le_mul_right _ hpc2
      have hge := highT_two_mul_ge S
      omega
    have hpos_small : pos.sum ∈ HighOff Δ := by
      interval_cases h : pos.card
      · have h0 : pos = 0 := Multiset.card_eq_zero.mp h
        rw [h0]; simp [HighOff]
      · obtain ⟨a, hpos_eq⟩ := Multiset.card_eq_one.mp h
        have haD : a ∈ Δ := hpos_mem a (by rw [hpos_eq]; simp)
        rw [hpos_eq]
        simp [HighOff, haD]
    rw [← hpos_sum]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hpos_small)

lemma multiset_high_offsets (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (ms : Multiset ℕ) (hms : ∀ p ∈ ms, p ∈ S.Pleft) :
    ∃ offs : Multiset ℕ,
      (∀ a ∈ offs, a ∈ HighOff Δ) ∧
      offs.card = ms.card ∧
      ms.sum = ms.card * S.mult + offs.sum := by
  induction ms using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons p s ih =>
      have hpP : p ∈ S.Pleft := hms p (by simp)
      have hsP : ∀ q ∈ s, q ∈ S.Pleft := fun q hq => hms q (by simp [hq])
      obtain ⟨a, haOff, hp_eq⟩ : ∃ a ∈ HighOff Δ, p = S.mult + a := by
        rcases (mem_Pleft_iff_high hPleft).mp hpP with h | ⟨d, hd, h⟩
        · exact ⟨0, by simp [HighOff], by omega⟩
        · exact ⟨d, by simp [HighOff, hd], h⟩
      obtain ⟨offs, hoffs, hcard_eq, hs_eq⟩ := ih hsP
      refine ⟨a ::ₘ offs, ?_, ?_, ?_⟩
      · intro b hb
        rw [Multiset.mem_cons] at hb
        rcases hb with rfl | hb
        · exact haOff
        · exact hoffs b hb
      · rw [Multiset.card_cons, hcard_eq, Multiset.card_cons]
      · rw [Multiset.card_cons, Multiset.sum_cons, Multiset.sum_cons, hp_eq, hs_eq]
        ring

lemma generatedLeft_offset_decomp
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    {x : ℕ} (hx : TopLevel.GeneratedLeft S x) :
    ∃ (k : ℕ) (offs : Multiset ℕ),
      (∀ a ∈ offs, a ∈ HighOff Δ) ∧ offs.card = k ∧
      x = k * S.mult + offs.sum := by
  rcases hx with ⟨ms, hms, hsum⟩
  obtain ⟨offs, hoffs, hcard_eq, hdecomp⟩ := multiset_high_offsets (S := S) hPleft ms hms
  exact ⟨ms.card, offs, hoffs, hcard_eq, by rw [← hsum]; exact hdecomp⟩

lemma non_top_residue_offset_mem (hq4 : S.q = 4) (hmρ : S.rho < S.mult)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d)
    {r : Fin S.mult} (hr : r ∉ TopLevel.topResidues S) :
    ∃ t ∈ HighOffsets S Δ, t % S.mult = r.1 := by
  classical
  have hnot : ¬ TopLevel.tail S r < TopLevel.generatedDist S r := by
    intro h
    exact hr ((TopLevel.mem_topResidues).mpr h)
  have hdist_le : TopLevel.generatedDist S r ≤ TopLevel.tail S r := by omega
  have htail_lt : TopLevel.tail S r < S.conductor + S.mult := by
    unfold TopLevel.tail
    have hmod := Nat.mod_lt (r.1 + S.rho) S.mult_pos
    omega
  have hdist_lt : TopLevel.generatedDist S r < S.conductor + S.mult :=
    lt_of_le_of_lt hdist_le htail_lt
  have hex : ∃ x : ℕ, TopLevel.GeneratedLeft S x ∧ x % S.mult = r.1 := by
    by_contra hno
    have hdef : TopLevel.generatedDist S r = S.conductor + S.mult := by
      unfold TopLevel.generatedDist
      rw [dif_neg hno]
    omega
  have hspec := TopLevel.generatedDist_spec (S := S) (r := r) hex
  obtain ⟨k, offs, hoffs, hcard, hxeq⟩ :=
    generatedLeft_offset_decomp (S := S) (Δ := Δ) hPleft hspec.1
  have hτpos : 0 < S.mult - S.rho := by omega
  have hk_le : k ≤ 4 := by
    by_contra hgt
    have hk5 : 5 ≤ k := by omega
    have hkm : 5 * S.mult ≤ k * S.mult := Nat.mul_le_mul_right S.mult hk5
    have hx5 : S.mult * 5 - S.rho ≤ S.mult * 5 := by omega
    have hc : S.conductor = 4 * S.mult - S.rho := by
      have := S.conductor_eq_q_mul_sub_rho
      rw [hq4] at this
      exact this
    have hbound : S.conductor + S.mult = 5 * S.mult - S.rho := by omega
    omega
  have hkcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hbound_off : offs.sum < (5 - k) * S.mult - S.rho := by
    have hc : S.conductor = 4 * S.mult - S.rho := by
      have := S.conductor_eq_q_mul_sub_rho
      rw [hq4] at this
      exact this
    rcases hkcase with rfl | rfl | rfl | rfl | rfl <;> omega
  have hmem : offs.sum ∈ HighOffsets S Δ :=
    offsets_sum_mem_allowed hmρ hΔrange hhigh hk_le hoffs hcard hbound_off
  refine ⟨offs.sum, hmem, ?_⟩
  calc
    offs.sum % S.mult = (k * S.mult + offs.sum) % S.mult := by
      symm
      rw [Nat.mul_comm k S.mult, Nat.mul_add_mod]
    _ = TopLevel.generatedDist S r % S.mult := by rw [← hxeq]
    _ = r.1 := hspec.2

lemma p4_lower_high (hq4 : S.q = 4) (hmρ : S.rho < S.mult)
    (hΔcard : 1 ≤ Δ.card)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d) :
    HighT S - nLeft S - (Section5.sumExact Δ 2).card ≤ S.p S.q := by
  classical
  let Allowed := HighOffsets S Δ
  let Bad : Finset (Fin S.mult) := Finset.univ \ TopLevel.topResidues S
  have hBad_image : Bad.image Fin.val ⊆ Allowed.image (fun t => t % S.mult) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hrBad : r ∈ Bad := hr
    have hrnot : r ∉ TopLevel.topResidues S := (Finset.mem_sdiff.mp hr).2
    obtain ⟨t, htA, htmod⟩ :=
      non_top_residue_offset_mem hq4 hmρ hΔrange hPleft hhigh hrnot
    exact Finset.mem_image.mpr ⟨t, htA, htmod⟩
  have hBad_card_le : Bad.card ≤ Allowed.card := by
    have h1 : (Bad.image Fin.val).card = Bad.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    have h2 : (Bad.image Fin.val).card ≤ (Allowed.image (fun t => t % S.mult)).card :=
      Finset.card_le_card hBad_image
    have h3 : (Allowed.image (fun t => t % S.mult)).card ≤ Allowed.card :=
      Finset.card_image_le
    omega
  have hAllowed_card : Allowed.card ≤
      nLeft S + (Section5.sumExact Δ 2).card + ((S.mult - S.rho) / 2 + S.rho) := by
    change ((HighOff Δ ∪ Section5.sumExact Δ 2) ∪ HighA3 S).card ≤ _
    have hcard1 := Finset.card_union_le (HighOff Δ ∪ Section5.sumExact Δ 2) (HighA3 S)
    have hcard2 := Finset.card_union_le (HighOff Δ) (Section5.sumExact Δ 2)
    have hOff : (HighOff Δ).card = nLeft S := by
      rw [card_highOff (fun d hd => (hΔrange d hd).1)]
      unfold nLeft
      rw [hPleft, Finset.card_insert_of_notMem (not_mem_image_of_pos (fun d hd => (hΔrange d hd).1)),
        Finset.card_image_of_injective _ (fun a b h => by omega)]
    have hA3 := highA3_card_le S (by omega)
    omega
  -- compute Bad.card = m - p_q
  have hTop_card : (TopLevel.topResidues S).card = S.p S.q :=
    (TopLevel.cor_topcount S (by omega)).symm
  have hBad_card_eq : Bad.card = S.mult - S.p S.q := by
    have hsub : TopLevel.topResidues S ⊆ (Finset.univ : Finset (Fin S.mult)) :=
      Finset.subset_univ _
    rw [show Bad = (Finset.univ : Finset (Fin S.mult)) \ TopLevel.topResidues S from rfl]
    rw [Finset.card_sdiff]
    have hInter : TopLevel.topResidues S ∩
        (Finset.univ : Finset (Fin S.mult)) = TopLevel.topResidues S :=
      Finset.inter_eq_left.mpr hsub
    rw [hInter, Finset.card_univ]
    rw [Fintype.card_fin]
    omega
  have hNle := hBad_card_le.trans hAllowed_card
  -- arithmetic rearrangement
  have hm_eq : S.mult = (S.mult - S.rho) + S.rho := by omega
  have hTsub : HighT S = (S.mult - S.rho) - (S.mult - S.rho) / 2 := by
    unfold HighT
    exact (highTau_sub_half (S.mult - S.rho)).symm
  have hp_le_m : S.p S.q ≤ S.mult := by
    have hcardle : (TopLevel.topResidues S).card ≤ (Finset.univ : Finset (Fin S.mult)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hcardle
    omega
  rw [hBad_card_eq] at hNle
  rw [hTsub]
  set τ := S.mult - S.rho
  have hm_eq' : S.mult = τ + S.rho := by dsimp [τ]; omega
  omega

/-- The residual arithmetic inequality needed by the high-support argument.
It is stated only in terms of `n`, `D`, `T` and `c` (not `W`), and is the
one step where the printed paper proof has a sign/estimate gap. -/
def HighSupportArithmeticCheck (S : NS) (Δ : Finset ℕ) : Prop :=
  4 * S.mult - S.rho ≤
    max (nLeft S) (HighT S - (Section5.sumExact Δ 2).card) *
      (2 * nLeft S + 1 + (Section5.sumExact Δ 2).card)

/-- **Theorem `thm:Wneghigh`** in its proved structural form, conditional on
the explicit arithmetic check `HighSupportArithmeticCheck`. -/
theorem thm_Wneghigh (hq4 : S.q = 4) (hmρ : S.rho < S.mult)
    (hΔcard : 1 ≤ Δ.card)
    (hΔrange : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)))
    (hhigh : ∀ d ∈ Δ, S.mult - S.rho ≤ 2 * d)
    (hn : 8 ≤ nLeft S)
    (hcheck : HighSupportArithmeticCheck S Δ) : 0 ≤ S.W := by
  classical
  let n := nLeft S
  let D := (Section5.sumExact Δ 2).card
  let T := HighT S
  have hcone : IsLevelOneConcentrated S := ⟨Δ, hΔcard, hΔrange, hPleft⟩
  have hLm := levelOne_L_m_identities S (by omega) hcone
  have hα2 : S.alpha 2 = 0 := by
    have hX0 := Xlevel_two_empty (S := S) (Δ := Δ) hq4 hΔrange hPleft hhigh
    have hcard : (S.Xlevel 2).card = 0 := by rw [hX0]; simp
    unfold NS.alpha
    simp [show 2 < S.q by omega, hcard]
  have hC : Csum S = 2 * S.alpha 2 + S.alpha 3 := by
    unfold Csum
    rw [hq4]
    have hI : Finset.Icc 2 (4 - 1) = {2, 3} := by decide
    rw [hI]
    simp [Finset.sum_insert, Finset.sum_singleton]
  have hLlow : 2 * n + 1 + D ≤ S.L.card := by
    rw [hLm.1, hq4, hC, hα2]
    have ha3 := alpha3_lower_high hq4 hmρ hΔcard hΔrange hPleft hhigh
    change D - n ≤ S.alpha 3 at ha3
    omega
  have hp4 : T - n - D ≤ S.p S.q := by
    have hp := p4_lower_high (S := S) (Δ := Δ) hq4 hmρ hΔcard hΔrange hPleft hhigh
    simpa [T, n, D] using hp
  have hEeq : S.embeddingDim = n + S.p S.q := by
    unfold n nLeft
    exact S.embeddingDim_eq_Pleft_add_pq
  have hmaxE : max n (T - D) ≤ S.embeddingDim := by
    rw [hEeq]
    by_cases hle : n ≤ T - D
    · rw [max_eq_right hle]
      have hge : T - D ≤ n + S.p S.q := by omega
      exact hge
    · rw [max_eq_left (le_of_not_ge hle)]
      omega
  have hprodNat : max n (T - D) * (2 * n + 1 + D) ≤
      S.embeddingDim * S.L.card :=
    Nat.mul_le_mul hmaxE hLlow
  have hprodZ : ((max n (T - D) * (2 * n + 1 + D) : ℕ) : ℤ) ≤
      ((S.embeddingDim * S.L.card : ℕ) : ℤ) := by
    exact_mod_cast hprodNat
  have hchkNat : 4 * S.mult - S.rho ≤
      max n (T - D) * (2 * n + 1 + D) := by
    simpa [HighSupportArithmeticCheck, n, D, T] using hcheck
  have hchkZ : ((4 * S.mult - S.rho : ℕ) : ℤ) ≤
      ((max n (T - D) * (2 * n + 1 + D) : ℕ) : ℤ) := by
    exact_mod_cast hchkNat
  have hcon : S.conductor = 4 * S.mult - S.rho := by
    have hc := S.conductor_eq_q_mul_sub_rho
    rw [hq4] at hc
    exact hc
  have hWdef : S.W = (S.embeddingDim : ℤ) * (S.L.card : ℤ) -
      (S.conductor : ℤ) := rfl
  rw [hWdef, hcon]
  rw [Nat.cast_mul, Nat.cast_mul] at hprodZ
  have hle := le_trans hchkZ hprodZ
  have hcast : ((4 * S.mult - S.rho : ℕ) : ℤ) =
      4 * (S.mult : ℤ) - (S.rho : ℤ) := by
    rw [Nat.cast_sub (by omega : S.rho ≤ 4 * S.mult)]
    push_cast
    ring
  omega

end
end Paper15
end NumericalSemigroup

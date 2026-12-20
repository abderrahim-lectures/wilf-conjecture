import NumericalSemigroup.Depth5GenP1Ge2

/-!
# Depth-five low-rho fourfold cap

`f + g ≤ C(k+2,4) + s C(k+1,3) + max 0 (ρ-2)` under `2ρ ≤ m`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5

noncomputable section

variable {S : NS}

set_option maxHeartbeats 1500000 in
lemma p1ge2_C4_low_cap (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hlow : 2 * S.rho ≤ S.mult) :
    gbeta S S.Pleft 4 4 + gbeta S S.Pleft 5 4 ≤
      (S.p 1 + 2).choose 4 + S.p 2 * (S.p 1 + 1).choose 3 +
        max 0 (S.rho - 2) := by
  classical
  let X := (S.Plevel 1).erase S.mult
  let Y := S.Plevel 2
  let Z := S.Plevel 3
  let U := X ∪ Y ∪ Z
  let imgA := (X.sym 4).image (fun m : Sym ℕ 4 => Depth5Bands.symSum m)
  let imgB := ((X.sym 3) ×ˢ Y).image
    (fun q : Sym ℕ 3 × ℕ => Depth5Bands.symSum q.1 + q.2)
  let imgC := Finset.Ico (6 * S.mult - 2 * S.rho + 2) (6 * S.mult - S.rho)
  let Img := imgA ∪ imgB ∪ imgC
  have hUge : ∀ y ∈ U, S.mult + 1 ≤ y := by
    intro y hy
    exact union123_ge_succ (S := S) (by simpa [U, X, Y, Z] using hy)
  have hUX : ∀ y, y ∈ U → y ∉ Y → y ∉ Z → y ∈ X := by
    intro y hyU hyY hyZ
    rcases Finset.mem_union.mp hyU with hy12 | hy3
    · rcases Finset.mem_union.mp hy12 with hy1 | hy2
      · exact hy1
      · exact absurd hy2 hyY
    · exact absurd hy3 hyZ
  have hsub : gStratum S S.Pleft 4 4 ∪ gStratum S S.Pleft 5 4 ⊆ Img := by
    have key : ∀ j, (j = 4 ∨ j = 5) → ∀ x,
        x ∈ gStratum S S.Pleft j 4 → x ∈ Img := by
      intro j hj x hx
      rcases (mem_gStratum.mp hx) with ⟨hxa, hexact, -⟩
      have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
      have hap := Xlevel_isApery hxX
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by omega) hxX
      have hup := ((S.mem_Xlevel).1 hxX).2.2
      have hxlt : x < 6 * S.mult - S.rho := by
        have hmul : (j + 1) * S.mult ≤ 6 * S.mult :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
        intro h
        rcases hap.2 with hlt | hn
        · omega
        · exact hn h.2
      have hxer := sumExact_erase_mult (Pleft_subset_S S) hexact hnot
      rw [Pleft_erase_mult_eq_ge2 hq hp4] at hxer
      have hxU : x ∈ sumExact U 4 := by
        simpa [U, X, Y, Z] using hxer
      rw [Depth5Bands.sumExact_eq_image_symSum U 4] at hxU
      rcases Finset.mem_image.mp hxU with ⟨m, hm, hmsum⟩
      have hmU : ∀ y ∈ (m : Multiset ℕ), y ∈ U := Finset.mem_sym_iff.mp hm
      have hcardm : Multiset.card (m : Multiset ℕ) = 4 := m.2
      have hmsum' : (m : Multiset ℕ).sum = x := hmsum
      have noZ : ∀ y ∈ (m : Multiset ℕ), y ∉ Z := by
        intro y hy hyZ
        exfalso
        have hyge := hUge y (hmU y hy)
        have hyzlo := ((S.mem_Plevel).1 hyZ).2.1.1
        have hrest_ge : 3 * (S.mult + 1) ≤ ((m : Multiset ℕ).erase y).sum := by
          have := multiset_sum_ge_mul (m := (m : Multiset ℕ).erase y)
            (M := S.mult + 1)
            (fun z hz => hUge z (hmU z (Multiset.mem_of_mem_erase hz)))
          have hcard : Multiset.card ((m : Multiset ℕ).erase y) = 3 := by
            rw [Multiset.card_erase_of_mem hy, hcardm]
            rfl
          rwa [hcard] at this
        have hsum_eq : Depth5Bands.symSum m = y + ((m : Multiset ℕ).erase y).sum := by
          simp only [Depth5Bands.symSum]
          exact msum_eq_add_sum_erase hy
        have hxge6 : 6 * S.mult - S.rho ≤ x := by
          rw [← hmsum, hsum_eq]
          have hr := S.rho_lt_mult
          omega
        omega
      let mcast := (m : Multiset ℕ)
      let mY := mcast.filter (fun a => a ∈ Y)
      let mXf := mcast.filter (fun a => a ∉ Y)
      have hsplit : mY + mXf = mcast :=
        Multiset.filter_add_not (fun a => a ∈ Y) mcast
      have hcard_split : Multiset.card mY + Multiset.card mXf = 4 := by
        rw [← Multiset.card_add, hsplit]
        exact hcardm
      have hsum_split : mcast.sum = mY.sum + mXf.sum := by
        rw [← hsplit, Multiset.sum_add]
      have hmY_ge : ∀ y ∈ mY, 2 * S.mult - S.rho ≤ y := by
        intro y hy
        have hyY := (Multiset.mem_filter.mp hy).2
        exact ((S.mem_Plevel).1 hyY).2.1.1
      have hmX_ge : ∀ y ∈ mXf, S.mult + 1 ≤ y := by
        intro y hy
        have hyY : y ∉ Y := (Multiset.mem_filter.mp hy).2
        have hycast : y ∈ mcast := by
          rw [← hsplit]
          exact Multiset.mem_add.mpr (Or.inr hy)
        have hyU := hmU y hycast
        have hyX := hUX y hyU hyY (noZ y hycast)
        have hyU' : y ∈ U := by
          simp only [U]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hyX)))
        exact hUge y hyU'
      have hc_le4 : Multiset.card mY ≤ 4 := by omega
      have hcb : Multiset.card mY = 0 ∨ Multiset.card mY = 1 ∨
          Multiset.card mY = 2 ∨ Multiset.card mY = 3 ∨ Multiset.card mY = 4 := by omega
      rcases hcb with hc | hc | hc | hc | hc
      · -- c = 0: all elements in X
        have hmXall : ∀ y ∈ mcast, y ∈ X := by
          intro y hy
          have hyY : y ∉ Y := by
            intro hyY
            have : y ∈ mY := Multiset.mem_filter.mpr ⟨hy, hyY⟩
            have hzero : mY = 0 := Multiset.card_eq_zero.mp hc
            rw [hzero] at this
            simp at this
          exact hUX y (hmU y hy) hyY (noZ y hy)
        have hmsym : m ∈ X.sym 4 :=
          Finset.mem_sym_iff.mpr (fun y hy => hmXall y hy)
        have hxmem : x ∈ imgA := Finset.mem_image.mpr ⟨m, hmsym, hmsum⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hxmem)
      · -- c = 1: exactly one element of P_2
        obtain ⟨y, hy_eq⟩ := Multiset.card_eq_one.mp hc
        have hyY : y ∈ Y := by
          have : y ∈ mY := by rw [hy_eq]; simp
          exact (Multiset.mem_filter.mp this).2
        have hxcard : Multiset.card mXf = 3 := by omega
        let mXs : Sym ℕ 3 := ⟨mXf, hxcard⟩
        have hmXmem : ∀ z ∈ (mXs : Multiset ℕ), z ∈ X := by
          intro z hz
          have hz' : z ∈ mXf := hz
          have hzY : z ∉ Y := (Multiset.mem_filter.mp hz').2
          have hzcast : z ∈ mcast := by
            rw [← hsplit]
            exact Multiset.mem_add.mpr (Or.inr hz')
          exact hUX z (hmU z hzcast) hzY (noZ z hzcast)
        have hxsum : Depth5Bands.symSum mXs + y = x := by
          rw [← hmsum', hsum_split, hy_eq]
          simp [Depth5Bands.symSum, mXs]
          omega
        have hxmem : x ∈ imgB := by
          apply Finset.mem_image.mpr
          refine ⟨(mXs, y), ?_, hxsum⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_sym_iff.mpr hmXmem, hyY⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hxmem)
      · -- c = 2: values lie in the short interval
        have hxlow : 6 * S.mult - 2 * S.rho + 2 ≤ x := by
          have hYsum := multiset_sum_ge_mul (m := mY) (M := 2 * S.mult - S.rho) hmY_ge
          have hXsum := multiset_sum_ge_mul (m := mXf) (M := S.mult + 1) hmX_ge
          have hcx : Multiset.card mXf = 2 := by omega
          rw [hc] at hYsum
          rw [hcx] at hXsum
          have hxeq : x = mY.sum + mXf.sum := by
            rw [← hmsum', hsum_split]
          omega
        have hxmem : x ∈ imgC := Finset.mem_Ico.mpr ⟨hxlow, hxlt⟩
        exact Finset.mem_union_right _ hxmem
      · -- c = 3: impossible
        exfalso
        have hYsum := multiset_sum_ge_mul (m := mY) (M := 2 * S.mult - S.rho) hmY_ge
        have hXsum := multiset_sum_ge_mul (m := mXf) (M := S.mult + 1) hmX_ge
        have hcx : Multiset.card mXf = 1 := by omega
        rw [hc] at hYsum
        rw [hcx] at hXsum
        have hxeq : x = mY.sum + mXf.sum := by rw [← hmsum', hsum_split]
        omega
      · -- c = 4: impossible
        exfalso
        have hYsum := multiset_sum_ge_mul (m := mY) (M := 2 * S.mult - S.rho) hmY_ge
        have hXsum := multiset_sum_ge_mul (m := mXf) (M := S.mult + 1) hmX_ge
        have hcx : Multiset.card mXf = 0 := by omega
        rw [hc] at hYsum
        rw [hcx] at hXsum
        have hxeq : x = mY.sum + mXf.sum := by rw [← hmsum', hsum_split]
        omega
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact key 4 (Or.inl rfl) x hx
    · exact key 5 (Or.inr rfl) x hx
  have hdisj : Disjoint (gStratum S S.Pleft 4 4) (gStratum S S.Pleft 5 4) :=
    gStratum_disjoint_level (by norm_num : (4 : ℕ) ≠ 5)
  have hcard_union : (gStratum S S.Pleft 4 4 ∪ gStratum S S.Pleft 5 4).card =
      gbeta S S.Pleft 4 4 + gbeta S S.Pleft 5 4 := by
    rw [Finset.card_union_of_disjoint hdisj]
    rfl
  have hXcard : X.card = S.p 1 - 1 := by
    simpa [X] using Plevel1_erase_card S (by omega)
  have hYcard : Y.card = S.p 2 := rfl
  have hImgA : imgA.card ≤ (S.p 1 + 2).choose 4 := by
    have h1 : imgA.card ≤ (X.sym 4).card := Finset.card_image_le
    have h2 : (X.sym 4).card = (X.card + 4 - 1).choose 4 := Depth5Bands.card_sym X 4
    rw [h2, hXcard] at h1
    refine h1.trans_eq ?_
    congr 1
    have : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  have hImgB : imgB.card ≤ S.p 2 * (S.p 1 + 1).choose 3 := by
    have h1 : imgB.card ≤ ((X.sym 3) ×ˢ Y).card := Finset.card_image_le
    have h2 : ((X.sym 3) ×ˢ Y).card = (X.sym 3).card * Y.card := Finset.card_product _ _
    have h3 : (X.sym 3).card = (X.card + 3 - 1).choose 3 := Depth5Bands.card_sym X 3
    rw [h2, h3, hXcard, hYcard] at h1
    refine h1.trans_eq ?_
    have hchoose : (S.p 1 - 1 + 3 - 1).choose 3 = (S.p 1 + 1).choose 3 := by
      congr 1
      have : 1 ≤ S.p 1 := by
        have := mult_mem_Plevel_one (S := S)
        exact Finset.card_pos.mpr ⟨S.mult, this⟩
      omega
    rw [hchoose, Nat.mul_comm]
  have hImgC : imgC.card ≤ max 0 (S.rho - 2) := by
    have hcardIco : imgC.card = (6 * S.mult - S.rho) - (6 * S.mult - 2 * S.rho + 2) := by
      simp only [imgC]
      exact Nat.card_Ico _ _
    rw [hcardIco]
    by_cases hr2 : 2 ≤ S.rho
    · have hlen : (6 * S.mult - S.rho) - (6 * S.mult - 2 * S.rho + 2) =
          S.rho - 2 := by
        have hrm := S.rho_lt_mult
        have h1 : 2 * S.rho ≤ 6 * S.mult := by omega
        omega
      rw [hlen]
      exact le_max_right _ _
    · have hzero : (6 * S.mult - S.rho) - (6 * S.mult - 2 * S.rho + 2) = 0 := by
        have hrm := S.rho_lt_mult
        have : S.rho ≤ 1 := by omega
        omega
      rw [hzero]
      exact le_max_left _ _
  have hcardImg : Img.card ≤ imgA.card + imgB.card + imgC.card := by
    calc Img.card = ((imgA ∪ imgB) ∪ imgC).card := rfl
      _ ≤ (imgA ∪ imgB).card + imgC.card := Finset.card_union_le _ _
      _ ≤ (imgA.card + imgB.card) + imgC.card := by
          have := Finset.card_union_le imgA imgB
          omega
  have hmain := (Finset.card_le_card hsub).trans hcardImg
  calc gbeta S S.Pleft 4 4 + gbeta S S.Pleft 5 4
      = (gStratum S S.Pleft 4 4 ∪ gStratum S S.Pleft 5 4).card := hcard_union.symm
    _ ≤ imgA.card + imgB.card + imgC.card := hmain
    _ ≤ (S.p 1 + 2).choose 4 + S.p 2 * (S.p 1 + 1).choose 3 +
          max 0 (S.rho - 2) := by
        have := hImgA
        have := hImgB
        have := hImgC
        omega

end

end Depth5Gen
end NumericalSemigroup

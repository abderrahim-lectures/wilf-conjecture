import NumericalSemigroup.Paper32ValueDefs

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

theorem thm_critical_m (q : ℕ) (hq : 2 ≤ q) (lam : List ℕ)
    (hlam : ∀ a ∈ lam, 1 ≤ a ∧ a ≤ q - 1)
    (M : ℕ) (hM : 1 ≤ M) :
    (∀ z : ℕ,
      Bval q (lam.length + 1 + z) lam =
        min (Bval q (lam.length + 1 + lam.length * (lam.length + 1) / 2) lam)
          (Bval q (lam.length + 1) lam + z)) ∧
    (∀ m : ℕ, M ≤ m → lam.length + 1 ≤ m →
      Wbound q (max M (lam.length + 1 +
          (Bval q (lam.length + 1 + lam.length * (lam.length + 1) / 2) lam -
            Bval q (lam.length + 1) lam))) lam ≤ Wbound q m lam) ∧
    Wbound q (max M (lam.length + 1 +
        (Bval q (lam.length + 1 + lam.length * (lam.length + 1) / 2) lam -
          Bval q (lam.length + 1) lam))) lam =
      ((max M (lam.length + 1 +
          (Bval q (lam.length + 1 + lam.length * (lam.length + 1) / 2) lam -
            Bval q (lam.length + 1) lam)) : ℕ) : ℤ) * (lam.sum : ℤ) -
        (Bval q (lam.length + 1 + lam.length * (lam.length + 1) / 2) lam : ℤ) *
          ((q : ℤ) + (lam.sum : ℤ)) := by
  classical
  have hCap : TotalSourceBound lam := totalSourceBound_proved lam
  have hMC : ∀ z : ℕ, BipMinCut (srcCap lam) (tgtCapZ lam z) (bRel q lam) :=
    fun z => bipMinCut_proved (srcCap lam) (tgtCapZ lam z) (bRel q lam)
  let h := lam.length
  let P := h * (h + 1) / 2
  let B0 := Bval q (h + 1) lam
  let Binf := Bval q (h + 1 + P) lam
  let Z0 := Binf - B0
  let mstar := max M (h + 1 + Z0)
  change (∀ z : ℕ, Bval q (h + 1 + z) lam = min Binf (B0 + z)) ∧
    (∀ m : ℕ, M ≤ m → h + 1 ≤ m → Wbound q mstar lam ≤ Wbound q m lam) ∧
    Wbound q mstar lam =
      (mstar : ℤ) * (lam.sum : ℤ) - (Binf : ℤ) * ((q : ℤ) + (lam.sum : ℤ))
  have hBval : ∀ z : ℕ, Bval q (h + 1 + z) lam =
      bipMaxFlow (srcCap lam) (tgtCapZ lam z) (bRel q lam) := by
    intro z
    unfold Bval BipB
    have hz : h + 1 + z - 1 - lam.length = z := by omega
    rw [hz]
  have hB0eq : B0 = bipMaxFlow (srcCap lam) (tgtCapZ lam 0) (bRel q lam) := by
    change Bval q (h + 1 + 0) lam = _
    exact hBval 0
  have hBinfP : Binf = bipMaxFlow (srcCap lam) (tgtCapZ lam P) (bRel q lam) := by
    change Bval q (h + 1 + P) lam = _
    exact hBval P
  have hmono : ∀ z z' : ℕ, z ≤ z' →
      bipMaxFlow (srcCap lam) (tgtCapZ lam z) (bRel q lam) ≤
        bipMaxFlow (srcCap lam) (tgtCapZ lam z') (bRel q lam) := by
    intro z z' hzz
    apply bipMaxFlow_le_of_bound (srcCap lam) (tgtCapZ lam z) (bRel q lam)
    intro f hf
    have hf' : IsBipFlow (srcCap lam) (tgtCapZ lam z') (bRel q lam) f := by
      refine ⟨hf.1, hf.2.1, ?_⟩
      intro c
      have hc := hf.2.2 c
      have hle : tgtCapZ lam z c ≤ tgtCapZ lam z' c := by
        unfold tgtCapZ
        split_ifs with h0 <;> omega
      exact le_trans hc hle
    exact bipFlowValue_le_max (srcCap lam) (tgtCapZ lam z') (bRel q lam) hf'
  have hB0leBinf : B0 ≤ Binf := by
    have hmono0 := hmono 0 P (Nat.zero_le P)
    rw [hB0eq, hBinfP]
    exact hmono0
  have hZ0eq : B0 + Z0 = Binf := by omega
  let c0 : Tgt lam := ⟨0, by simp [Paper28.targetSet]⟩
  have hcutrel : ∀ (z : ℕ) (Y : Finset (Tgt lam)),
      bipCutVal (srcCap lam) (tgtCapZ lam z) (bRel q lam) Y =
        bipCutVal (srcCap lam) (tgtCapZ lam 0) (bRel q lam) Y +
          (if c0 ∈ Y then z else 0) := by
    intro z Y
    have hsum : ∑ c ∈ Y, tgtCapZ lam z c =
        (∑ c ∈ Y, tgtCapZ lam 0 c) + (if c0 ∈ Y then z else 0) := by
      have hpoint : ∀ c : Tgt lam,
          tgtCapZ lam z c = tgtCapZ lam 0 c + (if c = c0 then z else 0) := by
        intro c
        unfold tgtCapZ
        by_cases hc : c.1 = 0
        · have hce : c = c0 := Subtype.ext (by simpa [c0] using hc)
          subst hce
          simp [hc]
        · have hne : c ≠ c0 := by
            intro h
            rw [h] at hc
            exact hc rfl
          simp [hc, hne]
      calc
        ∑ c ∈ Y, tgtCapZ lam z c
            = ∑ c ∈ Y, (tgtCapZ lam 0 c + (if c = c0 then z else 0)) :=
              Finset.sum_congr rfl (fun c _ => hpoint c)
        _ = (∑ c ∈ Y, tgtCapZ lam 0 c) +
              ∑ c ∈ Y, (if c = c0 then z else 0) := Finset.sum_add_distrib
        _ = (∑ c ∈ Y, tgtCapZ lam 0 c) + (if c0 ∈ Y then z else 0) := by
              congr 1
              by_cases hmem : c0 ∈ Y
              · rw [if_pos hmem]
                rw [Finset.sum_eq_single c0]
                · simp
                · intro b _ hb; simp [hb]
                · intro hnot; exact absurd hmem hnot
              · rw [if_neg hmem]
                apply Finset.sum_eq_zero
                intro b hb
                have hne : b ≠ c0 := fun hbe => hmem (hbe ▸ hb)
                simp [hne]
    unfold bipCutVal
    rw [hsum]
    ring
  have hBinf_cut0 : ∀ (Y : Finset (Tgt lam)), c0 ∉ Y →
      Binf ≤ bipCutVal (srcCap lam) (tgtCapZ lam 0) (bRel q lam) Y := by
    intro Y hY
    have hle := bipMaxFlow_le_cut (srcCap lam) (tgtCapZ lam P) (bRel q lam) Y
    rw [← hBinfP] at hle
    rw [hcutrel P Y, if_neg hY, add_zero] at hle
    exact hle
  have hUpperInf : ∀ z : ℕ, Bval q (h + 1 + z) lam ≤ Binf := by
    intro z
    rw [hBval z, hBinfP]
    by_cases hz : z ≤ P
    · exact hmono z P hz
    · have hPz : P ≤ z := by omega
      apply bipMaxFlow_le_of_bound (srcCap lam) (tgtCapZ lam z) (bRel q lam)
      intro f hf
      have hfP : IsBipFlow (srcCap lam) (tgtCapZ lam P) (bRel q lam) f := by
        refine ⟨hf.1, hf.2.1, ?_⟩
        intro c
        by_cases hc : c = c0
        · subst hc
          have hcapP : tgtCapZ lam P c0 = P := by simp [tgtCapZ, c0]
          rw [hcapP]
          have hcol : ∑ p, f p c0 ≤ totalCapP (srcCap lam) :=
            zero_col_le_total (srcCap lam) (tgtCapZ lam z) (bRel q lam) hf c0
          have hcol' : ∑ p, f p c0 ≤ lam.length * (lam.length + 1) / 2 :=
            le_trans hcol hCap.le
          simpa [P, h] using hcol'
        · have hcne : c.1 ≠ 0 := by intro h0; exact hc (Subtype.ext h0)
          have heq : tgtCapZ lam z c = tgtCapZ lam P c := by
            unfold tgtCapZ; simp [hcne]
          rw [← heq]; exact hf.2.2 c
      exact bipFlowValue_le_max (srcCap lam) (tgtCapZ lam P) (bRel q lam) hfP
  have hUpperB0 : ∀ z : ℕ, Bval q (h + 1 + z) lam ≤ B0 + z := by
    intro z
    rw [hBval z, hB0eq]
    rcases bipMaxFlow_spec (srcCap lam) (tgtCapZ lam z) (bRel q lam) with ⟨f, hf, hval⟩
    let g : Src lam → Tgt lam → ℕ := fun p c => if c = c0 then 0 else f p c
    have hg : IsBipFlow (srcCap lam) (tgtCapZ lam 0) (bRel q lam) g := by
      refine ⟨?_, ?_, ?_⟩
      · intro p c hnot
        unfold g
        by_cases hc : c = c0
        · simp [hc]
        · simp [hc, hf.1 p c hnot]
      · intro p
        have hrow := hf.2.1 p
        have hle : ∑ c, g p c ≤ ∑ c, f p c := by
          apply Finset.sum_le_sum
          intro c _
          unfold g
          split_ifs <;> omega
        exact le_trans hle hrow
      · intro c
        by_cases hc : c = c0
        · rw [hc]
          have hzero : ∑ p, g p c0 = 0 := by
            apply Finset.sum_eq_zero; intro p _; simp [g]
          rw [hzero]
          have hcap0 : tgtCapZ lam 0 c0 = 0 := by simp [tgtCapZ, c0]
          rw [hcap0]
        · have hcne : c.1 ≠ 0 := by intro h0; exact hc (Subtype.ext h0)
          have hgval : ∑ p, g p c = ∑ p, f p c := by
            apply Finset.sum_congr rfl; intro p _; simp [g, hc]
          rw [hgval]
          have hfcol := hf.2.2 c
          have hcapSame : tgtCapZ lam z c = tgtCapZ lam 0 c := by
            unfold tgtCapZ; simp [hcne]
          rw [← hcapSame]; exact hfcol
    have hgval_le := bipFlowValue_le_max (srcCap lam) (tgtCapZ lam 0) (bRel q lam) hg
    have hdecomp : bipFlowValue f = bipFlowValue g + ∑ p, f p c0 := by
      unfold bipFlowValue
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      have hsplit : ∑ c, f p c = f p c0 + ∑ c, g p c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
        congr 1
        have hsub : ∑ c ∈ Finset.univ.erase c0, g p c = ∑ c, g p c := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx
          have hxc : x = c0 := by
            by_contra hne
            exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          rw [hxc]
          simp [g]
        rw [← hsub]
        apply Finset.sum_congr rfl
        intro c hc
        have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
        simp [g, hne]
      omega
    have hcol0 : ∑ p, f p c0 ≤ z := by
      have h := hf.2.2 c0
      have hcapz : tgtCapZ lam z c0 = z := by simp [tgtCapZ, c0]
      rwa [hcapz] at h
    omega
  have hLower : ∀ z : ℕ, min Binf (B0 + z) ≤ Bval q (h + 1 + z) lam := by
    intro z
    rw [hBval z]
    rcases (hMC z).exists_cut_eq with ⟨Yz, hYz⟩
    rw [← hYz]
    rw [hcutrel z Yz]
    by_cases hc0 : c0 ∈ Yz
    · rw [if_pos hc0]
      have h1 : B0 ≤ bipCutVal (srcCap lam) (tgtCapZ lam 0) (bRel q lam) Yz := by
        rw [hB0eq]
        exact bipMaxFlow_le_cut (srcCap lam) (tgtCapZ lam 0) (bRel q lam) Yz
      have h2 : min Binf (B0 + z) ≤ B0 + z := Nat.min_le_right _ _
      omega
    · rw [if_neg hc0, add_zero]
      have h1 := hBinf_cut0 Yz hc0
      have h2 : min Binf (B0 + z) ≤ Binf := Nat.min_le_left _ _
      omega
  have hBvalEq : ∀ z : ℕ, Bval q (h + 1 + z) lam = min Binf (B0 + z) := by
    intro z
    apply le_antisymm
    · exact le_min (hUpperInf z) (hUpperB0 z)
    · exact hLower z
  have hWz : ∀ z : ℕ, Wbound q (h + 1 + z) lam =
      ((h + 1 + z : ℕ) : ℤ) * (lam.sum : ℤ) -
        ((min Binf (B0 + z) : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ)) := by
    intro z
    unfold Wbound
    rw [hBvalEq z]
  have hWle : ∀ z : ℕ, z ≤ Z0 →
      Wbound q (h + 1 + Z0) lam ≤ Wbound q (h + 1 + z) lam := by
    intro z hz
    rw [hWz Z0, hWz z]
    have hminz : min Binf (B0 + z) = B0 + z := by
      have h1 : B0 + z ≤ B0 + Z0 := Nat.add_le_add_left hz B0
      have h2 : B0 + z ≤ Binf := by omega
      exact Nat.min_eq_right h2
    have hminZ : min Binf (B0 + Z0) = Binf := by
      rw [← hZ0eq, Nat.min_self]
    rw [hminz, hminZ]
    have hqZ : (0:ℤ) ≤ (q:ℤ) := by exact_mod_cast Nat.zero_le q
    have hzZ : (z:ℤ) ≤ (Z0:ℤ) := by exact_mod_cast hz
    have hZ0cast : (B0:ℤ) + (Z0:ℤ) = (Binf:ℤ) := by exact_mod_cast hZ0eq
    have hdiff : (((h + 1 + z : ℕ) : ℤ) * (lam.sum : ℤ) -
        ((B0 + z : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ))) -
        (((h + 1 + Z0 : ℕ) : ℤ) * (lam.sum : ℤ) -
        ((Binf : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ))) =
        ((Z0 : ℤ) - (z : ℤ)) * (q : ℤ) := by
      push_cast
      rw [← hZ0cast]
      ring
    have hnonneg : (0:ℤ) ≤ ((Z0 : ℤ) - (z : ℤ)) * (q : ℤ) :=
      mul_nonneg (by omega) hqZ
    linarith [hdiff, hnonneg]
  have hWge : ∀ z : ℕ, Z0 ≤ z →
      Wbound q (h + 1 + Z0) lam ≤ Wbound q (h + 1 + z) lam := by
    intro z hz
    rw [hWz Z0, hWz z]
    have hminz : min Binf (B0 + z) = Binf := by
      have hle : Binf ≤ B0 + z := by omega
      exact Nat.min_eq_left hle
    have hminZ : min Binf (B0 + Z0) = Binf := by
      rw [← hZ0eq, Nat.min_self]
    rw [hminz, hminZ]
    have hzZ : (Z0:ℤ) ≤ (z:ℤ) := by exact_mod_cast hz
    have hΔ : (0:ℤ) ≤ (lam.sum : ℤ) := by exact_mod_cast Nat.zero_le _
    have hdiff : (((h + 1 + z : ℕ) : ℤ) * (lam.sum : ℤ) -
        ((Binf : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ))) -
        (((h + 1 + Z0 : ℕ) : ℤ) * (lam.sum : ℤ) -
        ((Binf : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ))) =
        ((z : ℤ) - (Z0 : ℤ)) * (lam.sum : ℤ) := by
      push_cast
      ring
    have hnonneg : (0:ℤ) ≤ ((z : ℤ) - (Z0 : ℤ)) * (lam.sum : ℤ) :=
      mul_nonneg (by omega) hΔ
    linarith [hdiff, hnonneg]
  have hmstar_ge : h + 1 ≤ mstar := by
    unfold mstar
    omega
  let zs := mstar - (h + 1)
  have hmstar_eq : mstar = h + 1 + zs := by omega
  have hzs_ge : Z0 ≤ zs := by
    unfold zs mstar
    by_cases hcase : M ≤ h + 1 + Z0
    · rw [max_eq_right hcase]; omega
    · have hgt : h + 1 + Z0 < M := by omega
      rw [max_eq_left (Nat.le_of_lt hgt)]
      omega
  have hmin_bound : ∀ m : ℕ, M ≤ m → h + 1 ≤ m →
      Wbound q mstar lam ≤ Wbound q m lam := by
    intro m hmM hmh
    let z := m - (h + 1)
    have hm_eq : m = h + 1 + z := by omega
    rw [hmstar_eq, hm_eq]
    by_cases hcase : M ≤ h + 1 + Z0
    · have hzs : zs = Z0 := by
        unfold zs
        rw [show mstar = h + 1 + Z0 from max_eq_right hcase]
        omega
      rw [hzs]
      by_cases hzle : z ≤ Z0
      · exact hWle z hzle
      · exact hWge z (by omega)
    · have hgt : h + 1 + Z0 < M := by omega
      have hMstar : mstar = M := max_eq_left (Nat.le_of_lt hgt)
      have hzs_eq : zs = M - (h + 1) := by
        unfold zs; rw [hMstar]
      rw [hzs_eq]
      have hz_ge : Z0 ≤ z := by omega
      have hzs_ge' : Z0 ≤ M - (h + 1) := by omega
      have hmin1 : min Binf (B0 + (M - (h + 1))) = Binf := by
        have hle : Binf ≤ B0 + (M - (h + 1)) := by omega
        exact Nat.min_eq_left hle
      have hmin2 : min Binf (B0 + z) = Binf := by
        have hle : Binf ≤ B0 + z := by omega
        exact Nat.min_eq_left hle
      rw [hWz (M - (h + 1)), hWz z, hmin1, hmin2]
      have hcast : ((M - (h + 1) : ℕ) : ℤ) ≤ (z : ℤ) := by
        exact_mod_cast (by omega : M - (h + 1) ≤ z)
      have hΔ : (0:ℤ) ≤ (lam.sum : ℤ) := by exact_mod_cast Nat.zero_le _
      have hdiff : (((h + 1 + z : ℕ) : ℤ) * (lam.sum : ℤ) -
          ((Binf : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ))) -
          (((h + 1 + (M - (h + 1)) : ℕ) : ℤ) * (lam.sum : ℤ) -
          ((Binf : ℕ) : ℤ) * ((q : ℤ) + (lam.sum : ℤ))) =
          ((z : ℤ) - ((M - (h + 1) : ℕ) : ℤ)) * (lam.sum : ℤ) := by
        push_cast
        ring
      have hnonneg : (0:ℤ) ≤
          ((z : ℤ) - ((M - (h + 1) : ℕ) : ℤ)) * (lam.sum : ℤ) :=
        mul_nonneg (by omega) hΔ
      linarith [hdiff, hnonneg]
  have hBval_star : Bval q mstar lam = Binf := by
    rw [hmstar_eq]
    have hmin_binf : min Binf (B0 + zs) = Binf := by
      have hle : Binf ≤ B0 + zs := by omega
      exact Nat.min_eq_left hle
    rw [hBvalEq zs, hmin_binf]
  refine ⟨hBvalEq, hmin_bound, ?_⟩
  unfold Wbound
  rw [hBval_star]

end Paper32
end NumericalSemigroup

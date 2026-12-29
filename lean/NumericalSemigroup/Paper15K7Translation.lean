import NumericalSemigroup.Paper15AdditiveBounds
/-!
# Paper 15: additive exclusions for the four exceptional K7 signatures

The additive half of `thm:k7trans` is independent of the numerical-semigroup
construction: no 7-element integer set can have one of the four displayed
translation signatures.  The finite realization of the other 78 signatures
is not assumed here.
-/

namespace Paper15.Concentrated

/-- The additive data needed for the translation signature formulas. -/
structure TranslationSignature where
  X : Finset ℤ
  zeta : ℤ
  delta : ℤ

namespace TranslationSignature

/-- `α₂ = |2X ∩ (-∞,ζ)|`. -/
def alpha2 (s : TranslationSignature) : ℕ :=
  ((twoX s.X).filter (fun u => u < s.zeta)).card

/-- `α₃ = |2X| - α₂ - 1_{δ∈2X}`. -/
def alpha3 (s : TranslationSignature) : ℕ :=
  (twoX s.X).card - s.alpha2 - (if s.delta ∈ twoX s.X then 1 else 0)

/-- `α₄ = |3X| - |(X+δ)∩3X|`. -/
def alpha4 (s : TranslationSignature) : ℕ := (residual s.X s.delta).card

/-- The partition identity for the three contributions to `2X`, under the
translation-family condition `ζ ≤ δ`. -/
lemma alpha_identity (s : TranslationSignature) (hzδ : s.zeta ≤ s.delta) :
    s.alpha2 + s.alpha3 + (if s.delta ∈ twoX s.X then 1 else 0) = (twoX s.X).card := by
  classical
  have hfilter := Finset.card_filter_add_card_filter_not
    (s := twoX s.X) (p := fun u => u < s.zeta)
  by_cases hδ : s.delta ∈ twoX s.X
  · have hδnot : s.delta ∉ (twoX s.X).filter (fun u => u < s.zeta) := by
      simp only [Finset.mem_filter]
      exact fun h => (not_lt_of_ge hzδ h.2)
    have hsub : insert s.delta ((twoX s.X).filter (fun u => u < s.zeta)) ⊆
        twoX s.X := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hδ
      · exact (Finset.mem_filter.mp hu).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hδnot] at hcard
    simp only [alpha2, alpha3, hδ, ite_true]
    omega
  · simp only [alpha2, alpha3, hδ, ite_false]
    omega

lemma pair_card_le_choose (s : TranslationSignature) {K : ℕ} (hK : s.X.card = K) :
    (twoX s.X).card ≤ Nat.choose (K + 1) 2 := by
  have h := Finset.card_image_le (s := s.X.sym2) (f := pairSumG)
  rw [Finset.card_sym2, hK] at h
  exact h

lemma alpha4_le_threeX (s : TranslationSignature) : s.alpha4 ≤ (threeX s.X).card := by
  exact Finset.card_le_card (Finset.sdiff_subset)

end TranslationSignature

open TranslationSignature

/-- No 7-element integer set has either `(2,27,76)` or `(2,27,77)` as its
translation signature. -/
theorem k7trans_excludes_high_pair (s : TranslationSignature)
    (hK : s.X.card = 7) (hzδ : s.zeta ≤ s.delta) :
    ¬ ((s.alpha2 = 2 ∧ s.alpha3 = 27 ∧ s.alpha4 = 76) ∨
      (s.alpha2 = 2 ∧ s.alpha3 = 27 ∧ s.alpha4 = 77)) := by
  have hid := s.alpha_identity hzδ
  have hle := s.pair_card_le_choose hK
  have hc : Nat.choose 8 2 = 28 := by decide
  rw [hc] at hle
  rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩) <;>
    simp only [h2, h3] at hid <;> omega

/-- The other two exceptional signatures, `(0,26,71)` and `(1,25,71)`, are
excluded by the two additive bounds. -/
theorem k7trans_excludes_low_pair_aux (hcheck : AddBoundsFiniteCheck)
    (s : TranslationSignature) (hK : s.X.card = 7) (hzδ : s.zeta ≤ s.delta) :
    s.alpha2 + s.alpha3 = 26 → s.alpha4 = 71 → False := by
  have hid := s.alpha_identity hzδ
  have hle := s.pair_card_le_choose hK
  have hc : Nat.choose 8 2 = 28 := by decide
  rw [hc] at hle
  have hb := prop_addbounds_int hcheck s.X hK (by norm_num)
  intro hsum ha4
  change (residual s.X s.delta).card = 71 at ha4
  have hind_le : (if s.delta ∈ twoX s.X then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  by_cases h26 : (twoX s.X).card ≤ 26
  · have hfirst := hb.1 (by norm_num [Nat.choose]; exact h26)
    have hle4 := s.alpha4_le_threeX
    change (residual s.X s.delta).card ≤ (threeX s.X).card at hle4
    norm_num [Nat.choose] at hfirst
    omega
  · have h27or28 : (twoX s.X).card = 27 ∨ (twoX s.X).card = 28 := by omega
    rcases h27or28 with h27 | h28
    · have hind : (if s.delta ∈ twoX s.X then 1 else 0) = 1 := by
        rw [h27] at hid
        omega
      have hsecond := hb.2 (by norm_num [Nat.choose]; exact h27.le) s.delta (by
        by_cases hδ : s.delta ∈ twoX s.X
        · exact hδ
        · simp [hδ] at hind)
      norm_num [Nat.choose] at hsecond
      omega
    · rw [h28] at hid
      have hs := hsum
      omega

/-- The other two exceptional signatures, `(0,26,71)` and `(1,25,71)`, are
excluded by the two additive bounds. -/
theorem k7trans_excludes_low_pair (hcheck : AddBoundsFiniteCheck)
    (s : TranslationSignature) (hK : s.X.card = 7) (hzδ : s.zeta ≤ s.delta) :
    ¬ ((s.alpha2 = 0 ∧ s.alpha3 = 26 ∧ s.alpha4 = 71) ∨
      (s.alpha2 = 1 ∧ s.alpha3 = 25 ∧ s.alpha4 = 71)) := by
  rintro (⟨h02, h03, h04⟩ | ⟨h12, h13, h14⟩)
  · exact k7trans_excludes_low_pair_aux hcheck s hK hzδ (by omega) (by omega)
  · exact k7trans_excludes_low_pair_aux hcheck s hK hzδ (by omega) (by omega)

/-- Combined additive exclusion of all four exceptional K7 signatures. -/
theorem thm_k7trans_four_excluded (hcheck : AddBoundsFiniteCheck)
    (s : TranslationSignature) (hK : s.X.card = 7) (hzδ : s.zeta ≤ s.delta) :
    ¬ ((s.alpha2 = 0 ∧ s.alpha3 = 26 ∧ s.alpha4 = 71) ∨
      (s.alpha2 = 1 ∧ s.alpha3 = 25 ∧ s.alpha4 = 71) ∨
      (s.alpha2 = 2 ∧ s.alpha3 = 27 ∧ s.alpha4 = 76) ∨
      (s.alpha2 = 2 ∧ s.alpha3 = 27 ∧ s.alpha4 = 77)) := by
  have hhigh := k7trans_excludes_high_pair s hK hzδ
  have hlow := k7trans_excludes_low_pair hcheck s hK hzδ
  tauto

end Paper15.Concentrated

#print axioms Paper15.Concentrated.k7trans_excludes_high_pair
#print axioms Paper15.Concentrated.k7trans_excludes_low_pair
#print axioms Paper15.Concentrated.thm_k7trans_four_excluded

import NumericalSemigroup.Paper32FamiliesAux

namespace NumericalSemigroup
namespace Paper32Families

open Classical

set_option linter.unusedVariables false

/-! ## `thm:pseudo-symmetric` -/

theorem thm_pseudo_symmetric (S : NS) (hρ : S.rho = 0)
    (hps : IsPseudoSymmetric S) :
    S.mult - 3 ≤ vm S ∧
      3 ≤ S.embeddingDim ∧
      margin S ≥ (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 1) - 2 * (S.mult : ℤ) ∧
      (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 1) - 2 * (S.mult : ℤ) ≥
        (S.mult : ℤ) - 3 ∧
      0 ≤ (S.mult : ℤ) - 3 := by
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  -- parity: m and q are odd
  have hc : S.conductor = S.q * S.mult := special_conductor S hρ
  have hF1 : S.frob + 1 = S.q * S.mult := by
    simpa [NS.conductor] using hc
  obtain ⟨t, ht⟩ := hps.1
  have hprododd : Odd (S.q * S.mult) := ⟨t, by omega⟩
  have hodd := Nat.odd_mul.mp hprododd
  have hq_odd : Odd S.q := hodd.1
  have hm_odd : Odd S.mult := hodd.2
  have hm_odd' := hm_odd
  obtain ⟨tm, htm⟩ := hm_odd'
  have hm3 : 3 ≤ S.mult := by omega
  -- pseudo-symmetry criterion
  have hcond := (lem_pseudo_criterion S hρ hm_odd hq_odd).1 hps
  have hpair := hcond.1
  have hr0kw := hcond.2
  let r0 := (S.mult - 1) / 2
  have hm1_eq : S.mult - 1 = r0 + r0 := by
    dsimp [r0]; omega
  have hr0_ge1 : 1 ≤ r0 := by dsimp [r0]; omega
  have hr0_le : r0 ≤ S.mult - 2 := by dsimp [r0]; omega
  -- matching of all complementary pairs except the middle one
  let I : Finset ℕ := (Finset.Icc 1 (S.mult - 2)).erase r0
  have hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ S.mult - 2 := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_Icc] at hi
    exact hi.2
  have hI_ne : ∀ i ∈ I, i ≠ r0 := by
    intro i hi
    rw [Finset.mem_erase] at hi
    exact hi.1
  have hcondI : ∀ i ∈ I, kw S i + kw S (S.mult - 1 - i) = S.q := by
    intro i hi
    have hb := hI i hi
    exact hpair i hb.1 hb.2 (hI_ne i hi)
  have hclosed : ∀ i ∈ I, S.mult - 1 - i ∈ I := by
    intro i hi
    have hb := hI i hi
    have hne := hI_ne i hi
    rw [Finset.mem_erase, Finset.mem_Icc]
    constructor
    · intro heq
      apply hne
      omega
    · omega
  have hhI : ∀ i ∈ I, i ≤ S.mult - 1 := by
    intro i hi; have := (hI i hi).2; omega
  have hMatch := isMatch_pairOf_image hρ hI hcondI
  have hle := le_matchNum hMatch
  have hcardIcc : (Finset.Icc 1 (S.mult - 2)).card = S.mult - 2 := by
    rw [Nat.card_Icc]
    omega
  have hr0mem : r0 ∈ Finset.Icc 1 (S.mult - 2) := by
    rw [Finset.mem_Icc]; exact ⟨hr0_ge1, hr0_le⟩
  have hcardI : I.card = S.mult - 3 := by
    dsimp [I]
    rw [Finset.card_erase_of_mem hr0mem, hcardIcc]
    omega
  have hcov : covIdx (I.image (pairOf S.mult)) = S.mult - 3 := by
    unfold covIdx
    rw [biUnion_ep_image_pairOf, biUnion_ep_pairOf_eq hhI hclosed, hcardI]
  have hvm_ge : S.mult - 3 ≤ vm S := by
    rw [hcov] at hle
    have hK : S.mult - 3 ≤ Kvm S := by simpa [Kvm] using hle
    rwa [Kvm_eq_vm S] at hK
  -- every pseudo-symmetric semigroup is not symmetric
  have hnot_sym : ¬ IsSymmetric S := by
    intro hsym
    have hhalf : S.frob - S.frob / 2 = S.frob / 2 := by
      have hFt : S.frob = 2 * t := by omega
      have hdiv : S.frob / 2 = t := by
        rw [hFt]
        exact Nat.mul_div_cancel_left t (by decide)
      rw [hdiv]
      omega
    have hiff := hsym (S.frob / 2) (Nat.div_le_self S.frob 2)
    rw [hhalf] at hiff
    by_cases hx : S.frob / 2 ∈ S
    · exact (hiff.mp hx) hx
    · exact hx (hiff.mpr hx)
  -- e >= 3
  have he_ge3 : 3 ≤ S.embeddingDim := by
    by_contra hlt
    have he2 : 2 ≤ S.embeddingDim := Paper31.two_le_embeddingDim S
    have he_eq2 : S.embeddingDim = 2 := by omega
    exact hnot_sym (isSymmetric_of_embeddingDim_two_special S hρ he_eq2)
  -- margin estimate
  have hcardX : (XcapD S).card = S.mult - S.embeddingDim := by
    have h := mult_eq_embeddingDim_add_card_XcapD S
    omega
  have he_le_m : S.embeddingDim ≤ S.mult := by
    have h := mult_eq_embeddingDim_add_card_XcapD S
    omega
  have hcardz : ((XcapD S).card : ℤ) = (S.mult : ℤ) - (S.embeddingDim : ℤ) := by
    rw [hcardX, Nat.cast_sub he_le_m]
  have hm3z : ((S.mult - 3 : ℕ) : ℤ) = (S.mult : ℤ) - 3 := by
    rw [Nat.cast_sub hm3]
    norm_num
  have hvmz : (S.mult : ℤ) - 3 ≤ (vm S : ℤ) := by
    have hcast : ((S.mult - 3 : ℕ) : ℤ) ≤ (vm S : ℤ) := by
      exact_mod_cast hvm_ge
    rwa [hm3z] at hcast
  have hprod : (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 3) ≤
      (S.embeddingDim : ℤ) * (vm S : ℤ) :=
    mul_le_mul_of_nonneg_left hvmz (by exact_mod_cast Nat.zero_le S.embeddingDim)
  have hmargin_ge : margin S ≥
      (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 1) - 2 * (S.mult : ℤ) := by
    unfold margin
    rw [hcardz]
    have hlin : (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 3) -
        2 * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) =
        (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 1) - 2 * (S.mult : ℤ) := by ring
    linarith
  have hchain : (S.embeddingDim : ℤ) * ((S.mult : ℤ) - 1) - 2 * (S.mult : ℤ) ≥
      (S.mult : ℤ) - 3 := by
    have hm1 : (0 : ℤ) ≤ (S.mult : ℤ) - 1 := by omega
    have hez : (3 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he_ge3
    have := mul_le_mul_of_nonneg_right hez hm1
    linarith
  have hnonneg : (0 : ℤ) ≤ (S.mult : ℤ) - 3 := by omega
  exact ⟨hvm_ge, he_ge3, hmargin_ge, hchain, hnonneg⟩

end Paper32Families
end NumericalSemigroup

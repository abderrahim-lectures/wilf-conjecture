import NumericalSemigroup.Paper32FamiliesSmall

/-!
# Paper 32 families: main theorems

`thm:symmetric`, `thm:pseudo-symmetric`, `thm:two-generated` and `thm:q2`.
-/

namespace NumericalSemigroup
namespace Paper32Families

open Classical

set_option linter.unusedVariables false

/-! ## Canonical pairs `{i, m-1-i}` -/

/-- The canonically oriented pair `{i, m-1-i}`. -/
def pairOf (m i : ℕ) : ℕ × ℕ :=
  if i ≤ m - 1 - i then (i, m - 1 - i) else (m - 1 - i, i)

lemma pairOf_fst_or (m i : ℕ) :
    (pairOf m i).1 = i ∨ (pairOf m i).1 = m - 1 - i := by
  unfold pairOf
  split_ifs <;> simp

lemma pairOf_snd_or (m i : ℕ) :
    (pairOf m i).2 = i ∨ (pairOf m i).2 = m - 1 - i := by
  unfold pairOf
  split_ifs <;> simp

lemma mem_ep_pairOf_iff {m i x : ℕ} (hi : i ≤ m - 1) :
    x ∈ ep (pairOf m i) ↔ x = i ∨ x = m - 1 - i := by
  have hcomp : m - 1 - (m - 1 - i) = i := by omega
  unfold pairOf ep
  split_ifs with h
  · simp [hcomp, or_comm]
  · simp [hcomp, or_comm]

lemma pairOf_le (m i : ℕ) : (pairOf m i).1 ≤ (pairOf m i).2 := by
  unfold pairOf
  split_ifs with h <;> omega

lemma pairOf_sum {m i : ℕ} (hi : i ≤ m - 1) :
    (pairOf m i).1 + (pairOf m i).2 = m - 1 := by
  unfold pairOf
  split_ifs <;> omega

lemma pairOf_complement {m i : ℕ} (hi : i ≤ m - 1) :
    pairOf m (m - 1 - i) = pairOf m i := by
  have hcomp : m - 1 - (m - 1 - i) = i := by omega
  by_cases h : i ≤ m - 1 - i
  · by_cases heq : m - 1 - i = i
    · unfold pairOf
      rw [hcomp]
      rw [if_pos h]
      rw [if_pos (by omega : m - 1 - i ≤ i)]
      rw [heq]
    · have hnot : ¬ m - 1 - i ≤ i := by omega
      unfold pairOf
      rw [hcomp]
      rw [if_pos h]
      rw [if_neg hnot]
  · have hgt : m - 1 - i ≤ i := by omega
    unfold pairOf
    rw [hcomp]
    rw [if_neg h]
    rw [if_pos hgt]

lemma pairOf_eq_of_shared {m i j x : ℕ} (hi : i ≤ m - 1) (hj : j ≤ m - 1)
    (hx1 : x ∈ ep (pairOf m i)) (hx2 : x ∈ ep (pairOf m j)) :
    pairOf m i = pairOf m j := by
  have h1 := (mem_ep_pairOf_iff hi).1 hx1
  have h2 := (mem_ep_pairOf_iff hj).1 hx2
  rcases h1 with h1 | h1
  · rw [h1] at h2
    rcases h2 with h2 | h2
    · rw [h2]
    · have hj_eq : j = m - 1 - i := by omega
      rw [hj_eq]
      exact (pairOf_complement hi).symm
  · rw [h1] at h2
    rcases h2 with h2 | h2
    · have hj_eq : j = m - 1 - i := by omega
      rw [hj_eq]
      exact (pairOf_complement hi).symm
    · have hij : i = j := by omega
      rw [hij]

/-! ## The canonical matching of complementary pairs -/

lemma pairOf_kw_sum {S : NS} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ S.mult - 2)
    (h : kw S i + kw S (S.mult - 1 - i) = S.q) :
    kw S (pairOf S.mult i).1 + kw S (pairOf S.mult i).2 = S.q := by
  rcases pairOf_fst_or S.mult i with h1 | h1 <;>
  rcases pairOf_snd_or S.mult i with h2 | h2
  · rw [h1, h2]
    have he : S.mult - 1 - i = i := by
      -- follows from? no! not necessarily; this case only occurs when i is not? 
      -- p.1=i and p.2=i means pairOf has equal components, hence i = m-1-i by pairOf_sum
      have hsum := pairOf_sum (m := S.mult) (i := i) (by omega)
      rw [h1, h2] at hsum
      omega
    rw [he] at h
    exact h
  · rw [h1, h2]; exact h
  · rw [h1, h2, Nat.add_comm]; exact h
  · rw [h1, h2]
    have hsum := pairOf_sum (m := S.mult) (i := i) (by omega)
    rw [h1, h2] at hsum
    have he : S.mult - 1 - i = i := by omega
    rw [he] at h ⊢
    exact h

lemma pairOf_mem_KEdges {S : NS} (hρ : S.rho = 0) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ S.mult - 2)
    (h : kw S i + kw S (S.mult - 1 - i) = S.q) :
    pairOf S.mult i ∈ KEdges S := by
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have him : i ≤ S.mult - 1 := by omega
  set p := pairOf S.mult i with hpdef
  have hsum : p.1 + p.2 = S.mult - 1 := pairOf_sum him
  have hle : p.1 ≤ p.2 := pairOf_le S.mult i
  have h1le : p.1 = i ∨ p.1 = S.mult - 1 - i := pairOf_fst_or _ _
  have h2le : p.2 = i ∨ p.2 = S.mult - 1 - i := pairOf_snd_or _ _
  have hp1 : 1 ≤ p.1 := by
    rcases h1le with h1 | h1 <;> omega
  have hp2m : p.2 < S.mult := by omega
  have hnotzero : (p.1 + p.2) % S.mult ≠ 0 := by
    rw [hsum]
    have : S.mult - 1 < S.mult := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  have hcarry : ¬ S.mult ≤ p.1 + p.2 := by omega
  have hlast : kw S (S.mult - 1) = S.q := kw_last_eq_q_of_special S hρ
  have hkwsum : kw S p.1 + kw S p.2 = S.q := by
    rcases h1le with h1 | h1 <;> rcases h2le with h2 | h2
    · rw [h1, h2]
      have he : S.mult - 1 - i = i := by omega
      rw [he] at h
      exact h
    · rw [h1, h2]; exact h
    · rw [h1, h2, Nat.add_comm]; exact h
    · rw [h1, h2]
      have he : S.mult - 1 - i = i := by omega
      rw [he] at h ⊢
      exact h
  rw [mem_KEdges]
  refine ⟨hp1, hle, hp2m, hnotzero, ?_⟩
  have hmodtop : (p.1 + p.2) % S.mult = S.mult - 1 := by
    rw [hsum]
    exact Nat.mod_eq_of_lt (by omega)
  have hif0 : (if S.mult ≤ p.1 + p.2 then 1 else 0) = 0 := by
    rw [if_neg hcarry]
  rw [hmodtop, hif0, hlast, hkwsum]
  omega


/-! ## Auxiliary matching lemmas -/

lemma isMatch_pairOf_image {S : NS} (hρ : S.rho = 0) {I : Finset ℕ}
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ S.mult - 2)
    (hcond : ∀ i ∈ I, kw S i + kw S (S.mult - 1 - i) = S.q) :
    IsMatch (KEdges S) (I.image (pairOf S.mult)) := by
  constructor
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, hiI, rfl⟩ := hp
    exact pairOf_mem_KEdges hρ (hI i hiI).1 (hI i hiI).2 (hcond i hiI)
  · intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_image] at hp1 hp2
    obtain ⟨i, hiI, rfl⟩ := hp1
    obtain ⟨j, hjI, rfl⟩ := hp2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hi : i ≤ S.mult - 1 := by have := (hI i hiI).2; omega
    have hj : j ≤ S.mult - 1 := by have := (hI j hjI).2; omega
    exact hne (pairOf_eq_of_shared hi hj hx1 hx2)

lemma biUnion_ep_pairOf_eq {I : Finset ℕ} {m : ℕ}
    (hI : ∀ i ∈ I, i ≤ m - 1)
    (hclosed : ∀ i ∈ I, m - 1 - i ∈ I) :
    I.biUnion (fun i => ep (pairOf m i)) = I := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hx' := (mem_ep_pairOf_iff (hI i hi)).1 hxi
    rcases hx' with rfl | rfl
    · exact hi
    · exact hclosed i hi
  · intro hx
    rw [Finset.mem_biUnion]
    refine ⟨x, hx, ?_⟩
    rw [mem_ep_pairOf_iff (hI x hx)]
    left; rfl

lemma biUnion_ep_image_pairOf {I : Finset ℕ} {m : ℕ} :
    (I.image (pairOf m)).biUnion ep =
      I.biUnion (fun i => ep (pairOf m i)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl⟩, hxp⟩
    exact ⟨i, hi, hxp⟩
  · rintro ⟨i, hi, hxi⟩
    exact ⟨pairOf m i, ⟨i, hi, rfl⟩, hxi⟩

lemma KEdges_second_le {S : NS} (hρ : S.rho = 0) {p : ℕ × ℕ}
    (hp : p ∈ KEdges S) : p.2 ≤ S.mult - 2 := by
  rw [mem_KEdges] at hp
  obtain ⟨hp1, hle, hlt, hrne, heq⟩ := hp
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  by_contra hnot
  have hp2eq : p.2 = S.mult - 1 := by omega
  have hp1eq1 : p.1 ≠ 1 := by
    intro h
    apply hrne
    rw [h, hp2eq]
    have hsum : 1 + (S.mult - 1) = S.mult := by omega
    rw [hsum, Nat.mod_self]
  have hp1ge2 : 2 ≤ p.1 := by omega
  have hp1lt : p.1 < S.mult := by omega
  have hmod : (p.1 + p.2) % S.mult = p.1 - 1 := by
    rw [hp2eq]
    have hsum : p.1 + (S.mult - 1) = S.mult + (p.1 - 1) := by omega
    rw [hsum]
    have hrew : S.mult + (p.1 - 1) = (p.1 - 1) + 1 * S.mult := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hge : S.mult ≤ p.1 + p.2 := by omega
  have hlast := kw_last_eq_q_of_special S hρ
  rw [hmod] at heq
  rw [if_pos hge] at heq
  rw [hp2eq, hlast] at heq
  have hlekw := kw_le_q (S := S) (i := p.1 - 1) (by omega)
  have hkwpos := kw_pos (S := S) (i := p.1) (by omega) hp1lt
  omega

lemma KVm_le_mult_sub_two (S : NS) (hρ : S.rho = 0) :
    Kvm S ≤ S.mult - 2 := by
  unfold Kvm
  apply matchNum_le
  intro M hM
  unfold covIdx
  have hsub : M.biUnion ep ⊆ Finset.Icc 1 (S.mult - 2) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨e, he, hxe⟩ := hx
    have heK := hM.1 he
    have hb := KEdges_second_le hρ heK
    rw [mem_KEdges] at heK
    have h1 := heK.1
    have hle := heK.2.1
    rw [ep] at hxe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    rw [Finset.mem_Icc]
    rcases hxe with rfl | rfl <;> omega
  have hcard : (Finset.Icc 1 (S.mult - 2)).card = S.mult - 2 := by
    rw [Nat.card_Icc]
    have hm2 : 2 ≤ S.mult := S.mult_ge_two
    omega
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle


/-! ## `thm:symmetric` -/

theorem thm_symmetric (S : NS) (hρ : S.rho = 0) (hsym : IsSymmetric S) :
    vm S = S.mult - 2 ∧
      margin S = (S.mult : ℤ) * ((S.embeddingDim : ℤ) - 2) := by
  have hcrit := (lem_sym_criterion S hρ).1 hsym
  let I := Finset.Icc 1 (S.mult - 2)
  have hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ S.mult - 2 := by
    intro i hi; rw [Finset.mem_Icc] at hi; exact hi
  have hcond : ∀ i ∈ I, kw S i + kw S (S.mult - 1 - i) = S.q := by
    intro i hi; exact hcrit i (hI i hi).1 (hI i hi).2
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hclosed : ∀ i ∈ I, S.mult - 1 - i ∈ I := by
    intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  have hhI : ∀ i ∈ I, i ≤ S.mult - 1 := by
    intro i hi; have := (hI i hi).2; omega
  have hMatch := isMatch_pairOf_image hρ hI hcond
  have hle := le_matchNum hMatch
  have hcov : covIdx (I.image (pairOf S.mult)) = S.mult - 2 := by
    unfold covIdx
    rw [biUnion_ep_image_pairOf, biUnion_ep_pairOf_eq hhI hclosed]
    rw [Nat.card_Icc]
    omega
  have hKvm : Kvm S = S.mult - 2 := by
    apply le_antisymm (KVm_le_mult_sub_two S hρ)
    rw [← hcov]
    exact hle
  have hvm : vm S = S.mult - 2 := by rw [← Kvm_eq_vm S, hKvm]
  refine ⟨hvm, ?_⟩
  have hm := margin_eq_kMargin S
  have hmd : (KTargets S).card + S.embeddingDim = S.mult := by
    have h1 := mult_eq_embeddingDim_add_card_XcapD S
    have h2 := card_XcapD_eq_card_KTargets S
    omega
  have he' : ((S.mult - (KTargets S).card : ℕ) : ℤ) = (S.embeddingDim : ℤ) := by
    have h := embeddingDim_eq_mult_sub_card_KTargets S
    rw [h]
  have hdcast : ((KTargets S).card : ℤ) = (S.mult : ℤ) - (S.embeddingDim : ℤ) := by
    have hz : ((KTargets S).card : ℤ) + (S.embeddingDim : ℤ) = (S.mult : ℤ) := by
      exact_mod_cast hmd
    omega
  have hm2z : ((S.mult - 2 : ℕ) : ℤ) = (S.mult : ℤ) - 2 := by
    rw [Nat.cast_sub hm2]
    norm_num
  rw [hm, hKvm, he', hdcast, hm2z]
  ring



end Paper32Families
end NumericalSemigroup

import NumericalSemigroup.Paper32FamiliesBase
import NumericalSemigroup.Paper32FamiliesCriteria

/-!
# Paper 32 families: depth two, small multiplicity, symmetric, pseudo-symmetric
-/

namespace NumericalSemigroup
namespace Paper32Families

open Classical

/-! ## `thm:multiplicity-three` -/

lemma mult3_KEdges_subset (S : NS) (hρ : S.rho = 0) (h3 : S.mult = 3) :
    ∀ p ∈ KEdges S, p = (1, 1) := by
  intro p hp
  rw [mem_KEdges] at hp
  obtain ⟨hpos, hle, hlt, hr, heq⟩ := hp
  have hq_le1 : kw S 1 ≤ S.q := by
    apply kw_le_q
    omega
  have hlast : kw S 2 = S.q := by
    have h := kw_last_eq_q_of_special S hρ
    rw [h3] at h
    simpa using h
  have hp1 : p.1 = 1 ∨ p.1 = 2 := by omega
  have hp2 : p.2 = 1 ∨ p.2 = 2 := by omega
  rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2
  · exact Prod.ext hp1 hp2
  · exfalso
    have hsum : (p.1 + p.2) % S.mult = 0 := by
      rw [hp1, hp2, h3]
    exact hr hsum
  · omega
  · exfalso
    rw [hp1, hp2, h3] at heq
    norm_num at heq
    rw [hlast] at heq
    omega

lemma mult3_mem_loop_iff (S : NS) (hρ : S.rho = 0) (h3 : S.mult = 3) :
    (1, 1) ∈ KEdges S ↔ S.q = 2 * kw S 1 := by
  have hlast : kw S 2 = S.q := by
    have h := kw_last_eq_q_of_special S hρ
    rw [h3] at h
    simpa using h
  have hmod : (1 + 1) % S.mult = 2 := by
    rw [h3]
  have hlt1 : (1 : ℕ) < S.mult := by omega
  have hif : ¬ S.mult ≤ 1 + 1 := by omega
  rw [mem_KEdges]
  constructor
  · intro hp
    obtain ⟨_, _, _, _, heq⟩ := hp
    dsimp only at heq
    rw [hmod, hlast, if_neg hif] at heq
    omega
  · intro hq
    refine ⟨le_rfl, le_rfl, hlt1, ?_, ?_⟩
    · rw [hmod]
      norm_num
    · dsimp only
      rw [hmod, hlast, if_neg hif]
      omega

lemma mult3_KEdges (S : NS) (hρ : S.rho = 0) (h3 : S.mult = 3) :
    KEdges S = if S.q = 2 * kw S 1 then {(1, 1)} else ∅ := by
  by_cases hq : S.q = 2 * kw S 1
  · rw [if_pos hq]
    ext p
    constructor
    · intro hp
      have hpeq := mult3_KEdges_subset S hρ h3 p hp
      rw [hpeq]
      simp
    · intro hp
      have hp' : p = (1, 1) := by simpa using hp
      rw [hp']
      exact (mult3_mem_loop_iff S hρ h3).2 hq
  · rw [if_neg hq]
    ext p
    constructor
    · intro hp
      have hpeq := mult3_KEdges_subset S hρ h3 p hp
      rw [hpeq] at hp
      exact absurd ((mult3_mem_loop_iff S hρ h3).1 hp) hq
    · intro hp
      simp at hp

theorem thm_multiplicity_three (S : NS) (hρ : S.rho = 0) (h3 : S.mult = 3) :
    0 ≤ margin S ∧ margin S = 0 := by
  have hm := margin_eq_kMargin S
  by_cases hq : S.q = 2 * kw S 1
  · have hKeq : KEdges S = {(1, 1)} := by
      rw [mult3_KEdges S hρ h3, if_pos hq]
    have hTeq : KTargets S = {2} := by
      unfold KTargets kTargets
      change (KEdges S).image (fun p => (p.1 + p.2) % S.mult) = {2}
      rw [hKeq]
      simp only [Finset.image_singleton]
      have hval : (1 + 1) % S.mult = 2 := by
        rw [h3]
      rw [hval]
    have hKvm : Kvm S = 1 := by
      unfold Kvm
      rw [hKeq]
      exact matchNum_singleton_loop 1
    have hzero : margin S = 0 := by
      rw [hm, hTeq, hKvm, h3]
      simp
    exact ⟨by rw [hzero], hzero⟩
  · have hKeq : KEdges S = ∅ := by
      rw [mult3_KEdges S hρ h3, if_neg hq]
    have hTeq : KTargets S = ∅ := by
      unfold KTargets kTargets
      change (KEdges S).image (fun p => (p.1 + p.2) % S.mult) = ∅
      rw [hKeq]
      simp
    have hKvm : Kvm S = 0 := by
      unfold Kvm
      rw [hKeq]
      exact matchNum_eq_zero_of_subset_empty (Finset.Subset.refl ∅)
    have hzero : margin S = 0 := by
      rw [hm, hTeq, hKvm, h3]
      simp
    exact ⟨by rw [hzero], hzero⟩

/-! ## `thm:m4` -/

lemma mult4_mem_11_iff (S : NS) (hρ : S.rho = 0) (h4 : S.mult = 4) :
    (1, 1) ∈ KEdges S ↔ kw S 2 = 2 * kw S 1 := by
  have hmod : (1 + 1) % S.mult = 2 := by
    rw [h4]
  have hif : ¬ S.mult ≤ 1 + 1 := by omega
  rw [mem_KEdges]
  constructor
  · intro hp
    obtain ⟨_, _, _, _, heq⟩ := hp
    dsimp only at heq
    rw [hmod, if_neg hif] at heq
    omega
  · intro hL
    refine ⟨le_rfl, le_rfl, by omega, ?_, ?_⟩
    · rw [hmod]
      norm_num
    · dsimp only
      rw [hmod, if_neg hif]
      omega

lemma mult4_mem_12_iff (S : NS) (hρ : S.rho = 0) (h4 : S.mult = 4) :
    (1, 2) ∈ KEdges S ↔ S.q = kw S 1 + kw S 2 := by
  have hmod : (1 + 2) % S.mult = 3 := by
    rw [h4]
  have hif : ¬ S.mult ≤ 1 + 2 := by omega
  have hlast : kw S 3 = S.q := by
    have h := kw_last_eq_q_of_special S hρ
    rw [h4] at h
    simpa using h
  rw [mem_KEdges]
  constructor
  · intro hp
    obtain ⟨_, _, _, _, heq⟩ := hp
    dsimp only at heq
    rw [hmod, hlast, if_neg hif] at heq
    omega
  · intro hE
    refine ⟨le_rfl, by omega, by omega, ?_, ?_⟩
    · rw [hmod]
      norm_num
    · dsimp only
      rw [hmod, hlast, if_neg hif]
      omega

lemma mult4_KEdges_subset (S : NS) (hρ : S.rho = 0) (h4 : S.mult = 4) :
    ∀ p ∈ KEdges S,
      (p = (1, 1) ∧ kw S 2 = 2 * kw S 1) ∨
      (p = (1, 2) ∧ S.q = kw S 1 + kw S 2) := by
  rintro ⟨a, b⟩ hp
  rw [mem_KEdges] at hp
  obtain ⟨hpos, hle, hlt, hr, heq⟩ := hp
  dsimp only at heq
  have hlast : kw S 3 = S.q := by
    have h := kw_last_eq_q_of_special S hρ
    rw [h4] at h
    simpa using h
  have hq1 : kw S 1 ≤ S.q := by
    apply kw_le_q
    omega
  have hq2 : kw S 2 ≤ S.q := by
    apply kw_le_q
    omega
  have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hmod : (1 + 1) % S.mult = 2 := by rw [h4]
    rw [hmod, if_neg (by omega : ¬ S.mult ≤ 1 + 1)] at heq
    omega
  · right
    refine ⟨rfl, ?_⟩
    have hmod : (1 + 2) % S.mult = 3 := by rw [h4]
    rw [hmod, hlast, if_neg (by omega : ¬ S.mult ≤ 1 + 2)] at heq
    omega
  · exfalso
    have hmod : (1 + 3) % S.mult = 0 := by rw [h4]
    exact hr hmod
  · omega
  · exfalso
    have hmod : (2 + 2) % S.mult = 0 := by rw [h4]
    exact hr hmod
  · exfalso
    have hmod : (2 + 3) % S.mult = 1 := by rw [h4]
    rw [hmod, if_pos (by omega : S.mult ≤ 2 + 3)] at heq
    rw [hlast] at heq
    omega
  · omega
  · omega
  · exfalso
    have hmod : (3 + 3) % S.mult = 2 := by rw [h4]
    rw [hmod, if_pos (by omega : S.mult ≤ 3 + 3)] at heq
    rw [hlast] at heq
    omega

lemma mult4_KEdges (S : NS) (hρ : S.rho = 0) (h4 : S.mult = 4) :
    KEdges S =
      (if kw S 2 = 2 * kw S 1 then {(1, 1)} else ∅) ∪
      (if S.q = kw S 1 + kw S 2 then {(1, 2)} else ∅) := by
  ext p
  constructor
  · intro hp
    rcases mult4_KEdges_subset S hρ h4 p hp with ⟨rfl, hL⟩ | ⟨rfl, hE⟩
    · simp [hL]
    · simp [hE]
  · intro hp
    by_cases hL : kw S 2 = 2 * kw S 1
    · by_cases hE : S.q = kw S 1 + kw S 2
      · rw [if_pos hL, if_pos hE] at hp
        simp only [Finset.mem_union, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact (mult4_mem_11_iff S hρ h4).2 hL
        · exact (mult4_mem_12_iff S hρ h4).2 hE
      · rw [if_pos hL, if_neg hE] at hp
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
          or_false] at hp
        rw [hp]; exact (mult4_mem_11_iff S hρ h4).2 hL
    · by_cases hE : S.q = kw S 1 + kw S 2
      · rw [if_neg hL, if_pos hE] at hp
        simp only [Finset.mem_union, Finset.empty_union, Finset.mem_singleton] at hp
        rw [hp]; exact (mult4_mem_12_iff S hρ h4).2 hE
      · rw [if_neg hL, if_neg hE] at hp
        simp at hp

lemma KTargets_eq_of_KEdges_11 (S : NS) (h4 : S.mult = 4)
    (h : KEdges S = {(1, 1)}) : KTargets S = {2} := by
  unfold KTargets kTargets
  change (KEdges S).image (fun p => (p.1 + p.2) % S.mult) = {2}
  rw [h]
  simp only [Finset.image_singleton]
  have hval : (1 + 1) % S.mult = 2 := by rw [h4]
  rw [hval]

lemma KTargets_eq_of_KEdges_12 (S : NS) (h4 : S.mult = 4)
    (h : KEdges S = {(1, 2)}) : KTargets S = {3} := by
  unfold KTargets kTargets
  change (KEdges S).image (fun p => (p.1 + p.2) % S.mult) = {3}
  rw [h]
  simp only [Finset.image_singleton]
  have hval : (1 + 2) % S.mult = 3 := by rw [h4]
  rw [hval]

lemma KTargets_eq_of_KEdges_11_12 (S : NS) (h4 : S.mult = 4)
    (h : KEdges S = {(1, 1), (1, 2)}) : KTargets S = {2, 3} := by
  unfold KTargets kTargets
  change (KEdges S).image (fun p => (p.1 + p.2) % S.mult) = {2, 3}
  rw [h]
  have hval2 : (1 + 1) % S.mult = 2 := by rw [h4]
  have hval3 : (1 + 2) % S.mult = 3 := by rw [h4]
  ext r
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.fst, Prod.snd]
  constructor
  · rintro ⟨p, rfl | rfl, rfl⟩
    · left; exact hval2
    · right; exact hval3
  · rintro (rfl | rfl)
    · exact ⟨(1, 1), Or.inl rfl, hval2⟩
    · exact ⟨(1, 2), Or.inr rfl, hval3⟩

theorem thm_m4 (S : NS) (hρ : S.rho = 0) (h4 : S.mult = 4) :
    0 ≤ margin S ∧ (margin S = 0 ∨ margin S = 1 ∨ margin S = 4) := by
  have hm := margin_eq_kMargin S
  by_cases hL : kw S 2 = 2 * kw S 1 <;>
  by_cases hE : S.q = kw S 1 + kw S 2
  · have hKeq : KEdges S = {(1, 1), (1, 2)} := by
      rw [mult4_KEdges S hρ h4, if_pos hL, if_pos hE]
      ext p; simp [or_comm, or_left_comm]
    have hTeq := KTargets_eq_of_KEdges_11_12 S h4 hKeq
    have hKvm : Kvm S = 2 := by
      unfold Kvm; rw [hKeq]; exact matchNum_pair_11_12
    have hzero : margin S = 0 := by
      rw [hm, hTeq, hKvm, h4]
      simp
    exact ⟨by rw [hzero], Or.inl hzero⟩
  · have hKeq : KEdges S = {(1, 1)} := by
      rw [mult4_KEdges S hρ h4, if_pos hL, if_neg hE, Finset.union_empty]
    have hTeq := KTargets_eq_of_KEdges_11 S h4 hKeq
    have hKvm : Kvm S = 1 := by
      unfold Kvm; rw [hKeq]; exact matchNum_singleton_loop 1
    have hone : margin S = 1 := by
      rw [hm, hTeq, hKvm, h4]
      simp
    exact ⟨by rw [hone]; norm_num, Or.inr (Or.inl hone)⟩
  · have hKeq : KEdges S = {(1, 2)} := by
      rw [mult4_KEdges S hρ h4, if_neg hL, if_pos hE, Finset.empty_union]
    have hTeq := KTargets_eq_of_KEdges_12 S h4 hKeq
    have hKvm : Kvm S = 2 := by
      unfold Kvm; rw [hKeq]
      exact matchNum_singleton_edge (by decide : (1 : ℕ) ≠ 2)
    have hfour : margin S = 4 := by
      rw [hm, hTeq, hKvm, h4]
      simp
    exact ⟨by rw [hfour]; norm_num, Or.inr (Or.inr hfour)⟩
  · have hKeq : KEdges S = ∅ := by
      rw [mult4_KEdges S hρ h4, if_neg hL, if_neg hE, Finset.union_empty]
    have hTeq : KTargets S = ∅ := by
      unfold KTargets kTargets
      change (KEdges S).image (fun p => (p.1 + p.2) % S.mult) = ∅
      rw [hKeq]
      simp
    have hKvm : Kvm S = 0 := by
      unfold Kvm; rw [hKeq]
      exact matchNum_eq_zero_of_subset_empty (Finset.Subset.refl ∅)
    have hzero : margin S = 0 := by
      rw [hm, hTeq, hKvm, h4]
      simp
    exact ⟨by rw [hzero], Or.inl hzero⟩

end Paper32Families
end NumericalSemigroup

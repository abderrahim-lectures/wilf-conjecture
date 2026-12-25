import NumericalSemigroup.Paper32TypedWall

/-!
# Explicit typed lower-bound flows for the typed wall
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

/-! ## Explicit typed lower-bound flows (unconditional typed wall) -/

lemma bits_typed_0 (q : ℕ) (hq : 26 ≤ q) :
    bAllowedBits q 1 (q - 2) 0 1 1 0 := by
  unfold bAllowedBits
  have hcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega : 2 ≤ q)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 1, by norm_num, ?_, ?_, ?_⟩
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro _; rfl
  · rw [hcast]; ring
  · intro h0; exact absurd h0 (by norm_num)
  · intro _ _; rfl

lemma bits_typed_1 (q : ℕ) (hq : 26 ≤ q) :
    bAllowedBits q 2 (q - 2) 1 1 1 1 := by
  unfold bAllowedBits
  have hcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega : 2 ≤ q)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 0, by norm_num, ?_, ?_, ?_⟩
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro _; rfl
  · rw [hcast]; ring
  · intro _ _; rfl
  · intro h1; exact absurd h1 (by norm_num)

lemma bits_typed_2 (q : ℕ) (hq : 26 ≤ q) :
    bAllowedBits q 3 (q - 2) 2 1 1 1 := by
  unfold bAllowedBits
  have hcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by omega : 2 ≤ q)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 0, by norm_num, ?_, ?_, ?_⟩
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro _; rfl
  · rw [hcast]; ring
  · intro _ _; rfl
  · intro h1; exact absurd h1 (by norm_num)

/-- Generic typed flow with support on the three arcs
`(1,q-2) -> (0,0)` (5), `(2,q-2) -> (1,1)` (5), `(3,q-2) -> (2,1)` (c3). -/
def typedLowerFlow (q : ℕ) (c3 : ℕ) : Src (f1List q) → TypTgt (f1List q) → ℕ :=
  fun p ct =>
    if p.1 = (1, q - 2) ∧ ct.1 = (0, (0 : Fin 2)) then 5
    else if p.1 = (2, q - 2) ∧ ct.1 = (1, (1 : Fin 2)) then 5
    else if p.1 = (3, q - 2) ∧ ct.1 = (2, (1 : Fin 2)) then c3
    else 0

def typedLowerFlow2 (q : ℕ) (c3 : ℕ) : Src (f2List q) → TypTgt (f2List q) → ℕ :=
  fun p ct =>
    if p.1 = (1, q - 2) ∧ ct.1 = (0, (0 : Fin 2)) then 5
    else if p.1 = (2, q - 2) ∧ ct.1 = (1, (1 : Fin 2)) then 5
    else if p.1 = (3, q - 2) ∧ ct.1 = (2, (1 : Fin 2)) then c3
    else 0

lemma typedLowerFlow_isBipFlow_f1 (q : ℕ) (hq : 26 ≤ q) :
    IsBipFlow (srcCap (f1List q)) (typedTgtCap (f1List q) 5 0)
      (typedRel q (f1List q)) (typedLowerFlow q 3) := by
  classical
  have h24 : 24 ≤ q := by omega
  let sp1 : Src (f1List q) := ⟨(1, q - 2), Paper28.mem_source_f1_1 q h24⟩
  let sp2 : Src (f1List q) := ⟨(2, q - 2), Paper28.mem_source_f1_2 q h24⟩
  let sp3 : Src (f1List q) := ⟨(3, q - 2), Paper28.mem_source_f1_3 q h24⟩
  let ct0 : TypTgt (f1List q) := ⟨(0, (0 : Fin 2)), by simpa using Paper28.mem_target_zero_f1 q⟩
  let ct1 : TypTgt (f1List q) := ⟨(1, (1 : Fin 2)), by simpa using Paper28.mem_target_one_f1 q⟩
  let ct2 : TypTgt (f1List q) := ⟨(2, (1 : Fin 2)), by simpa using Paper28.mem_target_two_f1 q⟩
  have h12 : (1, q - 2) ≠ (2, q - 2) := by norm_num
  have h13 : (1, q - 2) ≠ (3, q - 2) := by norm_num
  have h23 : (2, q - 2) ≠ (3, q - 2) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro p c hnot
    by_cases h1 : p.1 = (1, q - 2) ∧ c.1 = (0, (0 : Fin 2))
    · obtain ⟨hp, hc⟩ := h1
      apply absurd ?_ hnot
      change typedRel q (f1List q) p c
      unfold typedRel
      have hpc : p.1 = (1, q - 2) := hp
      have hcc : c.1 = (0, (0 : Fin 2)) := hc
      rw [show p.1.1 = 1 by rw [hpc], show p.1.2 = q - 2 by rw [hpc],
        show c.1.1 = 0 by rw [hcc], show c.1.2 = (0 : Fin 2) by rw [hcc]]
      exact bits_typed_0 q hq
    · by_cases h2 : p.1 = (2, q - 2) ∧ c.1 = (1, (1 : Fin 2))
      · obtain ⟨hp, hc⟩ := h2
        apply absurd ?_ hnot
        change typedRel q (f1List q) p c
        unfold typedRel
        rw [show p.1.1 = 2 by rw [hp], show p.1.2 = q - 2 by rw [hp],
          show c.1.1 = 1 by rw [hc], show c.1.2 = (1 : Fin 2) by rw [hc]]
        exact bits_typed_1 q hq
      · by_cases h3 : p.1 = (3, q - 2) ∧ c.1 = (2, (1 : Fin 2))
        · obtain ⟨hp, hc⟩ := h3
          apply absurd ?_ hnot
          change typedRel q (f1List q) p c
          unfold typedRel
          rw [show p.1.1 = 3 by rw [hp], show p.1.2 = q - 2 by rw [hp],
            show c.1.1 = 2 by rw [hc], show c.1.2 = (1 : Fin 2) by rw [hc]]
          exact bits_typed_2 q hq
        · unfold typedLowerFlow
          simp only [h1, h2, h3, if_false]
  · intro p
    by_cases hp1 : p.1 = (1, q - 2)
    · have hrow : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 5 := by
        rw [Finset.sum_eq_single ct0]
        · simp [typedLowerFlow, hp1, ct0]
        · intro c _ hne
          have hc0 : c.1 ≠ (0, (0 : Fin 2)) := by
            intro h; exact hne (Subtype.ext h)
          simp [typedLowerFlow, hp1, h12, h13, hc0]
        · intro hnot; exact absurd (Finset.mem_univ ct0) hnot
      rw [hrow]
      have hcap := Paper28.sourceCap_f1_qm2_1 q h24
      have hcap' : srcCap (f1List q) p = 5 := by simp [srcCap, hp1, hcap]
      rw [hcap']
    · by_cases hp2 : p.1 = (2, q - 2)
      · have hrow : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 5 := by
          rw [Finset.sum_eq_single ct1]
          · simp [typedLowerFlow, hp2, ct1]
          · intro c _ hne
            have hc1 : c.1 ≠ (1, (1 : Fin 2)) := by
              intro h; exact hne (Subtype.ext h)
            simp [typedLowerFlow, hp2, h12, h23, hc1]
          · intro hnot; exact absurd (Finset.mem_univ ct1) hnot
        rw [hrow]
        have hcap := Paper28.sourceCap_f1_qm2_2 q h24
        have hcap' : srcCap (f1List q) p = 5 := by simp [srcCap, hp2, hcap]
        rw [hcap']
      · by_cases hp3 : p.1 = (3, q - 2)
        · have hrow : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 3 := by
            rw [Finset.sum_eq_single ct2]
            · simp [typedLowerFlow, hp3, ct2]
            · intro c _ hne
              have hc2 : c.1 ≠ (2, (1 : Fin 2)) := by
                intro h; exact hne (Subtype.ext h)
              simp [typedLowerFlow, hp3, h13, h23, hc2]
            · intro hnot; exact absurd (Finset.mem_univ ct2) hnot
          rw [hrow]
          have hcap := Paper28.sourceCap_f1_qm2_3 q h24
          have hcap' : srcCap (f1List q) p = 3 := by simp [srcCap, hp3, hcap]
          rw [hcap']
        · have hzero : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 0 := by
            apply Finset.sum_eq_zero
            intro c _
            unfold typedLowerFlow
            have h1' : ¬ (p.1 = (1,q-2) ∧ c.1 = (0,(0:Fin 2))) := fun h => hp1 h.1
            have h2' : ¬ (p.1 = (2,q-2) ∧ c.1 = (1,(1:Fin 2))) := fun h => hp2 h.1
            have h3' : ¬ (p.1 = (3,q-2) ∧ c.1 = (2,(1:Fin 2))) := fun h => hp3 h.1
            simp [h1', h2', h3']
          rw [hzero]
          exact Nat.zero_le _
  · intro c
    by_cases hc0 : c.1 = (0, (0 : Fin 2))
    · have hc : c = ct0 := Subtype.ext hc0
      subst hc
      have hcol : ∑ p : Src (f1List q), typedLowerFlow q 3 p ct0 = 5 := by
        rw [Finset.sum_eq_single sp1]
        · simp [typedLowerFlow, sp1, ct0]
        · intro p _ hne
          have hp1 : p.1 ≠ (1, q - 2) := by
            intro h; exact hne (Subtype.ext h)
          have h2' : ¬ (p.1 = (2,q-2) ∧ (0,(0:Fin 2)) = (1,(1:Fin 2))) := by
            intro h; exact absurd h.2 (by decide)
          have h3' : ¬ (p.1 = (3,q-2) ∧ (0,(0:Fin 2)) = (2,(1:Fin 2))) := by
            intro h; exact absurd h.2 (by decide)
          have h1' : ¬ (p.1 = (1,q-2) ∧ (0,(0:Fin 2)) = (0,(0:Fin 2))) := by
            intro h; exact hp1 h.1
          simp [typedLowerFlow, hp1, h1', h2', h3', hc0]
        · intro hnot; exact absurd (Finset.mem_univ sp1) hnot
      rw [hcol]
      simp [typedTgtCap, ct0]
    · by_cases hc1 : c.1 = (1, (1 : Fin 2))
      · have hc : c = ct1 := Subtype.ext hc1
        subst hc
        have hcol : ∑ p : Src (f1List q), typedLowerFlow q 3 p ct1 = 5 := by
          rw [Finset.sum_eq_single sp2]
          · simp [typedLowerFlow, sp2, ct1]
          · intro p _ hne
            have hp2 : p.1 ≠ (2, q - 2) := by
              intro h; exact hne (Subtype.ext h)
            have h1' : ¬ (p.1 = (1,q-2) ∧ (1,(1:Fin 2)) = (0,(0:Fin 2))) := by
              intro h; exact absurd h.2 (by decide)
            have h3' : ¬ (p.1 = (3,q-2) ∧ (1,(1:Fin 2)) = (2,(1:Fin 2))) := by
              intro h; exact absurd h.2 (by decide)
            have h2' : ¬ (p.1 = (2,q-2) ∧ (1,(1:Fin 2)) = (1,(1:Fin 2))) := by
              intro h; exact hp2 h.1
            simp [typedLowerFlow, hp2, h1', h2', h3', hc1]
          · intro hnot; exact absurd (Finset.mem_univ sp2) hnot
        rw [hcol]
        simp [typedTgtCap, ct1, Paper28.count_f1_1 q h24]
      · by_cases hc2 : c.1 = (2, (1 : Fin 2))
        · have hc : c = ct2 := Subtype.ext hc2
          subst hc
          have hcol : ∑ p : Src (f1List q), typedLowerFlow q 3 p ct2 = 3 := by
            rw [Finset.sum_eq_single sp3]
            · simp [typedLowerFlow, sp3, ct2]
            · intro p _ hne
              have hp3 : p.1 ≠ (3, q - 2) := by
                intro h; exact hne (Subtype.ext h)
              have h1' : ¬ (p.1 = (1,q-2) ∧ (2,(1:Fin 2)) = (0,(0:Fin 2))) := by
                intro h; exact absurd h.2 (by decide)
              have h2' : ¬ (p.1 = (2,q-2) ∧ (2,(1:Fin 2)) = (1,(1:Fin 2))) := by
                intro h; exact absurd h.2 (by decide)
              have h3' : ¬ (p.1 = (3,q-2) ∧ (2,(1:Fin 2)) = (2,(1:Fin 2))) := by
                intro h; exact hp3 h.1
              simp [typedLowerFlow, hp3, h1', h2', h3', hc2]
            · intro hnot; exact absurd (Finset.mem_univ sp3) hnot
          rw [hcol]
          simp [typedTgtCap, ct2, Paper28.count_f1_2 q h24]
        · have hzero : ∑ p : Src (f1List q), typedLowerFlow q 3 p c = 0 := by
            apply Finset.sum_eq_zero
            intro p _
            unfold typedLowerFlow
            have h1' : ¬ (p.1 = (1,q-2) ∧ c.1 = (0,(0:Fin 2))) := by
              intro h; exact hc0 h.2
            have h2' : ¬ (p.1 = (2,q-2) ∧ c.1 = (1,(1:Fin 2))) := by
              intro h; exact hc1 h.2
            have h3' : ¬ (p.1 = (3,q-2) ∧ c.1 = (2,(1:Fin 2))) := by
              intro h; exact hc2 h.2
            simp [h1', h2', h3']
          rw [hzero]
          exact Nat.zero_le _

lemma typedLowerFlow_value_f1 (q : ℕ) (hq : 26 ≤ q) :
    bipFlowValue (P := Src (f1List q)) (C := TypTgt (f1List q)) (typedLowerFlow q 3) = 13 := by
  classical
  have h24 : 24 ≤ q := by omega
  let sp1 : Src (f1List q) := ⟨(1, q - 2), Paper28.mem_source_f1_1 q h24⟩
  let sp2 : Src (f1List q) := ⟨(2, q - 2), Paper28.mem_source_f1_2 q h24⟩
  let sp3 : Src (f1List q) := ⟨(3, q - 2), Paper28.mem_source_f1_3 q h24⟩
  let ct0 : TypTgt (f1List q) := ⟨(0, (0 : Fin 2)), by simpa using Paper28.mem_target_zero_f1 q⟩
  let ct1 : TypTgt (f1List q) := ⟨(1, (1 : Fin 2)), by simpa using Paper28.mem_target_one_f1 q⟩
  let ct2 : TypTgt (f1List q) := ⟨(2, (1 : Fin 2)), by simpa using Paper28.mem_target_two_f1 q⟩
  have hrow1 : ∀ p : Src (f1List q), p.1 = (1, q - 2) →
      (∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c) = 5 := by
    intro p hp
    have hrow : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 5 := by
      rw [Finset.sum_eq_single ct0]
      · simp [typedLowerFlow, hp, ct0]
      · intro c _ hne
        have hc0 : c.1 ≠ (0, (0 : Fin 2)) := by intro h; exact hne (Subtype.ext h)
        have h12 : (1, q - 2) ≠ (2, q - 2) := by norm_num
        have h13 : (1, q - 2) ≠ (3, q - 2) := by norm_num
        simp [typedLowerFlow, hp, h12, h13, hc0]
      · intro hnot; exact absurd (Finset.mem_univ ct0) hnot
    exact hrow
  have hrow2 : ∀ p : Src (f1List q), p.1 = (2, q - 2) →
      (∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c) = 5 := by
    intro p hp
    have hrow : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 5 := by
      rw [Finset.sum_eq_single ct1]
      · simp [typedLowerFlow, hp, ct1]
      · intro c _ hne
        have hc1 : c.1 ≠ (1, (1 : Fin 2)) := by intro h; exact hne (Subtype.ext h)
        have h12 : (2, q - 2) ≠ (1, q - 2) := by norm_num
        have h23 : (2, q - 2) ≠ (3, q - 2) := by norm_num
        simp [typedLowerFlow, hp, h12, h23, hc1]
      · intro hnot; exact absurd (Finset.mem_univ ct1) hnot
    exact hrow
  have hrow3 : ∀ p : Src (f1List q), p.1 = (3, q - 2) →
      (∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c) = 3 := by
    intro p hp
    have hrow : ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 3 := by
      rw [Finset.sum_eq_single ct2]
      · simp [typedLowerFlow, hp, ct2]
      · intro c _ hne
        have hc2 : c.1 ≠ (2, (1 : Fin 2)) := by intro h; exact hne (Subtype.ext h)
        have h13 : (3, q - 2) ≠ (1, q - 2) := by norm_num
        have h23 : (3, q - 2) ≠ (2, q - 2) := by norm_num
        simp [typedLowerFlow, hp, h13, h23, hc2]
      · intro hnot; exact absurd (Finset.mem_univ ct2) hnot
    exact hrow
  have hzero : ∀ p : Src (f1List q), p.1 ≠ (1, q - 2) → p.1 ≠ (2, q - 2) →
      p.1 ≠ (3, q - 2) → (∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c) = 0 := by
    intro p h1 h2 h3
    apply Finset.sum_eq_zero
    intro c _
    unfold typedLowerFlow
    have h1' : ¬ (p.1 = (1, q - 2) ∧ c.1 = (0, (0 : Fin 2))) := fun h => h1 h.1
    have h2' : ¬ (p.1 = (2, q - 2) ∧ c.1 = (1, (1 : Fin 2))) := fun h => h2 h.1
    have h3' : ¬ (p.1 = (3, q - 2) ∧ c.1 = (2, (1 : Fin 2))) := fun h => h3 h.1
    simp [h1', h2', h3']
  unfold bipFlowValue
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : Src (f1List q) => p.1 = (1, q - 2) ∨ p.1 = (2, q - 2) ∨ p.1 = (3, q - 2))
    (f := fun p : Src (f1List q) => ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c)]
  have hsub : Finset.univ.filter (fun p : Src (f1List q) =>
      p.1 = (1, q - 2) ∨ p.1 = (2, q - 2) ∨ p.1 = (3, q - 2)) = {sp1, sp2, sp3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · right; right; exact Subtype.ext h
    · rintro (rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; rfl
  have hsp1 : sp1.1 = (1, q - 2) := rfl
  have hsp2 : sp2.1 = (2, q - 2) := rfl
  have hsp3 : sp3.1 = (3, q - 2) := rfl
  have hsp12 : sp1 ≠ sp2 := by
    intro h; have hv := congrArg Subtype.val h
    have := congrArg Prod.fst hv; norm_num at this
  have hsp13 : sp1 ≠ sp3 := by
    intro h; have hv := congrArg Subtype.val h
    have := congrArg Prod.fst hv; norm_num at this
  have hsp23 : sp2 ≠ sp3 := by
    intro h; have hv := congrArg Subtype.val h
    have := congrArg Prod.fst hv; norm_num at this
  rw [hsub, Finset.sum_insert (by simp [hsp12, hsp13]),
    Finset.sum_insert (by simp [hsp23]), Finset.sum_singleton,
    hrow1 sp1 hsp1, hrow2 sp2 hsp2, hrow3 sp3 hsp3]
  have hrest : ∑ p ∈ Finset.univ.filter (fun p : Src (f1List q) =>
      ¬ (p.1 = (1, q - 2) ∨ p.1 = (2, q - 2) ∨ p.1 = (3, q - 2))),
      ∑ c : TypTgt (f1List q), typedLowerFlow q 3 p c = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    push_neg at hp'
    exact hzero p hp'.1 hp'.2.1 hp'.2.2
  rw [hrest, add_zero]
  norm_num

lemma typedLowerFlow2_isBipFlow_f2 (q : ℕ) (hq : 26 ≤ q) :
    IsBipFlow (srcCap (f2List q)) (typedTgtCap (f2List q) 5 0)
      (typedRel q (f2List q)) (typedLowerFlow2 q 4) := by
  classical
  have h24 : 24 ≤ q := by omega
  let sp1 : Src (f2List q) := ⟨(1, q - 2), Paper28.mem_source_f2_1 q h24⟩
  let sp2 : Src (f2List q) := ⟨(2, q - 2), Paper28.mem_source_f2_2 q h24⟩
  let sp3 : Src (f2List q) := ⟨(3, q - 2), Paper28.mem_source_f2_3 q h24⟩
  let ct0 : TypTgt (f2List q) := ⟨(0, (0 : Fin 2)), by simpa using Paper28.mem_target_zero_f2 q⟩
  let ct1 : TypTgt (f2List q) := ⟨(1, (1 : Fin 2)), by simpa using Paper28.mem_target_one_f2 q⟩
  let ct2 : TypTgt (f2List q) := ⟨(2, (1 : Fin 2)), by simpa using Paper28.mem_target_two_f2 q⟩
  have h12 : (1, q - 2) ≠ (2, q - 2) := by norm_num
  have h13 : (1, q - 2) ≠ (3, q - 2) := by norm_num
  have h23 : (2, q - 2) ≠ (3, q - 2) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro p c hnot
    by_cases h1 : p.1 = (1, q - 2) ∧ c.1 = (0, (0 : Fin 2))
    · obtain ⟨hp, hc⟩ := h1
      apply absurd ?_ hnot
      change typedRel q (f2List q) p c
      unfold typedRel
      have hpc : p.1 = (1, q - 2) := hp
      have hcc : c.1 = (0, (0 : Fin 2)) := hc
      rw [show p.1.1 = 1 by rw [hpc], show p.1.2 = q - 2 by rw [hpc],
        show c.1.1 = 0 by rw [hcc], show c.1.2 = (0 : Fin 2) by rw [hcc]]
      exact bits_typed_0 q hq
    · by_cases h2 : p.1 = (2, q - 2) ∧ c.1 = (1, (1 : Fin 2))
      · obtain ⟨hp, hc⟩ := h2
        apply absurd ?_ hnot
        change typedRel q (f2List q) p c
        unfold typedRel
        rw [show p.1.1 = 2 by rw [hp], show p.1.2 = q - 2 by rw [hp],
          show c.1.1 = 1 by rw [hc], show c.1.2 = (1 : Fin 2) by rw [hc]]
        exact bits_typed_1 q hq
      · by_cases h3 : p.1 = (3, q - 2) ∧ c.1 = (2, (1 : Fin 2))
        · obtain ⟨hp, hc⟩ := h3
          apply absurd ?_ hnot
          change typedRel q (f2List q) p c
          unfold typedRel
          rw [show p.1.1 = 3 by rw [hp], show p.1.2 = q - 2 by rw [hp],
            show c.1.1 = 2 by rw [hc], show c.1.2 = (1 : Fin 2) by rw [hc]]
          exact bits_typed_2 q hq
        · unfold typedLowerFlow2
          simp only [h1, h2, h3, if_false]
  · intro p
    by_cases hp1 : p.1 = (1, q - 2)
    · have hrow : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 5 := by
        rw [Finset.sum_eq_single ct0]
        · simp [typedLowerFlow2, hp1, ct0]
        · intro c _ hne
          have hc0 : c.1 ≠ (0, (0 : Fin 2)) := by
            intro h; exact hne (Subtype.ext h)
          simp [typedLowerFlow2, hp1, h12, h13, hc0]
        · intro hnot; exact absurd (Finset.mem_univ ct0) hnot
      rw [hrow]
      have hcap := Paper28.sourceCap_f2_qm2_1 q h24
      have hcap' : srcCap (f2List q) p = 5 := by simp [srcCap, hp1, hcap]
      rw [hcap']
    · by_cases hp2 : p.1 = (2, q - 2)
      · have hrow : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 5 := by
          rw [Finset.sum_eq_single ct1]
          · simp [typedLowerFlow2, hp2, ct1]
          · intro c _ hne
            have hc1 : c.1 ≠ (1, (1 : Fin 2)) := by
              intro h; exact hne (Subtype.ext h)
            simp [typedLowerFlow2, hp2, h12, h23, hc1]
          · intro hnot; exact absurd (Finset.mem_univ ct1) hnot
        rw [hrow]
        have hcap := Paper28.sourceCap_f2_qm2_2 q h24
        have hcap' : srcCap (f2List q) p = 5 := by simp [srcCap, hp2, hcap]
        rw [hcap']
      · by_cases hp3 : p.1 = (3, q - 2)
        · have hrow : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 4 := by
            rw [Finset.sum_eq_single ct2]
            · simp [typedLowerFlow2, hp3, ct2]
            · intro c _ hne
              have hc2 : c.1 ≠ (2, (1 : Fin 2)) := by
                intro h; exact hne (Subtype.ext h)
              simp [typedLowerFlow2, hp3, h13, h23, hc2]
            · intro hnot; exact absurd (Finset.mem_univ ct2) hnot
          rw [hrow]
          have hcap := Paper28.sourceCap_f2_qm2_3 q h24
          have hcap' : srcCap (f2List q) p = 4 := by simp [srcCap, hp3, hcap]
          rw [hcap']
        · have hzero : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 0 := by
            apply Finset.sum_eq_zero
            intro c _
            unfold typedLowerFlow2
            have h1' : ¬ (p.1 = (1,q-2) ∧ c.1 = (0,(0:Fin 2))) := fun h => hp1 h.1
            have h2' : ¬ (p.1 = (2,q-2) ∧ c.1 = (1,(1:Fin 2))) := fun h => hp2 h.1
            have h3' : ¬ (p.1 = (3,q-2) ∧ c.1 = (2,(1:Fin 2))) := fun h => hp3 h.1
            simp [h1', h2', h3']
          rw [hzero]
          exact Nat.zero_le _
  · intro c
    by_cases hc0 : c.1 = (0, (0 : Fin 2))
    · have hc : c = ct0 := Subtype.ext hc0
      subst hc
      have hcol : ∑ p : Src (f2List q), typedLowerFlow2 q 4 p ct0 = 5 := by
        rw [Finset.sum_eq_single sp1]
        · simp [typedLowerFlow2, sp1, ct0]
        · intro p _ hne
          have hp1 : p.1 ≠ (1, q - 2) := by
            intro h; exact hne (Subtype.ext h)
          have h2' : ¬ (p.1 = (2,q-2) ∧ (0,(0:Fin 2)) = (1,(1:Fin 2))) := by
            intro h; exact absurd h.2 (by decide)
          have h3' : ¬ (p.1 = (3,q-2) ∧ (0,(0:Fin 2)) = (2,(1:Fin 2))) := by
            intro h; exact absurd h.2 (by decide)
          have h1' : ¬ (p.1 = (1,q-2) ∧ (0,(0:Fin 2)) = (0,(0:Fin 2))) := by
            intro h; exact hp1 h.1
          simp [typedLowerFlow2, hp1, h1', h2', h3', hc0]
        · intro hnot; exact absurd (Finset.mem_univ sp1) hnot
      rw [hcol]
      simp [typedTgtCap, ct0]
    · by_cases hc1 : c.1 = (1, (1 : Fin 2))
      · have hc : c = ct1 := Subtype.ext hc1
        subst hc
        have hcol : ∑ p : Src (f2List q), typedLowerFlow2 q 4 p ct1 = 5 := by
          rw [Finset.sum_eq_single sp2]
          · simp [typedLowerFlow2, sp2, ct1]
          · intro p _ hne
            have hp2 : p.1 ≠ (2, q - 2) := by
              intro h; exact hne (Subtype.ext h)
            have h1' : ¬ (p.1 = (1,q-2) ∧ (1,(1:Fin 2)) = (0,(0:Fin 2))) := by
              intro h; exact absurd h.2 (by decide)
            have h3' : ¬ (p.1 = (3,q-2) ∧ (1,(1:Fin 2)) = (2,(1:Fin 2))) := by
              intro h; exact absurd h.2 (by decide)
            have h2' : ¬ (p.1 = (2,q-2) ∧ (1,(1:Fin 2)) = (1,(1:Fin 2))) := by
              intro h; exact hp2 h.1
            simp [typedLowerFlow2, hp2, h1', h2', h3', hc1]
          · intro hnot; exact absurd (Finset.mem_univ sp2) hnot
        rw [hcol]
        simp [typedTgtCap, ct1, Paper28.count_f2_1 q h24]
      · by_cases hc2 : c.1 = (2, (1 : Fin 2))
        · have hc : c = ct2 := Subtype.ext hc2
          subst hc
          have hcol : ∑ p : Src (f2List q), typedLowerFlow2 q 4 p ct2 = 4 := by
            rw [Finset.sum_eq_single sp3]
            · simp [typedLowerFlow2, sp3, ct2]
            · intro p _ hne
              have hp3 : p.1 ≠ (3, q - 2) := by
                intro h; exact hne (Subtype.ext h)
              have h1' : ¬ (p.1 = (1,q-2) ∧ (2,(1:Fin 2)) = (0,(0:Fin 2))) := by
                intro h; exact absurd h.2 (by decide)
              have h2' : ¬ (p.1 = (2,q-2) ∧ (2,(1:Fin 2)) = (1,(1:Fin 2))) := by
                intro h; exact absurd h.2 (by decide)
              have h3' : ¬ (p.1 = (3,q-2) ∧ (2,(1:Fin 2)) = (2,(1:Fin 2))) := by
                intro h; exact hp3 h.1
              simp [typedLowerFlow2, hp3, h1', h2', h3', hc2]
            · intro hnot; exact absurd (Finset.mem_univ sp3) hnot
          rw [hcol]
          simp [typedTgtCap, ct2, Paper28.count_f2_2 q h24]
        · have hzero : ∑ p : Src (f2List q), typedLowerFlow2 q 4 p c = 0 := by
            apply Finset.sum_eq_zero
            intro p _
            unfold typedLowerFlow2
            have h1' : ¬ (p.1 = (1,q-2) ∧ c.1 = (0,(0:Fin 2))) := by
              intro h; exact hc0 h.2
            have h2' : ¬ (p.1 = (2,q-2) ∧ c.1 = (1,(1:Fin 2))) := by
              intro h; exact hc1 h.2
            have h3' : ¬ (p.1 = (3,q-2) ∧ c.1 = (2,(1:Fin 2))) := by
              intro h; exact hc2 h.2
            simp [h1', h2', h3']
          rw [hzero]
          exact Nat.zero_le _

lemma typedLowerFlow2_value_f2 (q : ℕ) (hq : 26 ≤ q) :
    bipFlowValue (P := Src (f2List q)) (C := TypTgt (f2List q)) (typedLowerFlow2 q 4) = 14 := by
  classical
  have h24 : 24 ≤ q := by omega
  let sp1 : Src (f2List q) := ⟨(1, q - 2), Paper28.mem_source_f2_1 q h24⟩
  let sp2 : Src (f2List q) := ⟨(2, q - 2), Paper28.mem_source_f2_2 q h24⟩
  let sp3 : Src (f2List q) := ⟨(3, q - 2), Paper28.mem_source_f2_3 q h24⟩
  let ct0 : TypTgt (f2List q) := ⟨(0, (0 : Fin 2)), by simpa using Paper28.mem_target_zero_f2 q⟩
  let ct1 : TypTgt (f2List q) := ⟨(1, (1 : Fin 2)), by simpa using Paper28.mem_target_one_f2 q⟩
  let ct2 : TypTgt (f2List q) := ⟨(2, (1 : Fin 2)), by simpa using Paper28.mem_target_two_f2 q⟩
  have hrow1 : ∀ p : Src (f2List q), p.1 = (1, q - 2) →
      (∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c) = 5 := by
    intro p hp
    have hrow : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 5 := by
      rw [Finset.sum_eq_single ct0]
      · simp [typedLowerFlow2, hp, ct0]
      · intro c _ hne
        have hc0 : c.1 ≠ (0, (0 : Fin 2)) := by intro h; exact hne (Subtype.ext h)
        have h12 : (1, q - 2) ≠ (2, q - 2) := by norm_num
        have h13 : (1, q - 2) ≠ (3, q - 2) := by norm_num
        simp [typedLowerFlow2, hp, h12, h13, hc0]
      · intro hnot; exact absurd (Finset.mem_univ ct0) hnot
    exact hrow
  have hrow2 : ∀ p : Src (f2List q), p.1 = (2, q - 2) →
      (∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c) = 5 := by
    intro p hp
    have hrow : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 5 := by
      rw [Finset.sum_eq_single ct1]
      · simp [typedLowerFlow2, hp, ct1]
      · intro c _ hne
        have hc1 : c.1 ≠ (1, (1 : Fin 2)) := by intro h; exact hne (Subtype.ext h)
        have h12 : (2, q - 2) ≠ (1, q - 2) := by norm_num
        have h23 : (2, q - 2) ≠ (3, q - 2) := by norm_num
        simp [typedLowerFlow2, hp, h12, h23, hc1]
      · intro hnot; exact absurd (Finset.mem_univ ct1) hnot
    exact hrow
  have hrow3 : ∀ p : Src (f2List q), p.1 = (3, q - 2) →
      (∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c) = 4 := by
    intro p hp
    have hrow : ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 4 := by
      rw [Finset.sum_eq_single ct2]
      · simp [typedLowerFlow2, hp, ct2]
      · intro c _ hne
        have hc2 : c.1 ≠ (2, (1 : Fin 2)) := by intro h; exact hne (Subtype.ext h)
        have h13 : (3, q - 2) ≠ (1, q - 2) := by norm_num
        have h23 : (3, q - 2) ≠ (2, q - 2) := by norm_num
        simp [typedLowerFlow2, hp, h13, h23, hc2]
      · intro hnot; exact absurd (Finset.mem_univ ct2) hnot
    exact hrow
  have hzero : ∀ p : Src (f2List q), p.1 ≠ (1, q - 2) → p.1 ≠ (2, q - 2) →
      p.1 ≠ (3, q - 2) → (∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c) = 0 := by
    intro p h1 h2 h3
    apply Finset.sum_eq_zero
    intro c _
    unfold typedLowerFlow2
    have h1' : ¬ (p.1 = (1, q - 2) ∧ c.1 = (0, (0 : Fin 2))) := fun h => h1 h.1
    have h2' : ¬ (p.1 = (2, q - 2) ∧ c.1 = (1, (1 : Fin 2))) := fun h => h2 h.1
    have h3' : ¬ (p.1 = (3, q - 2) ∧ c.1 = (2, (1 : Fin 2))) := fun h => h3 h.1
    simp [h1', h2', h3']
  unfold bipFlowValue
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : Src (f2List q) => p.1 = (1, q - 2) ∨ p.1 = (2, q - 2) ∨ p.1 = (3, q - 2))
    (f := fun p : Src (f2List q) => ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c)]
  have hsub : Finset.univ.filter (fun p : Src (f2List q) =>
      p.1 = (1, q - 2) ∨ p.1 = (2, q - 2) ∨ p.1 = (3, q - 2)) = {sp1, sp2, sp3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · right; right; exact Subtype.ext h
    · rintro (rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; rfl
  have hsp1 : sp1.1 = (1, q - 2) := rfl
  have hsp2 : sp2.1 = (2, q - 2) := rfl
  have hsp3 : sp3.1 = (3, q - 2) := rfl
  have hsp12 : sp1 ≠ sp2 := by
    intro h; have hv := congrArg Subtype.val h
    have := congrArg Prod.fst hv; norm_num at this
  have hsp13 : sp1 ≠ sp3 := by
    intro h; have hv := congrArg Subtype.val h
    have := congrArg Prod.fst hv; norm_num at this
  have hsp23 : sp2 ≠ sp3 := by
    intro h; have hv := congrArg Subtype.val h
    have := congrArg Prod.fst hv; norm_num at this
  rw [hsub, Finset.sum_insert (by simp [hsp12, hsp13]),
    Finset.sum_insert (by simp [hsp23]), Finset.sum_singleton,
    hrow1 sp1 hsp1, hrow2 sp2 hsp2, hrow3 sp3 hsp3]
  have hrest : ∑ p ∈ Finset.univ.filter (fun p : Src (f2List q) =>
      ¬ (p.1 = (1, q - 2) ∨ p.1 = (2, q - 2) ∨ p.1 = (3, q - 2))),
      ∑ c : TypTgt (f2List q), typedLowerFlow2 q 4 p c = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    push_neg at hp'
    exact hzero p hp'.1 hp'.2.1 hp'.2.2
  rw [hrest, add_zero]
  norm_num

/-- Paper 32, Proposition `prop:typed-wall` (unconditional): the typed
value-level matching value is 13 for F1 and 14 for F2 for every `q ≥ 26`. -/
theorem prop_typed_wall (q : ℕ) (hq : 26 ≤ q) :
    typedB q (f1List q) 5 0 = 13 ∧ typedB q (f2List q) 5 0 = 14 := by
  have hlam1 : ∀ a ∈ f1List q, 1 ≤ a ∧ a ≤ q - 1 := by
    intro a ha; simp [f1List] at ha; omega
  have hlam2 : ∀ a ∈ f2List q, 1 ≤ a ∧ a ≤ q - 1 := by
    intro a ha; simp [f2List] at ha; omega
  have hz1 : 5 + 0 = 20 - 1 - (f1List q).length := by
    rw [Paper28.f1_length]
  have hz2 : 5 + 0 = 21 - 1 - (f2List q).length := by
    rw [Paper28.f2_length]
  have hu1 := typedB_le_untyped q 20 (f1List q) 5 0 hlam1 hz1
  have hu2 := typedB_le_untyped q 21 (f2List q) 5 0 hlam2 hz2
  have hl1 : 13 ≤ typedB q (f1List q) 5 0 := by
    unfold typedB
    rw [← typedLowerFlow_value_f1 q hq]
    exact bipFlowValue_le_max _ _ _ (typedLowerFlow_isBipFlow_f1 q hq)
  have hl2 : 14 ≤ typedB q (f2List q) 5 0 := by
    unfold typedB
    rw [← typedLowerFlow2_value_f2 q hq]
    exact bipFlowValue_le_max _ _ _ (typedLowerFlow2_isBipFlow_f2 q hq)
  have hmw := Paper28.matchingwall
  have h1 := (hmw.1 q hq).1
  have h2 := (hmw.2.1 q hq).1
  constructor <;> omega

end Paper32
end NumericalSemigroup


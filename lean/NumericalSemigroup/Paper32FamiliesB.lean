import NumericalSemigroup.Paper32FamiliesBase

/-!
# Paper 32 families B: loop-star, scalar lifting and the e3 family

This module continues `Paper32FamiliesBase` (the repaired m3 draft) and
proves the declarations for `lem:scalar-lift`, `thm:loop-star` and
`thm:e3-family` of `papers/wilf-etame-matching.tex`.
-/

namespace NumericalSemigroup
namespace Paper32Families

open Classical
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## Parity helpers -/

lemma mod2_succ_even {j : ℕ} (h : j % 2 = 0) : (j + 1) % 2 = 1 := by
  rw [Nat.add_mod, h]

lemma mod2_succ_odd {j : ℕ} (h : j % 2 ≠ 0) : (j + 1) % 2 = 0 := by
  have hlt : j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h1 : j % 2 = 1 := by omega
  rw [Nat.add_mod, h1]

lemma mod2_pred_even {m : ℕ} (hm4 : 4 ≤ m) (hm : m % 2 = 0) : (m - 1) % 2 = 1 := by
  have h : m = (m - 1) + 1 := by omega
  have hlt : (m - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hmod : m % 2 = ((m - 1) % 2 + 1) % 2 := by
    calc m % 2 = ((m - 1) + 1) % 2 := by rw [← h]
      _ = ((m - 1) % 2 + 1 % 2) % 2 := Nat.add_mod _ _ _
      _ = ((m - 1) % 2 + 1) % 2 := by norm_num
  rw [hmod] at hm
  omega

lemma mod2_pred_odd {r : ℕ} (hr : r % 2 = 1) : (r - 1) % 2 = 0 := by
  have h : r = (r - 1) + 1 := by omega
  have hmod : r % 2 = ((r - 1) % 2 + 1) % 2 := by
    calc r % 2 = ((r - 1) + 1) % 2 := by rw [← h]
      _ = ((r - 1) % 2 + 1 % 2) % 2 := Nat.add_mod _ _ _
      _ = ((r - 1) % 2 + 1) % 2 := by norm_num
  rw [hmod] at hr
  have hlt : (r - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

lemma mod2_one_add_even {j : ℕ} (h : j % 2 = 0) : (1 + j) % 2 = 1 := by
  rw [Nat.add_comm 1 j]; exact mod2_succ_even h

lemma mod2_one_add_odd {j : ℕ} (h : j % 2 ≠ 0) : (1 + j) % 2 = 0 := by
  rw [Nat.add_comm 1 j]; exact mod2_succ_odd h

lemma mod2_two_mul_add_one (i : ℕ) : (2 * i + 1) % 2 = 1 := by
  have h1 : (2 * i + 1) % 2 = ((2 * i) % 2 + 1 % 2) % 2 := Nat.add_mod _ _ _
  have h2 : (2 * i) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod]
  rw [h1, h2]

/-! ## The loop-star special Kunz vector -/

/-- The loop-star Kunz vector `k` of `thm:loop-star`:
`k_1 = c`, `k_i = 2c` for even `2 ≤ i ≤ m - 2`, `k_i = 3c` for odd `3 ≤ i ≤ m - 1`. -/
def kLoop (m c i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 then c
  else if i < m ∧ i % 2 = 0 then 2 * c
  else if i < m then 3 * c
  else 0

@[simp] lemma kLoop_zero (m c : ℕ) : kLoop m c 0 = 0 := by simp [kLoop]
@[simp] lemma kLoop_one (m c : ℕ) : kLoop m c 1 = c := by simp [kLoop]

lemma kLoop_even {m c i : ℕ} (hi1 : 1 < i) (him : i < m) (hev : i % 2 = 0) :
    kLoop m c i = 2 * c := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [kLoop, h0, h1, him, hev]

lemma kLoop_odd {m c i : ℕ} (hi1 : 1 < i) (him : i < m) (hod : i % 2 ≠ 0) :
    kLoop m c i = 3 * c := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have hnot : ¬ (i < m ∧ i % 2 = 0) := fun h => hod h.2
  unfold kLoop
  rw [if_neg h0, if_neg h1, if_neg hnot, if_pos him]

lemma kLoop_le (m c i : ℕ) : kLoop m c i ≤ 3 * c := by
  unfold kLoop
  split_ifs <;> omega

lemma kLoop_ge_two {m c i : ℕ} (hi2 : 2 ≤ i) (him : i < m) :
    2 * c ≤ kLoop m c i := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  unfold kLoop
  rw [if_neg h0, if_neg h1]
  by_cases hcond : i < m ∧ i % 2 = 0
  · rw [if_pos hcond]
  · rw [if_neg hcond, if_pos him]
    omega

lemma kLoop_ge_c {m c i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    c ≤ kLoop m c i := by
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · subst h
    simp [kLoop]
  · have := kLoop_ge_two (m := m) (c := c) (by omega) him
    omega

lemma kLoop_pos {m c i : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hc : 1 ≤ c) :
    1 ≤ kLoop m c i := by
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · subst h
    simp [kLoop]
    omega
  · have := kLoop_ge_two (m := m) (c := c) (by omega) him
    omega

/-- The loop-star vector is a valid special Kunz vector of depth `3c`. -/
theorem isSpecialKunz_kLoop (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    IsValidSpecialKunz m (3 * c) (kLoop m c) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · have h2 : 1 < m - 1 := by omega
    have hm1 : m - 1 < m := by omega
    have hod : (m - 1) % 2 ≠ 0 := by
      rw [mod2_pred_even hm heven]; norm_num
    exact kLoop_odd h2 hm1 hod
  · intro i hi1 him
    exact kLoop_pos hi1 him hc
  · intro i hi1 him
    exact kLoop_le m c i
  · intro i j hi1 him hj1 hjm hr
    by_cases hlt : i + j < m
    · have hmod : (i + j) % m = i + j := Nat.mod_eq_of_lt hlt
      have heps : ¬ (m ≤ i + j) := by omega
      rw [hmod, if_neg heps]
      by_cases hi : i = 1
      · subst hi
        by_cases hj : j = 1
        · subst hj
          have hk2 : kLoop m c 2 = 2 * c :=
            kLoop_even (m := m) (c := c) (by omega) (by omega) (by decide)
          rw [hk2, kLoop_one]
          omega
        · have hj2 : 2 ≤ j := by omega
          by_cases hej : j % 2 = 0
          · have hk1j : kLoop m c (1 + j) = 3 * c := by
              apply kLoop_odd (m := m) (c := c) (by omega) (by omega)
              rw [mod2_one_add_even hej]; norm_num
            have hkj : kLoop m c j = 2 * c := kLoop_even (by omega) hjm hej
            rw [hk1j, kLoop_one, hkj]
            omega
          · have hk1j : kLoop m c (1 + j) = 2 * c := by
              apply kLoop_even (m := m) (c := c) (by omega) (by omega)
              exact mod2_one_add_odd hej
            have hkj : kLoop m c j = 3 * c := kLoop_odd (by omega) hjm hej
            rw [hk1j, kLoop_one, hkj]
            omega
      · have hi2 : 2 ≤ i := by omega
        have hpi := kLoop_ge_two (m := m) (c := c) hi2 him
        have hpj := kLoop_ge_c (m := m) (c := c) hj1 hjm
        have hle := kLoop_le m c (i + j)
        omega
    · have hne : i + j ≠ m := by
        intro heq
        exact hr (by rw [heq, Nat.mod_self])
      have hgt : m < i + j := by omega
      have heps : m ≤ i + j := by omega
      rw [if_pos heps]
      have hi2 : 2 ≤ i := by
        by_contra hcon
        have hi_eq : i = 1 := by omega
        omega
      have hj2 : 2 ≤ j := by
        by_contra hcon
        have hj_eq : j = 1 := by omega
        omega
      have hpi := kLoop_ge_two (m := m) (c := c) hi2 him
      have hpj := kLoop_ge_two (m := m) (c := c) hj2 hjm
      have hle := kLoop_le m c ((i + j) % m)
      omega

/-! ## The loop-star edge set, vertex set, target set and matching number -/

/-- The even leaves `{2, 4, …, m - 2}`. -/
def evenLeaves (m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (m - 2)).filter (fun j => j % 2 = 0)

/-- The loop-star edge set `{{1,1}} ∪ {{1,j} : j even, 2 ≤ j ≤ m-2}`,
written with oriented pairs `(1, j)`. -/
noncomputable def loopStarEdges (m : ℕ) : Finset (ℕ × ℕ) :=
  insert (1, 1) ((evenLeaves m).image (fun j => (1, j)))

/-- The loop-star target set `{2} ∪ {3, 5, …, m - 1}`. -/
def loopStarTargets (m : ℕ) : Finset ℕ :=
  insert 2 ((Finset.Icc 3 (m - 1)).filter (fun r => r % 2 = 1))

/-- Vertex set of the abstract Kunz graph. -/
noncomputable def kVertices (m : ℕ) (k : ℕ → ℕ) : Finset ℕ :=
  (kEdgeSet m k).biUnion ep

theorem kEdgeSet_kLoop (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    kEdgeSet m (kLoop m c) = loopStarEdges m := by
  ext p
  rcases p with ⟨a, b⟩
  rw [mem_kEdgeSet]
  simp only [Prod.fst, Prod.snd]
  constructor
  · rintro ⟨h1, h2, h3, hr, heq⟩
    have ha : a = 1 := by
      by_contra hne
      have h2le : 2 ≤ a := by omega
      have ham : a < m := by omega
      have hpi := kLoop_ge_two (m := m) (c := c) h2le ham
      have hpj := kLoop_ge_two (m := m) (c := c) (by omega) h3
      have hle := kLoop_le m c ((a + b) % m)
      have heps : 0 ≤ (if m ≤ a + b then (1 : ℕ) else 0) := Nat.zero_le _
      omega
    subst ha
    by_cases hb1 : b = 1
    · subst hb1
      simp [loopStarEdges]
    · have hb2 : 2 ≤ b := by omega
      by_cases heb : b % 2 = 0
      · have hbm2 : b ≤ m - 2 := by
          have hble : b ≤ m - 1 := by omega
          rcases Nat.eq_or_lt_of_le hble with hEq | hLt
          · have hodd : (m - 1) % 2 = 1 := mod2_pred_even hm heven
            rw [hEq] at heb; omega
          · omega
        have hbLeaves : b ∈ evenLeaves m := by
          rw [evenLeaves, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hb2, hbm2⟩, heb⟩
        rw [loopStarEdges]
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨b, hbLeaves, rfl⟩
      · exfalso
        have hbodd : b % 2 ≠ 0 := heb
        have hb3 : 3 ≤ b := by omega
        have hbm3 : b ≤ m - 3 := by
          have hble : b ≤ m - 1 := by omega
          rcases Nat.eq_or_lt_of_le hble with hEq | hLt
          · exfalso
            apply hr
            rw [hEq, show 1 + (m - 1) = m by omega, Nat.mod_self]
          · have hbm2 : b ≤ m - 2 := by omega
            have hevenm2 : (m - 2) % 2 = 0 := by
              have h : m = (m - 2) + 2 := by omega
              have hcalc : m % 2 = ((m - 2) % 2 + 2) % 2 := by
                calc m % 2 = ((m - 2) + 2) % 2 := by rw [← h]
                  _ = ((m - 2) % 2 + 2 % 2) % 2 := Nat.add_mod _ _ _
                  _ = ((m - 2) % 2 + 2) % 2 := by norm_num
              rw [hcalc] at heven
              have hlt : (m - 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
              omega
            have hne2 : b ≠ m - 2 := by
              intro hEq2
              rw [hEq2] at hbodd
              exact hbodd hevenm2
            omega
        have hsum_lt : 1 + b < m := by omega
        have hmod : (1 + b) % m = 1 + b := Nat.mod_eq_of_lt hsum_lt
        have heps : ¬ (m ≤ 1 + b) := by omega
        rw [hmod, if_neg heps] at heq
        have hk1b : kLoop m c (1 + b) = 2 * c :=
          kLoop_even (m := m) (c := c) (by omega) hsum_lt (mod2_one_add_odd hbodd)
        have hkb : kLoop m c b = 3 * c := kLoop_odd (by omega) h3 hbodd
        rw [hk1b, kLoop_one, hkb] at heq
        omega
  · intro hp
    rw [loopStarEdges, Finset.mem_insert] at hp
    rcases hp with h11 | himg
    · have ha1 : a = 1 := congrArg Prod.fst h11
      have hb1 : b = 1 := congrArg Prod.snd h11
      subst ha1
      subst hb1
      refine ⟨by decide, by decide, by omega, ?_, ?_⟩
      · show (1 + 1) % m ≠ 0
        rw [show (1 + 1 : ℕ) = 2 by decide, Nat.mod_eq_of_lt (by omega)]
        norm_num
      · show kLoop m c ((1 + 1) % m) =
          kLoop m c 1 + kLoop m c 1 + (if m ≤ 1 + 1 then 1 else 0)
        rw [show (1 + 1 : ℕ) = 2 by decide, Nat.mod_eq_of_lt (by omega)]
        have heps : ¬ (m ≤ 1 + 1) := by omega
        rw [if_neg heps]
        have hk2 : kLoop m c 2 = 2 * c :=
          kLoop_even (m := m) (c := c) (by omega) (by omega) (by decide)
        rw [hk2, kLoop_one]
        omega
    · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp himg
      have ha1 : a = 1 := (congrArg Prod.fst hjeq).symm
      have hbj : b = j := (congrArg Prod.snd hjeq).symm
      rw [ha1, hbj]
      rw [evenLeaves, Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨⟨hj2, hjm2⟩, hej⟩ := hj
      refine ⟨by decide, by omega, by omega, ?_, ?_⟩
      · show (1 + j) % m ≠ 0
        have hsum_lt : 1 + j < m := by omega
        rw [Nat.mod_eq_of_lt hsum_lt]
        omega
      · show kLoop m c ((1 + j) % m) =
          kLoop m c 1 + kLoop m c j + (if m ≤ 1 + j then 1 else 0)
        have hsum_lt : 1 + j < m := by omega
        rw [Nat.mod_eq_of_lt hsum_lt]
        have heps : ¬ (m ≤ 1 + j) := by omega
        rw [if_neg heps]
        have hk1j : kLoop m c (1 + j) = 3 * c :=
          kLoop_odd (m := m) (c := c) (by omega) hsum_lt (by rw [mod2_one_add_even hej]; norm_num)
        have hkj : kLoop m c j = 2 * c :=
          kLoop_even (m := m) (c := c) (by omega) (by omega) hej
        rw [hk1j, kLoop_one, hkj]
        omega

theorem kTargets_kLoop (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    kTargets m (kLoop m c) = loopStarTargets m := by
  have hEdge := kEdgeSet_kLoop m c hm heven hc
  unfold kTargets
  rw [hEdge]
  unfold loopStarEdges loopStarTargets
  rw [Finset.image_insert]
  dsimp only
  have h1 : (1 + 1) % m = 2 := by
    rw [show (1 + 1 : ℕ) = 2 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [h1, Finset.image_image]
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, evenLeaves,
    Function.comp_apply, Prod.fst, Prod.snd]
  constructor
  · rintro ⟨j, ⟨⟨hj2, hjm2⟩, hej⟩, hEq⟩
    have hsum_lt : 1 + j < m := by omega
    rw [Nat.mod_eq_of_lt hsum_lt] at hEq
    constructor
    · constructor <;> omega
    · rw [← hEq]
      exact mod2_one_add_even hej
  · rintro ⟨⟨hr3, hrm1⟩, hod⟩
    refine ⟨r - 1, ⟨⟨by omega, by omega⟩, mod2_pred_odd hod⟩, ?_⟩
    have hsum : 1 + (r - 1) = r := by omega
    rw [hsum, Nat.mod_eq_of_lt (by omega)]

theorem kVertices_kLoop (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    kVertices m (kLoop m c) = insert 1 (evenLeaves m) := by
  unfold kVertices
  rw [kEdgeSet_kLoop m c hm heven hc]
  unfold loopStarEdges
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, ep,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hx⟩
    rcases hp with rfl | ⟨j, hj, rfl⟩
    · left; simpa using hx
    · rcases hx with rfl | rfl
      · left; rfl
      · right; exact hj
  · intro hx
    rcases hx with rfl | hj
    · exact ⟨(1, 1), Or.inl rfl, by simp [ep]⟩
    · exact ⟨(1, x), Or.inr ⟨x, hj, rfl⟩, Or.inr rfl⟩

/-- The loop-star edge count: `kTargets` has `m/2` elements. -/
theorem card_loopStarTargets (m : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) :
    (loopStarTargets m).card = m / 2 := by
  unfold loopStarTargets
  have h2not : (2 : ℕ) ∉ (Finset.Icc 3 (m - 1)).filter (fun r => r % 2 = 1) := by
    simp
  rw [Finset.card_insert_of_notMem h2not]
  have hS : (Finset.Icc 3 (m - 1)).filter (fun r => r % 2 = 1) =
      (Finset.Ico 1 (m / 2)).image (fun i => 2 * i + 1) := by
    have hm2 : m = 2 * (m / 2) := by omega
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hr3, hrm1⟩, hod⟩
      refine ⟨r / 2, ⟨?_, ?_⟩, ?_⟩
      · have := Nat.div_add_mod r 2
        omega
      · have := Nat.div_add_mod r 2
        omega
      · have := Nat.div_add_mod r 2
        omega
    · rintro ⟨i, ⟨hi1, hih⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, mod2_two_mul_add_one i⟩
  rw [hS, Finset.card_image_of_injOn (f := fun i => 2 * i + 1)]
  · simp
    omega
  · intro a _ b _ hab
    dsimp only at hab
    omega

/-- Matching number of the loop-star graph is `2`. -/
theorem kMatchingNum_kLoop (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    kMatchingNum m (kLoop m c) = 2 := by
  unfold kMatchingNum
  rw [kEdgeSet_kLoop m c hm heven hc]
  apply le_antisymm
  · apply matchNum_le
    intro M hM
    have hsingle : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 = e2 := by
      intro e1 he1 e2 he2
      by_contra hne
      have hdisj := hM.2 e1 he1 e2 he2 hne
      have hsub1 := hM.1 he1
      have hsub2 := hM.1 he2
      unfold loopStarEdges at hsub1 hsub2
      rw [Finset.mem_insert] at hsub1 hsub2
      have hcoord : ∀ e ∈ M, e.1 = 1 := by
        intro e he
        have hse := hM.1 he
        unfold loopStarEdges at hse
        rw [Finset.mem_insert] at hse
        rcases hse with rfl | himg
        · rfl
        · rw [Finset.mem_image] at himg
          obtain ⟨j, _, rfl⟩ := himg
          rfl
      have h1e1 : (1 : ℕ) ∈ ep e1 := by rw [← hcoord e1 he1]; simp [ep]
      have h1e2 : (1 : ℕ) ∈ ep e2 := by rw [← hcoord e2 he2]; simp [ep]
      exact Finset.disjoint_left.mp hdisj h1e1 h1e2
    have hcov : covIdx M ≤ 2 := by
      by_cases hMempty : M = ∅
      · rw [hMempty]; simp [covIdx]
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hMempty
        have hMeq : M = {e} := by
          ext x
          constructor
          · intro hx; exact Finset.mem_singleton.mpr (hsingle x hx e he)
          · intro hx; rw [Finset.mem_singleton] at hx; rwa [hx]
        rw [hMeq]
        have hcov_e : covIdx {e} = (ep e).card := by simp [covIdx]
        rw [hcov_e]
        have hcard : (ep e).card ≤ 2 := by
          unfold ep
          exact Finset.card_le_two
        exact hcard
    exact hcov
  · have hmem2 : (2 : ℕ) ∈ evenLeaves m := by
      rw [evenLeaves, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by decide⟩
    have hM : IsMatch (loopStarEdges m) {(1, 2)} := by
      constructor
      · intro e he
        rw [Finset.mem_singleton] at he
        rw [he]
        unfold loopStarEdges
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨2, hmem2, rfl⟩
      · intro e1 he1 e2 he2 hne
        rw [Finset.mem_singleton] at he1 he2
        rw [he1, he2] at hne
        exact absurd rfl hne
    have hle := le_matchNum hM
    have hcov : covIdx ({(1, 2)} : Finset (ℕ × ℕ)) = 2 := by
      simp [covIdx, ep]
    rw [hcov] at hle
    exact hle

/-- `thm:loop-star`: the loop-star special Kunz vector of depth `3c` has exactly
the stated edges, vertex set, `e = |X ∩ D| = m/2`, `vm = 2` and margin zero. -/
theorem thm_loop_star (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    IsValidSpecialKunz m (3 * c) (kLoop m c) ∧
    kEdgeSet m (kLoop m c) = loopStarEdges m ∧
    kVertices m (kLoop m c) = insert 1 (evenLeaves m) ∧
    (kTargets m (kLoop m c)).card = m / 2 ∧
    kE m (kLoop m c) = m / 2 ∧
    kMatchingNum m (kLoop m c) = 2 ∧
    kMargin m (kLoop m c) = 0 := by
  have hval := isSpecialKunz_kLoop m c hm heven hc
  have hEdge := kEdgeSet_kLoop m c hm heven hc
  have hVert := kVertices_kLoop m c hm heven hc
  have hTarg := kTargets_kLoop m c hm heven hc
  have hcard : (kTargets m (kLoop m c)).card = m / 2 := by
    rw [hTarg]; exact card_loopStarTargets m hm heven
  have hvm := kMatchingNum_kLoop m c hm heven hc
  have hE : kE m (kLoop m c) = m / 2 := by
    unfold kE
    omega
  have hmarg : kMargin m (kLoop m c) = 0 := by
    unfold kMargin
    rw [hE, hvm, hcard]
    ring
  exact ⟨hval, hEdge, hVert, hcard, hE, hvm, hmarg⟩

end Paper32Families
end NumericalSemigroup

import NumericalSemigroup.Paper16M4Family

open scoped BigOperators

namespace Paper16

lemma family_sumset {a : ℕ} (ha : 0 < a) :
    sumset (familyU a) = Finset.Icc 2 (2 * a) := by
  ext x
  rw [mem_sumset]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hu' := Finset.mem_Icc.mp hu
    have hv' := Finset.mem_Icc.mp hv
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro hx
    have hx' := Finset.mem_Icc.mp hx
    by_cases hxa : x ≤ a + 1
    · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ha⟩, x - 1, ?_, by omega⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine ⟨x - a, ?_, a, Finset.mem_Icc.mpr ⟨ha, le_rfl⟩, by omega⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma family_V (a b : ℕ) :
    V (a + b) (familyU a) = Finset.Icc (a + 1) (a + b) := by
  ext i
  simp only [V, familyU, Finset.mem_sdiff, Finset.mem_Icc]
  omega

lemma family_alpha {a b : ℕ} (ha : 0 < a) :
    alphaCount (a + b) (familyU a) = min a b := by
  unfold alphaCount
  rw [family_V, family_sumset ha]
  have hset : Finset.Icc (a + 1) (a + b) ∩ Finset.Icc 2 (2 * a) =
      Finset.Icc (a + 1) (a + min a b) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    omega
  rw [hset, Nat.card_Icc]
  omega

lemma family_card_U (a : ℕ) : (familyU a).card = a := by
  simp [familyU, Nat.card_Icc]

/-- `prop:depth2W0`, evaluated through the depth-two dictionary. -/
theorem family_w0Formula {a b : ℕ} (ha : 0 < a) :
    w0Formula (a + b) 0 (familyU a) =
      if b ≤ a then (a : ℤ) ^ 2 + a - 2 * b else (a : ℤ) * (a - 1) := by
  rw [w0Formula, family_alpha ha, family_card_U]
  by_cases hab : b ≤ a
  · rw [if_pos hab, min_eq_right hab]
    push_cast
    ring
  · rw [if_neg hab, min_eq_left (by omega)]
    push_cast
    ring

/-- The comparability pairs counted in `prop:depth2comp`. -/
def familyE (a b : ℕ) : ℕ :=
  ((Finset.Icc 1 a ×ˢ Finset.Icc 1 b).filter (fun p => p.2 ≤ p.1)).card

/-- Ordered representations in the family are in bijection with its strict
comparabilities via `(u,v) ↦ (u,u+v-a)`. -/
theorem orderedReps_family (a b : ℕ) :
    orderedReps (a + b) (familyU a) = familyE a b := by
  unfold orderedReps familyE
  rw [family_V]
  simp only [familyU]
  apply Finset.card_nbij'
    (fun p : ℕ × ℕ => (p.1, p.1 + p.2 - a))
    (fun p : ℕ × ℕ => (p.1, a + p.2 - p.1))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp
    apply Prod.ext <;> dsimp <;> omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp
    apply Prod.ext <;> dsimp <;> omega

/-- Arithmetic form of `thm:depth2mu` for the explicit family. -/
theorem family_muFormula (a b : ℕ) :
    muFormula (a + b + 1) (a + b) (familyU a) =
      ((a + b + 1 : ℕ) : ℤ) - 2 - (familyE a b : ℤ) := by
  unfold muFormula
  rw [orderedReps_family]

/-- The number of comparabilities as a sum over the second coordinate. -/
lemma familyE_eq_sum (a b : ℕ) :
    familyE a b = ∑ j ∈ Finset.Icc 1 b, if j ≤ a then a + 1 - j else 0 := by
  unfold familyE
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  rw [← Finset.card_filter]
  by_cases hja : j ≤ a
  · rw [if_pos hja]
    have hset : (Finset.Icc 1 a).filter (fun i => j ≤ i) = Finset.Icc j a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset, Nat.card_Icc]
  · rw [if_neg hja]
    have hset : (Finset.Icc 1 a).filter (fun i => j ≤ i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
        iff_false]
      omega
    rw [hset]
    simp

/-- A reflection evaluates `∑ k < b, (a-k)` when `b ≤ a`. -/
lemma twice_sum_range_sub {a b : ℕ} (hab : b ≤ a) :
    2 * (∑ k ∈ Finset.range b, (a - k)) = b * (2 * a - b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb : b ≤ a := by omega
    have ih' := ih hb
    rw [Finset.sum_range_succ]
    have hnew : 2 * a - (b + 1) + 1 = 2 * a - b := by omega
    rw [hnew]
    have hold : 2 * a - b + 1 = (2 * a - b) + 1 := by omega
    rw [hold] at ih'
    have hCD : 2 * a - b = (a - b) + a := by omega
    have hab' : a - b + b = a := Nat.sub_add_cancel hb
    nlinarith [ih']

lemma twice_familyE {a b : ℕ} (hab : b ≤ a) :
    2 * familyE a b = b * (2 * a - b + 1) := by
  rw [familyE_eq_sum]
  have hsum : (∑ j ∈ Finset.Icc 1 b, if j ≤ a then a + 1 - j else 0) =
      ∑ k ∈ Finset.range b, (a - k) := by
    have hIcc : Finset.Icc 1 b = Finset.Ico 1 (b + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [show 1 + k ≤ a by omega]
    omega
  rw [hsum, twice_sum_range_sub hab]

lemma twice_familyE_of_lt {a b : ℕ} (hab : a < b) :
    2 * familyE a b = a * (a + 1) := by
  rw [familyE_eq_sum]
  have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  have hzero : ∀ j ∈ Finset.Icc 1 b, j ∉ Finset.Icc 1 a →
      (if j ≤ a then a + 1 - j else 0) = 0 := by
    intro j hj hja
    have hj' := Finset.mem_Icc.mp hj
    simp only [Finset.mem_Icc] at hja
    have hgt : ¬j ≤ a := by omega
    simp [hgt]
  rw [← Finset.sum_subset hsub hzero]
  have hsum : (∑ j ∈ Finset.Icc 1 a, if j ≤ a then a + 1 - j else 0) =
      ∑ k ∈ Finset.range a, (a - k) := by
    have hIcc : Finset.Icc 1 a = Finset.Ico 1 (a + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [show 1 + k ≤ a by omega]
    omega
  rw [hsum, twice_sum_range_sub (le_rfl : a ≤ a)]
  congr 1
  omega

end Paper16

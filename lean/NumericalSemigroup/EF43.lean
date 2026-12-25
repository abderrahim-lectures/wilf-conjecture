import NumericalSemigroup.Basic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-!
# Refutation of Eliahou–Fromentin Conjecture 4.3

For every integer `m ≥ 10`, the numerical semigroup
`S_m = ⟨m, m+2, m+3⟩_{3m+2} = ⟨m, m+2, m+3⟩ ∪ [3m+2, ∞)`
satisfies `q = 4`, `ρ = m−2`, `|P ∩ L| = 3`, profile `(1,2,0)`,
`(α₀, α₁, α₂, α₃, α₄) = (1, 0, 2, 3, 3)` and `W₀ = m − 5`; hence

  `W₀(S_m) − ρ(S_m) = −3 < −1 = −C(3,3)`,

while every semigroup satisfying conditions (1)–(3) of Eliahou–Fromentin's
Conjecture 4.3 (arXiv:1710.03623) has `W₀ − ρ = −C(n,3)` with `n = |P ∩ L|`.
For `n = 3` this is `−1`; since `−3 < −1`, the minimum of `W₀ − ρ` over
semigroups with `q = 4` and `|P ∩ L| = 3` is strictly below `−C(3,3)` and is not
attained at those configurations.  So Conjecture 4.3 is false.
(Conjecture 4.2, `W₀ ≥ −C(n,3)`, is not refuted: here `W₀ = m − 5 ≥ 5`.)
-/

namespace NumericalSemigroup

open scoped BigOperators

/-- The 11 elements of `⟨m, m+2, m+3⟩` below the conductor `3m+2` (for `m ≥ 10`). -/
def EF43Below (m : ℕ) (n : ℕ) : Prop :=
  n = 0 ∨ n = m ∨ n = m + 2 ∨ n = m + 3 ∨ n = 2 * m ∨ n = 2 * m + 2 ∨
    n = 2 * m + 3 ∨ n = 2 * m + 4 ∨ n = 2 * m + 5 ∨ n = 2 * m + 6 ∨ n = 3 * m

lemma ef43_below_lt {m n : ℕ} (hm : 10 ≤ m) (h : EF43Below m n) : n < 3 * m + 2 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma ef43_not_below_three_m_add_one {m : ℕ} (hm : 10 ≤ m) : ¬ EF43Below m (3 * m + 1) := by
  rintro (h | h | h | h | h | h | h | h | h | h | h) <;> omega

lemma ef43_below_ge {m n : ℕ} (h : EF43Below m n) : n = 0 ∨ m ≤ n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma ef43_below_closed {m : ℕ} (hm : 10 ≤ m) :
    ∀ x, EF43Below m x → ∀ y, EF43Below m y →
      EF43Below m (x + y) ∨ 3 * m + 2 ≤ x + y := by
  intro x hx y hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [EF43Below] <;> omega

/-- Carrier of `S_m = ⟨m, m+2, m+3⟩ ∪ [3m+2, ∞)`: the eleven elements below
the conductor plus all integers from `3m+2` onwards. -/
def EF43Carrier (m : ℕ) : Set ℕ :=
  {n | EF43Below m n ∨ 3 * m + 2 ≤ n}

/-- The numerical semigroup `S_m = ⟨m, m+2, m+3⟩ ∪ [3m+2, ∞)`. -/
def EF43S (m : ℕ) (hm : 10 ≤ m) : NS where
  carrier := EF43Carrier m
  zero_mem := by simp [EF43Carrier, EF43Below]
  add_mem := by
    intro a b ha hb
    simp only [EF43Carrier, Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact ef43_below_closed hm a ha b hb
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio (3 * m + 2))
    intro n hn
    simp only [Set.mem_ofPred_eq, EF43Carrier] at hn ⊢
    exact Nat.lt_of_not_ge (fun hge => hn (Or.inr hge))
  exists_gap := ⟨3 * m + 1, by
    simp only [Set.mem_ofPred_eq, EF43Carrier]
    rintro (h | h)
    · exact ef43_not_below_three_m_add_one hm h
    · omega⟩

lemma ef43_mem_iff {m : ℕ} (hm : 10 ≤ m) {n : ℕ} :
    n ∈ EF43S m hm ↔ EF43Below m n ∨ 3 * m + 2 ≤ n := Iff.rfl

/-- `n` is a nonnegative combination of the generators `m, m+2, m+3`. -/
def EF43Gen (m n : ℕ) : Prop :=
  ∃ k a b : ℕ, n = k * m + a * (m + 2) + b * (m + 3)

lemma ef43_below_to_gen {m n : ℕ} (h : EF43Below m n) : EF43Gen m n := by
  unfold EF43Below at h
  unfold EF43Gen
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, by ring⟩
  · exact ⟨1, 0, 0, by ring⟩
  · exact ⟨0, 1, 0, by ring⟩
  · exact ⟨0, 0, 1, by ring⟩
  · exact ⟨2, 0, 0, by ring⟩
  · exact ⟨1, 1, 0, by ring⟩
  · exact ⟨1, 0, 1, by ring⟩
  · exact ⟨0, 2, 0, by ring⟩
  · exact ⟨0, 1, 1, by ring⟩
  · exact ⟨0, 0, 2, by ring⟩
  · exact ⟨3, 0, 0, by ring⟩

lemma ef43_gen_to_below {m n : ℕ} (hm : 10 ≤ m) (h : EF43Gen m n)
    (hlt : n < 3 * m + 2) : EF43Below m n := by
  rcases h with ⟨k, a, b, rfl⟩
  have hsum : (k + a + b) * m + 2 * a + 3 * b < 3 * m + 2 := by
    have h1 : k * m + a * (m + 2) + b * (m + 3) =
        (k + a + b) * m + 2 * a + 3 * b := by ring
    omega
  have ht : k + a + b ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ k + a + b := by omega
    have hmul : 4 * m ≤ (k + a + b) * m := Nat.mul_le_mul_right m h4
    omega
  have hk : k ≤ 3 := by omega
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp [EF43Below] at * <;> omega

lemma ef43_mem_iff_generated {m n : ℕ} (hm : 10 ≤ m) :
    n ∈ EF43S m hm ↔ EF43Gen m n ∨ 3 * m + 2 ≤ n := by
  rw [ef43_mem_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (ef43_below_to_gen h)
    · exact Or.inr h
  · rintro (h | h)
    · by_cases hlt : n < 3 * m + 2
      · exact Or.inl (ef43_gen_to_below hm h hlt)
      · exact Or.inr (by omega)
    · exact Or.inr h

theorem ef43_carrier_eq_generated (m : ℕ) (hm : 10 ≤ m) :
    (EF43S m hm).carrier = {n : ℕ | EF43Gen m n ∨ 3 * m + 2 ≤ n} := by
  ext n
  change n ∈ EF43S m hm ↔ EF43Gen m n ∨ 3 * m + 2 ≤ n
  exact ef43_mem_iff_generated hm

lemma ef43_mult_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).mult = m := by
  apply le_antisymm
  · exact NS.mult_le (S := EF43S m hm) (x := m) (Or.inl (by simp [EF43Below])) (by omega)
  · have hmem : (EF43S m hm).mult ∈ EF43S m hm := NS.mult_mem (EF43S m hm)
    have hpos : 0 < (EF43S m hm).mult := NS.mult_pos (EF43S m hm)
    rcases (ef43_mem_iff hm).1 hmem with h | h
    · rcases ef43_below_ge h with h0 | hge
      · omega
      · exact hge
    · omega

lemma ef43_frob_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).frob = 3 * m + 1 := by
  apply le_antisymm
  · by_contra h
    have hge : 3 * m + 2 ≤ (EF43S m hm).frob := by omega
    exact absurd (Or.inr hge) (NS.frob_not_mem (EF43S m hm))
  · exact NS.le_frob (S := EF43S m hm) (by
      rintro (h | h)
      · exact ef43_not_below_three_m_add_one hm h
      · omega)

lemma ef43_conductor_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).conductor = 3 * m + 2 := by
  rw [NS.conductor, ef43_frob_eq hm]

lemma ef43_q_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).q = 4 := by
  unfold NS.q
  rw [ef43_conductor_eq hm, ef43_mult_eq hm]
  have h : 3 * m + 2 + m - 1 = 4 * m + 1 := by omega
  rw [h]
  exact Nat.div_eq_of_lt_le (k := 4) (n := m) (m := 4 * m + 1) (by omega) (by omega)

lemma ef43_rho_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).rho = m - 2 := by
  unfold NS.rho
  rw [ef43_q_eq hm, ef43_mult_eq hm, ef43_conductor_eq hm]
  omega


/-! ### The left part `L` -/

/-- The 11 elements of `L = S_m ∩ [0, 3m+2)`. -/
def EF43L (m : ℕ) : Finset ℕ :=
  {0, m, m + 2, m + 3, 2 * m, 2 * m + 2, 2 * m + 3, 2 * m + 4, 2 * m + 5, 2 * m + 6, 3 * m}

lemma ef43_mem_EF43L {m n : ℕ} : n ∈ EF43L m ↔ EF43Below m n := by
  simp only [EF43L, EF43Below, Finset.mem_insert, Finset.mem_singleton]

lemma ef43L_card {m : ℕ} (hm : 10 ≤ m) : (EF43L m).card = 11 := by
  unfold EF43L
  repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

lemma ef43_L_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).L = EF43L m := by
  ext n
  rw [NS.mem_L, ef43_conductor_eq hm]
  constructor
  · rintro ⟨hn, hlt⟩
    rcases (ef43_mem_iff hm).1 hn with h | h
    · exact ef43_mem_EF43L.2 h
    · omega
  · intro hn
    have h := ef43_mem_EF43L.1 hn
    exact ⟨Or.inl h, ef43_below_lt hm h⟩

lemma ef43_L_card {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).L.card = 11 := by
  rw [ef43_L_eq hm, ef43L_card hm]

/-! ### A helper for non-membership -/

lemma ef43_not_mem_of_below_false {m n : ℕ} (hm : 10 ≤ m)
    (h : ¬ EF43Below m n) (hlt : n < 3 * m + 2) : n ∉ EF43S m hm := by
  rw [ef43_mem_iff hm]
  rintro (h' | h')
  · exact h h'
  · omega

lemma ef43_mem_of_lt {m n : ℕ} (hm : 10 ≤ m) (hlt : n < 3 * m + 2) :
    n ∈ EF43S m hm ↔ EF43Below m n := by
  rw [ef43_mem_iff hm]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

/-! ### Primitives -/

lemma ef43_mem_ge_mult {m n : ℕ} (hm : 10 ≤ m) (hn : n ∈ EF43S m hm) (hpos : 0 < n) :
    m ≤ n := by
  rcases (ef43_mem_iff hm).1 hn with h | h
  · rcases ef43_below_ge h with h0 | hge
    · omega
    · exact hge
  · omega

lemma ef43_eq_zero_of_mem_lt_mult {m n : ℕ} (hm : 10 ≤ m)
    (hn : n ∈ EF43S m hm) (hlt : n < m) : n = 0 := by
  rcases (ef43_mem_iff hm).1 hn with h | h
  · rcases ef43_below_ge h with h0 | hge
    · exact h0
    · omega
  · omega

lemma ef43_isPrimitive_m {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).IsPrimitive m := by
  refine ⟨Or.inl (by simp [EF43Below]), by omega, ?_⟩
  intro y z hy hz hy0 hz0 hxyz
  have hy' := ef43_mem_ge_mult hm hy hy0
  have hz' := ef43_mem_ge_mult hm hz hz0
  omega

lemma ef43_isPrimitive_m_add_two {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).IsPrimitive (m + 2) := by
  refine ⟨Or.inl (by simp [EF43Below]), by omega, ?_⟩
  intro y z hy hz hy0 hz0 hxyz
  have hy' := ef43_mem_ge_mult hm hy hy0
  have hz' := ef43_mem_ge_mult hm hz hz0
  omega

lemma ef43_isPrimitive_m_add_three {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).IsPrimitive (m + 3) := by
  refine ⟨Or.inl (by simp [EF43Below]), by omega, ?_⟩
  intro y z hy hz hy0 hz0 hxyz
  have hy' := ef43_mem_ge_mult hm hy hy0
  have hz' := ef43_mem_ge_mult hm hz hz0
  omega

/-- A number that is explicitly a sum of two positive elements of `S_m` is not primitive. -/
lemma ef43_not_primitive_of_eq_sum {m x y z : ℕ} (hm : 10 ≤ m)
    (hy : y ∈ EF43S m hm) (hz : z ∈ EF43S m hm) (hy0 : 0 < y) (hz0 : 0 < z)
    (h : x = y + z) : ¬ (EF43S m hm).IsPrimitive x := by
  rintro ⟨-, -, hprim⟩
  exact hprim y z hy hz hy0 hz0 h

lemma ef43_not_primitive_two_m {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (2 * m) :=
  ef43_not_primitive_of_eq_sum hm (x := 2 * m) (y := m) (z := m)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_two_m_add_two {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (2 * m + 2) :=
  ef43_not_primitive_of_eq_sum hm (x := 2 * m + 2) (y := m) (z := m + 2)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_two_m_add_three {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (2 * m + 3) :=
  ef43_not_primitive_of_eq_sum hm (x := 2 * m + 3) (y := m) (z := m + 3)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_two_m_add_four {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (2 * m + 4) :=
  ef43_not_primitive_of_eq_sum hm (x := 2 * m + 4) (y := m + 2) (z := m + 2)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_two_m_add_five {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (2 * m + 5) :=
  ef43_not_primitive_of_eq_sum hm (x := 2 * m + 5) (y := m + 2) (z := m + 3)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_two_m_add_six {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (2 * m + 6) :=
  ef43_not_primitive_of_eq_sum hm (x := 2 * m + 6) (y := m + 3) (z := m + 3)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m) (y := m) (z := 2 * m)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_two {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 2) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 2) (y := m) (z := 2 * m + 2)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_three {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 3) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 3) (y := m) (z := 2 * m + 3)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_four {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 4) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 4) (y := m + 2) (z := 2 * m + 2)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_five {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 5) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 5) (y := m + 2) (z := 2 * m + 3)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_six {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 6) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 6) (y := m + 3) (z := 2 * m + 3)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_seven {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 7) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 7) (y := m + 2) (z := 2 * m + 5)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_eight {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 8) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 8) (y := m + 3) (z := 2 * m + 5)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_three_m_add_nine {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (3 * m + 9) :=
  ef43_not_primitive_of_eq_sum hm (x := 3 * m + 9) (y := m + 3) (z := 2 * m + 6)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)

lemma ef43_not_primitive_four_m {m : ℕ} (hm : 10 ≤ m) :
    ¬ (EF43S m hm).IsPrimitive (4 * m) :=
  ef43_not_primitive_of_eq_sum hm (x := 4 * m) (y := m) (z := 3 * m)
    (Or.inl (by simp [EF43Below])) (Or.inl (by simp [EF43Below]))
    (by omega) (by omega) (by omega)


/-- `3m + r` with `10 ≤ r ≤ m−1` is primitive. -/
lemma ef43_isPrimitive_three_m_add {m r : ℕ} (hm : 10 ≤ m) (hr : 10 ≤ r) (hrm : r ≤ m - 1) :
    (EF43S m hm).IsPrimitive (3 * m + r) := by
  refine ⟨Or.inr (by omega), by omega, ?_⟩
  intro y z hy hz hy0 hz0 hxyz
  have hy' := ef43_mem_ge_mult hm hy hy0
  have hz' := ef43_mem_ge_mult hm hz hz0
  rcases (ef43_mem_iff hm).1 hy with hyb | hyge
  · rcases (ef43_mem_iff hm).1 hz with hzb | hzge
    · rcases hyb with h | h | h | h | h | h | h | h | h | h | h <;>
      rcases hzb with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      omega
    · omega
  · omega

/-- `4m + 1` is primitive. -/
lemma ef43_isPrimitive_four_m_add_one {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).IsPrimitive (4 * m + 1) := by
  refine ⟨Or.inr (by omega), by omega, ?_⟩
  intro y z hy hz hy0 hz0 hxyz
  have hy' := ef43_mem_ge_mult hm hy hy0
  have hz' := ef43_mem_ge_mult hm hz hz0
  rcases (ef43_mem_iff hm).1 hy with hyb | hyge
  · rcases (ef43_mem_iff hm).1 hz with hzb | hzge
    · rcases hyb with h | h | h | h | h | h | h | h | h | h | h <;>
      rcases hzb with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      omega
    · omega
  · omega

/-! ### The left primitives `P ∩ L` -/

lemma ef43_mem_Pleft {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Pleft ↔ x = m ∨ x = m + 2 ∨ x = m + 3 := by
  rw [NS.mem_Pleft, NS.mem_primitives]
  constructor
  · rintro ⟨hprim, hlt⟩
    have hxS : x ∈ EF43S m hm := hprim.1
    have hx0 : 0 < x := hprim.2.1
    have hlt' : x < 3 * m + 2 := by rwa [ef43_conductor_eq hm] at hlt
    have hxb : EF43Below m x := (ef43_mem_of_lt hm hlt').1 hxS
    rcases hxb with h | h | h | h | h | h | h | h | h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_two_m hm)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_two_m_add_two hm)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_two_m_add_three hm)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_two_m_add_four hm)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_two_m_add_five hm)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_two_m_add_six hm)
    · exact absurd (h ▸ hprim) (ef43_not_primitive_three_m hm)
  · rintro (h | h | h)
    · subst h
      exact ⟨ef43_isPrimitive_m hm, by rw [ef43_conductor_eq hm]; omega⟩
    · subst h
      exact ⟨ef43_isPrimitive_m_add_two hm, by rw [ef43_conductor_eq hm]; omega⟩
    · subst h
      exact ⟨ef43_isPrimitive_m_add_three hm, by rw [ef43_conductor_eq hm]; omega⟩

lemma ef43_Pleft_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).Pleft = {m, m + 2, m + 3} := by
  ext x
  rw [ef43_mem_Pleft hm]
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma ef43_Pleft_card {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).Pleft.card = 3 := by
  rw [ef43_Pleft_eq hm]
  rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega)]
  simp

/-! ### Level 4: interval and primitives -/

lemma ef43_inLevel_four {m x : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).inLevel 4 x ↔ 3 * m + 2 ≤ x ∧ x < 4 * m + 2 := by
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

lemma ef43_mem_Plevel_four {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Plevel 4 ↔
      (∃ r, 10 ≤ r ∧ r ≤ m - 1 ∧ x = 3 * m + r) ∨ x = 4 * m + 1 := by
  rw [NS.mem_Plevel]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    have hprim' : (EF43S m hm).IsPrimitive x := (NS.mem_primitives).1 hprim
    have ⟨hge, hlt⟩ := (ef43_inLevel_four hm).1 hlev
    set r := x - 3 * m with hr
    have hxeq : x = 3 * m + r := by omega
    have hr2 : 2 ≤ r := by omega
    have hrm1 : r ≤ m + 1 := by omega
    by_cases hle9 : r ≤ 9
    · interval_cases r
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_two hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_three hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_four hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_five hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_six hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_seven hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_eight hm)
      · exact absurd (hxeq ▸ hprim') (ef43_not_primitive_three_m_add_nine hm)
    · by_cases hle : r ≤ m - 1
      · exact Or.inl ⟨r, by omega, hle, hxeq⟩
      · have hrx : r = m ∨ r = m + 1 := by omega
        rcases hrx with h | h
        · have hx4 : x = 4 * m := by omega
          exact absurd (hx4 ▸ hprim') (ef43_not_primitive_four_m hm)
        · exact Or.inr (by omega)
  · rintro (⟨r, hr10, hrm, rfl⟩ | rfl)
    · exact ⟨Or.inr (by omega), (ef43_inLevel_four hm).2 ⟨by omega, by omega⟩,
        (NS.mem_primitives).2 (ef43_isPrimitive_three_m_add hm hr10 hrm)⟩
    · exact ⟨Or.inr (by omega), (ef43_inLevel_four hm).2 ⟨by omega, by omega⟩,
        (NS.mem_primitives).2 (ef43_isPrimitive_four_m_add_one hm)⟩

lemma ef43_Plevel_four_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).Plevel 4 =
      (Finset.Icc 10 (m - 1)).image (fun r => 3 * m + r) ∪ {4 * m + 1} := by
  ext x
  rw [ef43_mem_Plevel_four hm]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro (⟨r, hr10, hrm, rfl⟩ | rfl)
    · exact Or.inl ⟨r, ⟨hr10, hrm⟩, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨r, ⟨hr10, hrm⟩, rfl⟩ | rfl)
    · exact Or.inl ⟨r, hr10, hrm, rfl⟩
    · exact Or.inr rfl

lemma ef43_p_four {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).p 4 = m - 9 := by
  unfold NS.p
  rw [ef43_Plevel_four_eq hm]
  have hinj : Set.InjOn (fun r => 3 * m + r) ((Finset.Icc 10 (m - 1) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega
  have hdisj : Disjoint ((Finset.Icc 10 (m - 1)).image (fun r => 3 * m + r))
      ({4 * m + 1} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_image, Finset.mem_Icc]
    rintro ⟨r, ⟨h1, h2⟩, heq⟩
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  simp
  omega

lemma ef43_dq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).dq = 9 := by
  have h := NS.p_q_add_dq (EF43S m hm)
  rw [ef43_q_eq hm, ef43_mult_eq hm, ef43_p_four hm] at h
  omega


/-! ### The Apéry set -/

/-- The Apéry set of `S_m`: `{0, 4m+1, m+2, m+3, 2m+4, 2m+5, 2m+6} ∪ {3m+r : 7 ≤ r ≤ m−1}`. -/
def EF43Apery (m : ℕ) : Finset ℕ :=
  {0, 4 * m + 1, m + 2, m + 3, 2 * m + 4, 2 * m + 5, 2 * m + 6} ∪
    (Finset.Icc 7 (m - 1)).image (fun r => 3 * m + r)

lemma ef43_notMem_two {m : ℕ} (hm : 10 ≤ m) : 2 ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_notMem_three {m : ℕ} (hm : 10 ≤ m) : 3 ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_notMem_m_add_four {m : ℕ} (hm : 10 ≤ m) : m + 4 ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_notMem_m_add_five {m : ℕ} (hm : 10 ≤ m) : m + 5 ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_notMem_m_add_six {m : ℕ} (hm : 10 ≤ m) : m + 6 ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_notMem_three_m_add_one {m : ℕ} (hm : 10 ≤ m) : 3 * m + 1 ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_notMem_two_m_add {m r : ℕ} (hm : 10 ≤ m) (hr : 7 ≤ r) (hrm : r ≤ m - 1) :
    2 * m + r ∉ EF43S m hm :=
  ef43_not_mem_of_below_false hm (by simp [EF43Below]; omega) (by omega)

lemma ef43_mem_apery_iff {m x : ℕ} :
    x ∈ EF43Apery m ↔
      x = 0 ∨ x = 4 * m + 1 ∨ x = m + 2 ∨ x = m + 3 ∨ x = 2 * m + 4 ∨
        x = 2 * m + 5 ∨ x = 2 * m + 6 ∨ (∃ r, 7 ≤ r ∧ r ≤ m - 1 ∧ 3 * m + r = x) := by
  simp only [EF43Apery, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_Icc]
  tauto

lemma ef43_apery_subset {m : ℕ} (hm : 10 ≤ m) : EF43Apery m ⊆ (EF43S m hm).apery := by
  intro x hx
  rw [NS.mem_apery]
  unfold NS.IsApery
  rw [ef43_mult_eq hm]
  rw [ef43_mem_apery_iff] at hx
  rcases hx with h | h | h | h | h | h | h | ⟨r, hr7, hrm, h3⟩
  · subst h
    exact ⟨Or.inl (by simp [EF43Below]), Or.inl (by omega)⟩
  · subst h
    refine ⟨Or.inr (by omega), Or.inr ?_⟩
    rw [show 4 * m + 1 - m = 3 * m + 1 by omega]
    exact ef43_notMem_three_m_add_one hm
  · subst h
    refine ⟨Or.inl (by simp [EF43Below]), Or.inr ?_⟩
    rw [show m + 2 - m = 2 by omega]
    exact ef43_notMem_two hm
  · subst h
    refine ⟨Or.inl (by simp [EF43Below]), Or.inr ?_⟩
    rw [show m + 3 - m = 3 by omega]
    exact ef43_notMem_three hm
  · subst h
    refine ⟨Or.inl (by simp [EF43Below]), Or.inr ?_⟩
    rw [show 2 * m + 4 - m = m + 4 by omega]
    exact ef43_notMem_m_add_four hm
  · subst h
    refine ⟨Or.inl (by simp [EF43Below]), Or.inr ?_⟩
    rw [show 2 * m + 5 - m = m + 5 by omega]
    exact ef43_notMem_m_add_five hm
  · subst h
    refine ⟨Or.inl (by simp [EF43Below]), Or.inr ?_⟩
    rw [show 2 * m + 6 - m = m + 6 by omega]
    exact ef43_notMem_m_add_six hm
  · subst h3
    refine ⟨Or.inr (by omega), Or.inr ?_⟩
    rw [show 3 * m + r - m = 2 * m + r by omega]
    exact ef43_notMem_two_m_add hm hr7 hrm

lemma ef43_apery_card {m : ℕ} (hm : 10 ≤ m) : (EF43Apery m).card = m := by
  unfold EF43Apery
  have h7 : ({0, 4 * m + 1, m + 2, m + 3, 2 * m + 4, 2 * m + 5, 2 * m + 6} : Finset ℕ).card = 7 := by
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.card_singleton]
  have himg : ((Finset.Icc 7 (m - 1)).image (fun r => 3 * m + r)).card = m - 7 := by
    rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
  have hdisj : Disjoint ({0, 4 * m + 1, m + 2, m + 3, 2 * m + 4, 2 * m + 5, 2 * m + 6} : Finset ℕ)
      ((Finset.Icc 7 (m - 1)).image (fun r => 3 * m + r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    simp only [Finset.mem_image, Finset.mem_Icc] at hx2
    rcases hx2 with ⟨r, ⟨h1, h2⟩, rfl⟩
    rcases hx1 with h | h | h | h | h | h | h <;> omega
  rw [Finset.card_union_of_disjoint hdisj, h7, himg]
  omega

lemma ef43_apery_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).apery = EF43Apery m := by
  symm
  apply Finset.eq_of_subset_of_card_le (ef43_apery_subset hm)
  rw [NS.apery_card, ef43_mult_eq hm, ef43_apery_card hm]

/-! ### The `α` invariants -/

lemma ef43_mem_Xlevel_zero {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Xlevel 0 ↔ x = 0 := by
  rw [NS.mem_Xlevel, ef43_apery_eq hm, ef43_mem_apery_iff]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with h | h | h | h | h | h | h | ⟨r, hr1, hr2, h3⟩ <;> omega
  · rintro rfl
    exact ⟨Or.inl rfl, by omega, by omega⟩

lemma ef43_Xlevel_zero_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).Xlevel 0 = {0} := by
  ext x
  rw [ef43_mem_Xlevel_zero hm]
  simp

lemma ef43_mem_Xlevel_one {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Xlevel 1 ↔ False := by
  rw [NS.mem_Xlevel, ef43_apery_eq hm, ef43_mem_apery_iff]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with h | h | h | h | h | h | h | ⟨r, hr1, hr2, h3⟩ <;> omega
  · intro h; exact h.elim

lemma ef43_Xlevel_one_eq {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).Xlevel 1 = ∅ := by
  ext x
  rw [ef43_mem_Xlevel_one hm]
  simp

lemma ef43_mem_Xlevel_two {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Xlevel 2 ↔ x = m + 2 ∨ x = m + 3 := by
  rw [NS.mem_Xlevel, ef43_apery_eq hm, ef43_mem_apery_iff]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with h | h | h | h | h | h | h | ⟨r, hr1, hr2, h3⟩ <;> omega
  · rintro (h | h) <;> subst h <;> exact ⟨by omega, by omega, by omega⟩

lemma ef43_Xlevel_two_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).Xlevel 2 = {m + 2, m + 3} := by
  ext x
  rw [ef43_mem_Xlevel_two hm]
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma ef43_mem_Xlevel_three {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Xlevel 3 ↔ x = 2 * m + 4 ∨ x = 2 * m + 5 ∨ x = 2 * m + 6 := by
  rw [NS.mem_Xlevel, ef43_apery_eq hm, ef43_mem_apery_iff]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with h | h | h | h | h | h | h | ⟨r, hr1, hr2, h3⟩ <;> omega
  · rintro (h | h | h) <;> subst h <;> exact ⟨by omega, by omega, by omega⟩

lemma ef43_Xlevel_three_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).Xlevel 3 = {2 * m + 4, 2 * m + 5, 2 * m + 6} := by
  ext x
  rw [ef43_mem_Xlevel_three hm]
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma ef43_mem_Xlevel_four {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Xlevel 4 ↔
      (∃ r, 7 ≤ r ∧ r ≤ m - 1 ∧ 3 * m + r = x) ∨ x = 4 * m + 1 := by
  rw [NS.mem_Xlevel, ef43_apery_eq hm, ef43_mem_apery_iff]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with h | h | h | h | h | h | h | ⟨r, hr1, hr2, h3⟩
    · omega
    · exact Or.inr h
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl ⟨r, hr1, hr2, h3⟩
  · rintro (⟨r, hr1, hr2, h3⟩ | h)
    · subst h3
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr1, hr2, rfl⟩)))))), by omega, by omega⟩
    · subst h
      exact ⟨by omega, by omega, by omega⟩

lemma ef43_Xlevel_four_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).Xlevel 4 = (Finset.Icc 7 (m - 1)).image (fun r => 3 * m + r) ∪ {4 * m + 1} := by
  ext x
  rw [ef43_mem_Xlevel_four hm]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro (⟨r, h1, h2, h3⟩ | h)
    · exact Or.inl ⟨r, ⟨h1, h2⟩, h3⟩
    · exact Or.inr h
  · rintro (⟨r, ⟨h1, h2⟩, h3⟩ | h)
    · exact Or.inl ⟨r, h1, h2, h3⟩
    · exact Or.inr h

lemma ef43_XqMinusP_eq {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).XqMinusP = {3 * m + 7, 3 * m + 8, 3 * m + 9} := by
  ext x
  unfold NS.XqMinusP
  rw [ef43_q_eq hm, Finset.mem_filter, ef43_mem_Xlevel_four hm]
  constructor
  · rintro ⟨hx4, hnot⟩
    rcases hx4 with ⟨r, hr7, hrm, hxr⟩ | hxr
    · have hr9 : r ≤ 9 := by
        by_contra hc
        have hx' : x = 3 * m + r := hxr.symm
        exact hnot ((NS.mem_primitives).2 (hx' ▸ ef43_isPrimitive_three_m_add hm (by omega) hrm))
      interval_cases r
      · simp [Finset.mem_insert, Finset.mem_singleton, hxr]
      · simp [Finset.mem_insert, Finset.mem_singleton, hxr]
      · simp [Finset.mem_insert, Finset.mem_singleton, hxr]
    · exact absurd ((NS.mem_primitives).2 (hxr.symm ▸ ef43_isPrimitive_four_m_add_one hm)) hnot
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨Or.inl ⟨7, by omega, by omega, rfl⟩, ?_⟩
      exact fun h => ef43_not_primitive_three_m_add_seven hm ((NS.mem_primitives).1 h)
    · refine ⟨Or.inl ⟨8, by omega, by omega, rfl⟩, ?_⟩
      exact fun h => ef43_not_primitive_three_m_add_eight hm ((NS.mem_primitives).1 h)
    · refine ⟨Or.inl ⟨9, by omega, by omega, rfl⟩, ?_⟩
      exact fun h => ef43_not_primitive_three_m_add_nine hm ((NS.mem_primitives).1 h)

lemma ef43_alpha_zero {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 0 = 1 := by
  unfold NS.alpha
  rw [ite_eq_left (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_zero_eq hm]
  simp

lemma ef43_alpha_one {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 1 = 0 := by
  unfold NS.alpha
  rw [ite_eq_left (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_one_eq hm]
  simp

lemma ef43_alpha_two {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 2 = 2 := by
  unfold NS.alpha
  rw [ite_eq_left (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_two_eq hm]
  rw [Finset.card_pair (by omega)]

lemma ef43_alpha_three {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 3 = 3 := by
  unfold NS.alpha
  rw [ite_eq_left (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_three_eq hm]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_pair (by omega)]

lemma ef43_alpha_four {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 4 = 3 := by
  unfold NS.alpha
  rw [ite_eq_right (by rw [ef43_q_eq hm]; norm_num), ite_eq_left (by rw [ef43_q_eq hm])]
  rw [ef43_XqMinusP_eq hm]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_pair (by omega)]


lemma ef43_alpha_vector {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).alpha 0 = 1 ∧ (EF43S m hm).alpha 1 = 0 ∧
      (EF43S m hm).alpha 2 = 2 ∧ (EF43S m hm).alpha 3 = 3 ∧
      (EF43S m hm).alpha 4 = 3 :=
  ⟨ef43_alpha_zero hm, ef43_alpha_one hm, ef43_alpha_two hm,
    ef43_alpha_three hm, ef43_alpha_four hm⟩

lemma ef43_dq_eq_sum_alpha {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).dq =
      (EF43S m hm).alpha 0 + (EF43S m hm).alpha 1 + (EF43S m hm).alpha 2 +
        (EF43S m hm).alpha 3 + (EF43S m hm).alpha 4 := by
  rw [ef43_dq hm, ef43_alpha_zero hm, ef43_alpha_one hm, ef43_alpha_two hm,
    ef43_alpha_three hm, ef43_alpha_four hm]

/-! ### The profile -/

lemma ef43_mem_Plevel_one {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Plevel 1 ↔ x = m := by
  rw [NS.mem_Plevel]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · intro hh
    have hxS : x ∈ EF43S m hm := hh.1
    have h1 : 1 * m - (m - 2) ≤ x := hh.2.1.1
    have h2 : x < (1 + 1) * m - (m - 2) := hh.2.1.2
    have hprimI : (EF43S m hm).IsPrimitive x := (NS.mem_primitives).1 hh.2.2
    have hx0 : 0 < x := hprimI.2.1
    have hxb : EF43Below m x := (ef43_mem_of_lt hm (by omega)).1 hxS
    rcases hxb with h | h | h | h | h | h | h | h | h | h | h <;> omega
  · intro hx
    subst hx
    refine ⟨Or.inl (by simp [EF43Below]), ⟨by omega, by omega⟩, ?_⟩
    exact (NS.mem_primitives).2 (ef43_isPrimitive_m hm)

lemma ef43_mem_Plevel_two {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Plevel 2 ↔ x = m + 2 ∨ x = m + 3 := by
  rw [NS.mem_Plevel]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · intro hh
    have hxS : x ∈ EF43S m hm := hh.1
    have h1 : 2 * m - (m - 2) ≤ x := hh.2.1.1
    have h2 : x < (2 + 1) * m - (m - 2) := hh.2.1.2
    have hprimI : (EF43S m hm).IsPrimitive x := (NS.mem_primitives).1 hh.2.2
    have hx0 : 0 < x := hprimI.2.1
    have hxb : EF43Below m x := (ef43_mem_of_lt hm (by omega)).1 hxS
    rcases hxb with h | h | h | h | h | h | h | h | h | h | h
    · omega
    · omega
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_two_m hm)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · intro hx
    rcases hx with h | h
    · subst h
      refine ⟨Or.inl (by simp [EF43Below]), ⟨by omega, by omega⟩, ?_⟩
      exact (NS.mem_primitives).2 (ef43_isPrimitive_m_add_two hm)
    · subst h
      refine ⟨Or.inl (by simp [EF43Below]), ⟨by omega, by omega⟩, ?_⟩
      exact (NS.mem_primitives).2 (ef43_isPrimitive_m_add_three hm)

lemma ef43_mem_Plevel_three {m x : ℕ} (hm : 10 ≤ m) :
    x ∈ (EF43S m hm).Plevel 3 ↔ False := by
  rw [NS.mem_Plevel]
  unfold NS.inLevel
  rw [ef43_mult_eq hm, ef43_rho_eq hm]
  constructor
  · intro hh
    have hxS : x ∈ EF43S m hm := hh.1
    have h1 : 3 * m - (m - 2) ≤ x := hh.2.1.1
    have h2 : x < (3 + 1) * m - (m - 2) := hh.2.1.2
    have hprimI : (EF43S m hm).IsPrimitive x := (NS.mem_primitives).1 hh.2.2
    have hx0 : 0 < x := hprimI.2.1
    have hxb : EF43Below m x := (ef43_mem_of_lt hm (by omega)).1 hxS
    rcases hxb with h | h | h | h | h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_two_m_add_two hm)
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_two_m_add_three hm)
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_two_m_add_four hm)
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_two_m_add_five hm)
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_two_m_add_six hm)
    · exact absurd (h ▸ hprimI) (ef43_not_primitive_three_m hm)
  · intro h; exact h.elim

lemma ef43_p_one {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).p 1 = 1 := by
  unfold NS.p
  have hset : (EF43S m hm).Plevel 1 = {m} := by
    ext x
    rw [ef43_mem_Plevel_one hm]
    simp
  rw [hset]
  simp

lemma ef43_p_two {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).p 2 = 2 := by
  unfold NS.p
  have hset : (EF43S m hm).Plevel 2 = {m + 2, m + 3} := by
    ext x
    rw [ef43_mem_Plevel_two hm]
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [hset, Finset.card_pair (by omega)]

lemma ef43_p_three {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).p 3 = 0 := by
  unfold NS.p
  have hset : (EF43S m hm).Plevel 3 = ∅ := by
    ext x
    rw [ef43_mem_Plevel_three hm]
    simp
  rw [hset]
  simp

lemma ef43_profile {m : ℕ} (hm : 10 ≤ m) :
    ∀ i : Fin ((EF43S m hm).q - 1),
      (EF43S m hm).profile i =
        if i.1 = 0 then 1 else if i.1 = 1 then 2 else 0 := by
  intro i
  unfold NS.profile
  have hi : i.1 < 3 := by
    have h := i.2
    have hq := ef43_q_eq hm
    omega
  have h01 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
  rcases h01 with h | h | h
  · simp [h, ef43_p_one hm]
  · simp [h, ef43_p_two hm]
  · simp [h, ef43_p_three hm]

/-! ### `W₀` and `W` -/

lemma ef43_W0 {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).W0 = (m : ℤ) - 5 := by
  unfold NS.W0
  rw [ef43_Pleft_card hm, ef43_L_card hm, ef43_q_eq hm, ef43_dq hm, ef43_rho_eq hm]
  have hcast : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  rw [hcast]
  ring

lemma ef43_embeddingDim {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).embeddingDim = m - 6 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, ef43_Pleft_card hm, ef43_q_eq hm, ef43_p_four hm]
  omega

lemma ef43_embeddingDim_decomp {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).embeddingDim = 3 + (m - 9) := by
  rw [ef43_embeddingDim hm]
  omega

lemma ef43_W0_numeric {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).W0 = 3 * 11 - 4 * 9 + ((m - 2 : ℕ) : ℤ) := by
  rw [ef43_W0 hm]
  have hcast : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  rw [hcast]
  ring

lemma ef43_W {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).W = 8 * (m : ℤ) - 68 := by
  unfold NS.W
  rw [ef43_embeddingDim hm, ef43_L_card hm, ef43_conductor_eq hm]
  have h1 : ((m - 6 : ℕ) : ℤ) = (m : ℤ) - 6 := by omega
  have h2 : ((3 * m + 2 : ℕ) : ℤ) = 3 * (m : ℤ) + 2 := by push_cast; ring
  rw [h1, h2]
  ring

lemma ef43_W0_sub_rho {m : ℕ} (hm : 10 ≤ m) :
    (EF43S m hm).W0 - ((EF43S m hm).rho : ℤ) = -3 := by
  rw [ef43_W0 hm, ef43_rho_eq hm]
  have h : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  rw [h]
  ring

lemma ef43_W0_ge_five {m : ℕ} (hm : 10 ≤ m) : 5 ≤ (EF43S m hm).W0 := by
  rw [ef43_W0 hm]
  have hmZ : (10 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

lemma ef43_conjecture42_not_refuted {m : ℕ} (hm : 10 ≤ m) :
    -((Nat.choose 3 3 : ℕ) : ℤ) ≤ (EF43S m hm).W0 := by
  have h5 : (5 : ℤ) ≤ (EF43S m hm).W0 := ef43_W0_ge_five hm
  have hchoose : ((Nat.choose 3 3 : ℕ) : ℤ) = 1 := by norm_num
  rw [hchoose]
  omega

lemma ef43_not_refutes_conjecture42 {m : ℕ} (hm : 10 ≤ m) :
    -((Nat.choose 3 3 : ℕ) : ℤ) ≤ (EF43S m hm).W0 ∧
      5 ≤ (EF43S m hm).W0 :=
  ⟨ef43_conjecture42_not_refuted hm, ef43_W0_ge_five hm⟩

/-! ### The main theorems -/

/-- For every `m ≥ 10`, the semigroup `S_m = ⟨m, m+2, m+3⟩_{3m+2}` has
`q = 4`, `ρ = m−2`, `|P ∩ L| = 3`, profile `(1,2,0)` (also `ef43_profile`),
`α = (1,0,2,3,3)`, `d₄ = 9`, `e = m−6`, `W₀ = m−5`, `W₀ − ρ = −3` and
`W = 8m−68`. -/
theorem ef43_family (m : ℕ) (hm : 10 ≤ m) :
    (EF43S m hm).mult = m ∧ (EF43S m hm).conductor = 3 * m + 2 ∧
    (EF43S m hm).q = 4 ∧ (EF43S m hm).rho = m - 2 ∧
    (EF43S m hm).Pleft.card = 3 ∧ (EF43S m hm).L.card = 11 ∧
    (EF43S m hm).p 1 = 1 ∧ (EF43S m hm).p 2 = 2 ∧ (EF43S m hm).p 3 = 0 ∧
    (EF43S m hm).alpha 0 = 1 ∧ (EF43S m hm).alpha 1 = 0 ∧ (EF43S m hm).alpha 2 = 2 ∧
    (EF43S m hm).alpha 3 = 3 ∧ (EF43S m hm).alpha 4 = 3 ∧
    (EF43S m hm).dq = 9 ∧ (EF43S m hm).embeddingDim = m - 6 ∧
    (EF43S m hm).W0 = (m : ℤ) - 5 ∧
    (EF43S m hm).W0 - ((EF43S m hm).rho : ℤ) = -3 ∧
    (EF43S m hm).W = 8 * (m : ℤ) - 68 :=
  ⟨ef43_mult_eq hm, ef43_conductor_eq hm, ef43_q_eq hm, ef43_rho_eq hm,
    ef43_Pleft_card hm, ef43_L_card hm, ef43_p_one hm, ef43_p_two hm, ef43_p_three hm,
    ef43_alpha_zero hm, ef43_alpha_one hm, ef43_alpha_two hm, ef43_alpha_three hm, ef43_alpha_four hm,
    ef43_dq hm, ef43_embeddingDim hm, ef43_W0 hm, ef43_W0_sub_rho hm, ef43_W hm⟩

/-- **Eliahou–Fromentin Conjecture 4.3 is false.**  There is a numerical semigroup
`S` with `q(S) = 4` and `|P ∩ L| = 3` such that `W₀(S) − ρ(S) = −3 < −1 = −C(3,3)`.
Since every configuration satisfying conditions (1)–(3) of the conjecture has
`W₀ − ρ = −C(n,3)`, for `n = 3` this is `−1`; hence the minimum of `W₀ − ρ` over
semigroups with `q = 4` and `|P ∩ L| = 3` is strictly below `−C(3,3)` and is not
attained at those configurations.  (Conjecture 4.2, `W₀ ≥ −C(n,3)`, is not refuted:
here `W₀ = m − 5 ≥ 5`.) -/
theorem refute_EF43_conjecture :
    ∃ S : NS, S.q = 4 ∧ S.Pleft.card = 3 ∧ S.W0 - (S.rho : ℤ) = -3 ∧
      S.W0 - (S.rho : ℤ) < -((Nat.choose 3 3 : ℕ) : ℤ) := by
  have h10 : 10 ≤ 10 := by norm_num
  refine ⟨EF43S 10 h10, ef43_q_eq h10, ef43_Pleft_card h10, ef43_W0_sub_rho h10, ?_⟩
  rw [ef43_W0_sub_rho h10]
  norm_num

/-- Corollary `cor:43false` with its Conjecture 4.2 remark bundled: the
witness has `W₀ − ρ = −3 < −C(3,3)` and its `W₀` still satisfies the
Conjecture 4.2 lower bound `−C(3,3)`. -/
theorem refute_EF43_conjecture_with_conj42_remark :
    ∃ S : NS, S.q = 4 ∧ S.Pleft.card = 3 ∧
      S.W0 - (S.rho : ℤ) = -3 ∧
      S.W0 - (S.rho : ℤ) < -((Nat.choose 3 3 : ℕ) : ℤ) ∧
      -((Nat.choose 3 3 : ℕ) : ℤ) ≤ S.W0 := by
  have h10 : 10 ≤ 10 := by norm_num
  refine ⟨EF43S 10 h10, ef43_q_eq h10, ef43_Pleft_card h10, ef43_W0_sub_rho h10, ?_, ?_⟩
  · rw [ef43_W0_sub_rho h10]
    norm_num
  · exact ef43_conjecture42_not_refuted h10


/-! ### General helper lemmas for the examples -/
lemma isPrimitive_iff_forall_sub_notMem {S : NS} {x : ℕ} (hx : 0 < x) :
    S.IsPrimitive x ↔ x ∈ S ∧ ∀ y ∈ Finset.Icc 1 (x - 1), y ∈ S → x - y ∉ S := by
  constructor
  · rintro ⟨hmem, _, hprim⟩
    refine ⟨hmem, ?_⟩
    intro y hy hyS hsub
    have hy1 : 1 ≤ y := (Finset.mem_Icc.1 hy).1
    have hyle : y ≤ x - 1 := (Finset.mem_Icc.1 hy).2
    have hzpos : 0 < x - y := by omega
    have hsum : x = y + (x - y) := by omega
    exact hprim y (x - y) hyS hsub (by omega) hzpos hsum
  · rintro ⟨hmem, hsub⟩
    refine ⟨hmem, hx, ?_⟩
    intro y z hy hz hy0 hz0 hxy
    have hy_le : y ≤ x - 1 := by omega
    have hyIc : y ∈ Finset.Icc 1 (x - 1) := Finset.mem_Icc.2 ⟨hy0, hy_le⟩
    have hnot : x - y ∉ S := hsub y hyIc hy
    have hEq : x - y = z := by omega
    exact hnot (hEq ▸ hz)

/-- `Dq` (non-primitives in the last level) agrees with the paper's
`D ∩ I_q`, where `D = S^* + S^*` is the set of sums of two positive elements. -/
lemma mem_Dq_iff_decomp (S : NS) {x : ℕ} :
    x ∈ S.Dq ↔ S.inLevel S.q x ∧
      ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
  rw [NS.mem_Dq]
  constructor
  · rintro ⟨hxS, hlev, hnotprim⟩
    refine ⟨hlev, ?_⟩
    have hxpos : 0 < x := by
      have hc : S.conductor ≤ x := (NS.inLevel_q_iff (S := S) (n := x)).1 hlev |>.1
      exact Nat.lt_of_lt_of_le S.conductor_pos hc
    have hnp : ¬ S.IsPrimitive x := fun hp => hnotprim ((NS.mem_primitives).2 hp)
    unfold NS.IsPrimitive at hnp
    by_contra hno
    apply hnp
    exact ⟨hxS, hxpos, fun y z hy hz hyp hzp heq => hno ⟨y, z, hy, hz, hyp, hzp, heq⟩⟩
  · rintro ⟨hlev, y, z, hy, hz, hyp, hzp, rfl⟩
    have hxS : y + z ∈ S := S.add_mem hy hz
    have hxpos : 0 < y + z := Nat.add_pos_left hyp z
    refine ⟨hxS, hlev, ?_⟩
    have hnp : ¬ S.IsPrimitive (y + z) := by
      intro hp
      unfold NS.IsPrimitive at hp
      exact hp.2.2 y z hy hz hyp hzp rfl
    intro hmem
    exact hnp ((NS.mem_primitives).1 hmem)

lemma conductor_eq_of_gap_and_tail {S : NS} {c : ℕ} (hc : 0 < c)
    (hgap : c - 1 ∉ S) (htail : ∀ n, c ≤ n → n ∈ S) : S.conductor = c := by
  have hfrob : S.frob = c - 1 := by
    apply le_antisymm
    · by_contra h
      have hge : c ≤ S.frob := by omega
      exact NS.frob_not_mem S (htail S.frob hge)
    · exact NS.le_frob (S := S) hgap
  unfold NS.conductor
  rw [hfrob]
  omega

lemma L_eq_below_of_carrier {S : NS} {c : ℕ} (hcond : S.conductor = c)
    {B : Finset ℕ} (hB : ∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n)
    (hBlt : ∀ n ∈ B, n < c) : S.L = B := by
  ext n
  rw [NS.mem_L, hcond]
  constructor
  · rintro ⟨hnS, hnlt⟩
    rcases (hB n).1 hnS with h | h
    · exact h
    · omega
  · intro hnB
    exact ⟨(hB n).2 (Or.inl hnB), hBlt n hnB⟩

lemma mult_eq_of_below {S : NS} {m c : ℕ} (hm : 0 < m) (hmc : m < c)
    (hmS : m ∈ S) (hbelow : ∀ n, n ∈ S → n < c → n = 0 ∨ m ≤ n) : S.mult = m := by
  apply le_antisymm
  · exact NS.mult_le (S := S) hmS hm
  · have hmem := NS.mult_mem S
    have hpos := NS.mult_pos S
    by_cases hlt : S.mult < c
    · rcases hbelow S.mult hmem hlt with h0 | hge
      · omega
      · exact hge
    · omega

lemma apery_eq_of_bounded {S : NS} {c m : ℕ} {A : Finset ℕ}
    (hcond : S.conductor = c) (hmult : S.mult = m)
    (hA : ∀ x : Fin (c + m), S.IsApery x.val ↔ x.val ∈ A)
    (hAlt : ∀ x ∈ A, x < c + m) : S.apery = A := by
  ext x
  rw [NS.mem_apery]
  constructor
  · intro hx
    have hlt := NS.apery_lt_conductor_add_mult hx
    rw [hcond, hmult] at hlt
    exact (hA ⟨x, hlt⟩).1 hx
  · intro hxA
    have hlt := hAlt x hxA
    exact (hA ⟨x, hlt⟩).2 hxA

lemma primitives_eq_of_bounded {S : NS} {c m : ℕ} {P : Finset ℕ}
    (hcond : S.conductor = c) (hmult : S.mult = m)
    (hP : ∀ x : Fin (c + m), S.IsPrimitive x.val ↔ x.val ∈ P)
    (hPlt : ∀ x ∈ P, x < c + m) : S.primitives = P := by
  ext x
  rw [NS.mem_primitives]
  constructor
  · intro hx
    have hlt := NS.primitive_lt_conductor_add_mult hx
    rw [hcond, hmult] at hlt
    exact (hP ⟨x, hlt⟩).1 hx
  · intro hx
    have hlt := hPlt x hx
    exact (hP ⟨x, hlt⟩).2 hx

lemma gapsFinset_eq_range_sdiff_L (S : NS) :
    S.gapsFinset = Finset.range S.conductor \ S.L := by
  ext n
  rw [NS.mem_gapsFinset, Finset.mem_sdiff, Finset.mem_range, NS.mem_L]
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hn (S.mem_of_conductor_le (Nat.le_of_not_lt h))
    · rintro ⟨hmem, _⟩
      exact hn hmem
  · rintro ⟨hlt, hnot⟩ hmem
    exact hnot ⟨hmem, hlt⟩

lemma genus_eq_conductor_sub_L_card (S : NS) :
    S.genus = S.conductor - S.L.card := by
  unfold NS.genus
  rw [gapsFinset_eq_range_sdiff_L S]
  have hsub : S.L ⊆ Finset.range S.conductor := by
    intro x hx
    rw [NS.mem_L] at hx
    exact Finset.mem_range.mpr hx.2
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]

lemma mul_mem_of_mem {S : NS} {x : ℕ} (hx : x ∈ S) : ∀ k : ℕ, k * x ∈ S := by
  intro k
  induction k with
  | zero =>
      rw [Nat.zero_mul]
      exact S.zero_mem
  | succ k ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih hx

/-! ## Example `ex:counter-A`: `⟨14, 22, 23⟩ ∪ [56, ∞)` -/

def exAL : Finset ℕ :=
  {0, 14, 22, 23, 28, 36, 37, 42, 44, 45, 46, 50, 51}

abbrev exAMem (n : ℕ) : Prop := n ∈ exAL ∨ 56 ≤ n

def exACarrier : Set ℕ := {n | exAMem n}

lemma exA_add_bounded :
    ∀ a b : Fin 56, exAMem a.val → exAMem b.val →
      exAMem (a.val + b.val) := by
  decide

lemma exA_zero_mem : (0 : ℕ) ∈ exACarrier := by
  change exAMem 0
  decide

lemma exA_add_mem {a b : ℕ} (ha : a ∈ exACarrier) (hb : b ∈ exACarrier) :
    a + b ∈ exACarrier := by
  change exAMem (a + b)
  change exAMem a at ha
  change exAMem b at hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · have h := exA_add_bounded ⟨a, by
          by_contra hge
          have : 56 ≤ a := Nat.le_of_not_lt hge
          exact absurd ha (by
            -- a ∈ exAL implies a < 56
            revert a; decide)⟩ ⟨b, by
          by_contra hge
          have : 56 ≤ b := Nat.le_of_not_lt hge
          exact absurd hb (by revert b; decide)⟩
        (by exact Or.inl ha) (by exact Or.inl hb)
      exact h
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

lemma exA_finite_compl : {n : ℕ | n ∉ exACarrier}.Finite := by
  refine Set.Finite.subset (Set.finite_Iio 56) ?_
  intro n hn
  simp only [Set.mem_Iio]
  by_contra h
  exact hn (Or.inr (Nat.le_of_not_lt h))

lemma exA_exists_gap : {n : ℕ | n ∉ exACarrier}.Nonempty := by
  refine ⟨55, ?_⟩
  change ¬ exAMem 55
  decide

def exAS : NS where
  carrier := exACarrier
  zero_mem := exA_zero_mem
  add_mem := fun ha hb => exA_add_mem ha hb
  finite_compl := exA_finite_compl
  exists_gap := exA_exists_gap

lemma exA_mem_iff (n : ℕ) : n ∈ exAS ↔ exAMem n := Iff.rfl

lemma exA_mem_of_ge {n : ℕ} (h : 56 ≤ n) : n ∈ exAS := by
  rw [exA_mem_iff]; exact Or.inr h

lemma exA_notMem_55 : (55 : ℕ) ∉ exAS := by
  rw [exA_mem_iff]; decide

lemma exA_conductor : exAS.conductor = 56 := by
  exact conductor_eq_of_gap_and_tail (S := exAS) (by norm_num) exA_notMem_55
    (fun n h => exA_mem_of_ge h)

lemma exA_below_lt : ∀ n ∈ exAL, n < 56 := by decide

lemma exA_L_eq : exAS.L = exAL := by
  exact L_eq_below_of_carrier exA_conductor exA_mem_iff exA_below_lt

lemma exA_L_card : exAS.L.card = 13 := by
  rw [exA_L_eq]; decide

lemma exA_mult : exAS.mult = 14 := by
  have hbelow : ∀ n, n ∈ exAS → n < 56 → n = 0 ∨ 14 ≤ n := by
    intro n hn hlt
    rw [exA_mem_iff] at hn
    rcases hn with h | h
    · revert n h hlt; decide
    · omega
  exact mult_eq_of_below (S := exAS) (m := 14) (c := 56) (by norm_num) (by norm_num)
    (by rw [exA_mem_iff]; decide) hbelow

lemma exA_q : exAS.q = 4 := by
  unfold NS.q
  rw [exA_conductor, exA_mult]

lemma exA_rho : exAS.rho = 0 := by
  unfold NS.rho
  rw [exA_q, exA_mult, exA_conductor]

/-! ### Primitives and `P ∩ L` -/

def exAPrims : Finset ℕ := {14, 22, 23, 57, 61, 62, 63}
def exAPleft : Finset ℕ := {14, 22, 23}

lemma exA_primitive_bounded :
    ∀ x : Fin 70, exAS.IsPrimitive x.val ↔ x.val ∈ exAPrims := by
  have h1 : ∀ x : Fin 70,
      (exAS.IsPrimitive x.val ↔
        (0 < x.val ∧ exAMem x.val ∧
          ∀ y ∈ Finset.Icc 1 (x.val - 1), exAMem y → ¬ exAMem (x.val - y))) := by
    intro x
    by_cases hpos : 0 < x.val
    · rw [isPrimitive_iff_forall_sub_notMem hpos]
      simp only [exA_mem_iff]
      tauto
    · constructor
      · intro h
        exact absurd h.2.1 hpos
      · rintro ⟨h0, _⟩
        exact absurd h0 hpos
  have h2 : ∀ x : Fin 70,
      ((0 < x.val ∧ exAMem x.val ∧
          ∀ y ∈ Finset.Icc 1 (x.val - 1), exAMem y → ¬ exAMem (x.val - y)) ↔
        x.val ∈ exAPrims) := by decide
  intro x
  exact (h1 x).trans (h2 x)

lemma exAPrims_lt : ∀ x ∈ exAPrims, x < 70 := by decide

lemma exA_primitives_eq : exAS.primitives = exAPrims := by
  refine primitives_eq_of_bounded (S := exAS) (c := 56) (m := 14)
    exA_conductor exA_mult ?_ ?_
  · intro x
    exact exA_primitive_bounded x
  · exact exAPrims_lt

lemma exA_Pleft_eq : exAS.Pleft = exAPleft := by
  ext x
  rw [NS.mem_Pleft, exA_primitives_eq, exA_conductor]
  have hchk : ∀ y : Fin 70, (y.val ∈ exAPrims ∧ y.val < 56 ↔ y.val ∈ exAPleft) := by decide
  have h70 : ∀ y, y ∈ exAPrims → y < 70 := exAPrims_lt
  have hlt : ∀ y ∈ exAPleft, y < 70 := by decide
  constructor
  · rintro ⟨hxP, hx56⟩
    exact (hchk ⟨x, h70 x hxP⟩).1 ⟨hxP, hx56⟩
  · intro hx
    have hx70 : x < 70 := hlt x hx
    have h := (hchk ⟨x, hx70⟩).2 hx
    exact ⟨h.1, h.2⟩

lemma exA_Pleft_card : exAS.Pleft.card = 3 := by
  rw [exA_Pleft_eq]; decide

/-! ### Apéry set -/

def exAApery : Finset ℕ :=
  {0, 22, 23, 44, 45, 46, 57, 61, 62, 63, 66, 67, 68, 69}

lemma exAApery_lt : ∀ x ∈ exAApery, x < 70 := by decide

lemma exA_apery_bounded :
    ∀ x : Fin 70, exAS.IsApery x.val ↔ x.val ∈ exAApery := by
  have hchk : ∀ x : Fin 70,
      (exAMem x.val ∧ (x.val < 14 ∨ ¬ exAMem (x.val - 14))) ↔
        x.val ∈ exAApery := by decide
  intro x
  rw [NS.IsApery, exA_mem_iff, exA_mult]
  exact hchk x

lemma exA_apery_eq : exAS.apery = exAApery := by
  refine apery_eq_of_bounded (S := exAS) (c := 56) (m := 14)
    exA_conductor exA_mult ?_ ?_
  · intro x
    exact exA_apery_bounded x
  · exact exAApery_lt

/-! ### Levels and `α` -/

def exAX1 : Finset ℕ := {22, 23}
def exAX2 : Finset ℕ := ∅
def exAX3 : Finset ℕ := {44, 45, 46}
def exAX4 : Finset ℕ := {57, 61, 62, 63, 66, 67, 68, 69}
def exAXqMinusP : Finset ℕ := {66, 67, 68, 69}

lemma exA_Xlevel_zero_eq : exAS.Xlevel 0 = {0} := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAApery ∧ 0 * 14 - 0 ≤ x.val ∧ x.val < (0 + 1) * 14 - 0) ↔
        x.val ∈ ({0} : Finset ℕ) := by decide
  have hTlt : ∀ x ∈ ({0} : Finset ℕ), x < 70 := by decide
  ext x
  rw [NS.mem_Xlevel, NS.inLevel, exA_apery_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxA, h1, h2⟩
    exact (hchk ⟨x, exAApery_lt x hxA⟩).1 ⟨hxA, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exA_Xlevel_one_eq : exAS.Xlevel 1 = exAX1 := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAApery ∧ 1 * 14 - 0 ≤ x.val ∧ x.val < (1 + 1) * 14 - 0) ↔
        x.val ∈ exAX1 := by decide
  have hTlt : ∀ x ∈ exAX1, x < 70 := by decide
  ext x
  rw [NS.mem_Xlevel, NS.inLevel, exA_apery_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxA, h1, h2⟩
    exact (hchk ⟨x, exAApery_lt x hxA⟩).1 ⟨hxA, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exA_Xlevel_two_eq : exAS.Xlevel 2 = exAX2 := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAApery ∧ 2 * 14 - 0 ≤ x.val ∧ x.val < (2 + 1) * 14 - 0) ↔
        x.val ∈ exAX2 := by decide
  have hTlt : ∀ x ∈ exAX2, x < 70 := by decide
  ext x
  rw [NS.mem_Xlevel, NS.inLevel, exA_apery_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxA, h1, h2⟩
    exact (hchk ⟨x, exAApery_lt x hxA⟩).1 ⟨hxA, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exA_Xlevel_three_eq : exAS.Xlevel 3 = exAX3 := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAApery ∧ 3 * 14 - 0 ≤ x.val ∧ x.val < (3 + 1) * 14 - 0) ↔
        x.val ∈ exAX3 := by decide
  have hTlt : ∀ x ∈ exAX3, x < 70 := by decide
  ext x
  rw [NS.mem_Xlevel, NS.inLevel, exA_apery_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxA, h1, h2⟩
    exact (hchk ⟨x, exAApery_lt x hxA⟩).1 ⟨hxA, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exA_Xlevel_four_eq : exAS.Xlevel 4 = exAX4 := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAApery ∧ 4 * 14 - 0 ≤ x.val ∧ x.val < (4 + 1) * 14 - 0) ↔
        x.val ∈ exAX4 := by decide
  have hTlt : ∀ x ∈ exAX4, x < 70 := by decide
  ext x
  rw [NS.mem_Xlevel, NS.inLevel, exA_apery_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxA, h1, h2⟩
    exact (hchk ⟨x, exAApery_lt x hxA⟩).1 ⟨hxA, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exA_XqMinusP_eq : exAS.XqMinusP = exAXqMinusP := by
  unfold NS.XqMinusP
  rw [exA_q, exA_Xlevel_four_eq, exA_primitives_eq]
  decide

lemma exA_alpha_zero : exAS.alpha 0 = 1 := by
  unfold NS.alpha
  rw [exA_q]
  norm_num
  rw [exA_Xlevel_zero_eq]
  decide

lemma exA_alpha_one : exAS.alpha 1 = 2 := by
  unfold NS.alpha
  rw [exA_q]
  norm_num
  rw [exA_Xlevel_one_eq]
  decide

lemma exA_alpha_two : exAS.alpha 2 = 0 := by
  unfold NS.alpha
  rw [exA_q]
  norm_num
  rw [exA_Xlevel_two_eq]
  decide

lemma exA_alpha_three : exAS.alpha 3 = 3 := by
  unfold NS.alpha
  rw [exA_q]
  norm_num
  rw [exA_Xlevel_three_eq]
  decide

lemma exA_alpha_four : exAS.alpha 4 = 4 := by
  unfold NS.alpha
  rw [exA_q]
  norm_num
  rw [exA_XqMinusP_eq]
  decide

/-! ### Profile, `d₄`, `e`, `genus`, `W₀`, `W` -/

lemma exA_Plevel_one_eq : exAS.Plevel 1 = exAPleft := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAPrims ∧ 1 * 14 - 0 ≤ x.val ∧ x.val < (1 + 1) * 14 - 0) ↔
        x.val ∈ exAPleft := by decide
  have hTlt : ∀ x ∈ exAPleft, x < 70 := by decide
  ext x
  rw [NS.mem_Plevel, NS.inLevel, exA_primitives_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxS, ⟨h1, h2⟩, hxP⟩
    exact (hchk ⟨x, exAPrims_lt x hxP⟩).1 ⟨hxP, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    have h := (hchk ⟨x, hlt⟩).2 hxT
    have hprim : exAS.IsPrimitive x := (exA_primitive_bounded ⟨x, hlt⟩).2 h.1
    exact ⟨hprim.1, ⟨h.2.1, h.2.2⟩, h.1⟩

lemma exA_Plevel_two_eq : exAS.Plevel 2 = ∅ := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAPrims ∧ 2 * 14 - 0 ≤ x.val ∧ x.val < (2 + 1) * 14 - 0) ↔
        x.val ∈ (∅ : Finset ℕ) := by decide
  ext x
  rw [NS.mem_Plevel, NS.inLevel, exA_primitives_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxS, ⟨h1, h2⟩, hxP⟩
    exact (hchk ⟨x, exAPrims_lt x hxP⟩).1 ⟨hxP, h1, h2⟩
  · intro hx
    simp at hx

lemma exA_Plevel_three_eq : exAS.Plevel 3 = ∅ := by
  have hchk : ∀ x : Fin 70,
      (x.val ∈ exAPrims ∧ 3 * 14 - 0 ≤ x.val ∧ x.val < (3 + 1) * 14 - 0) ↔
        x.val ∈ (∅ : Finset ℕ) := by decide
  ext x
  rw [NS.mem_Plevel, NS.inLevel, exA_primitives_eq, exA_mult, exA_rho]
  constructor
  · rintro ⟨hxS, ⟨h1, h2⟩, hxP⟩
    exact (hchk ⟨x, exAPrims_lt x hxP⟩).1 ⟨hxP, h1, h2⟩
  · intro hx
    simp at hx

lemma exA_p_one : exAS.p 1 = 3 := by
  unfold NS.p
  rw [exA_Plevel_one_eq]
  decide

lemma exA_p_two : exAS.p 2 = 0 := by
  unfold NS.p
  rw [exA_Plevel_two_eq]
  simp

lemma exA_p_three : exAS.p 3 = 0 := by
  unfold NS.p
  rw [exA_Plevel_three_eq]
  simp

def exADq : Finset ℕ := {56, 58, 59, 60, 64, 65, 66, 67, 68, 69}

lemma exA_Dq_eq : exAS.Dq = exADq := by
  have hlt : ∀ x ∈ exADq, x < 70 := by decide
  have hchk : ∀ x : Fin 70,
      (56 ≤ x.val ∧ x.val < 70 ∧ x.val ∉ exAPrims) ↔ x.val ∈ exADq := by decide
  ext x
  rw [NS.mem_Dq, exA_primitives_eq]
  have hiff : exAS.inLevel exAS.q x ↔
      exAS.conductor ≤ x ∧ x < exAS.conductor + exAS.mult :=
    NS.inLevel_q_iff (S := exAS) (n := x)
  constructor
  · rintro ⟨hxS, hlev, hnotP⟩
    have hlev' : exAS.conductor ≤ x ∧ x < exAS.conductor + exAS.mult :=
      (NS.inLevel_q_iff (S := exAS) (n := x)).1 hlev
    clear hxS hlev
    simp only [exA_conductor, exA_mult] at hlev'
    have hltx : x < 70 := by omega
    have hc := (hchk ⟨x, hltx⟩).1
    change 56 ≤ x ∧ x < 70 ∧ x ∉ exAPrims → x ∈ exADq at hc
    exact hc ⟨by omega, by omega, hnotP⟩
  · intro hxT
    have hltx := hlt x hxT
    have h := (hchk ⟨x, hltx⟩).2 hxT
    have hmem : x ∈ exAS := exAS.mem_of_conductor_le (by rw [exA_conductor]; exact h.1)
    have hlev : exAS.inLevel exAS.q x := by
      simp only [hiff, exA_conductor, exA_mult]
      exact ⟨h.1, h.2.1⟩
    exact ⟨hmem, hlev, h.2.2⟩

lemma exA_dq : exAS.dq = 10 := by
  unfold NS.dq
  rw [exA_Dq_eq]
  decide

lemma exA_embeddingDim : exAS.embeddingDim = 7 := by
  unfold NS.embeddingDim
  rw [exA_primitives_eq]
  decide

lemma exA_genus : exAS.genus = 43 := by
  rw [genus_eq_conductor_sub_L_card, exA_conductor, exA_L_card]

lemma exA_W0 : exAS.W0 = -1 := by
  unfold NS.W0
  rw [exA_Pleft_card, exA_L_card, exA_q, exA_dq, exA_rho]
  norm_num

lemma exA_W : exAS.W = 35 := by
  unfold NS.W
  rw [exA_embeddingDim, exA_L_card, exA_conductor]
  norm_num

/-! ### Generated by `14, 22, 23` with conductor `56` -/

lemma exA_generated_iff (n : ℕ) :
    n ∈ exAS ↔ 56 ≤ n ∨ ∃ a b c : ℕ, n = 14 * a + 22 * b + 23 * c := by
  have hgen_below : ∀ x : Fin 56, x.val ∈ exAL →
      ∃ a : Fin 4, ∃ b : Fin 3, ∃ c : Fin 3,
        x.val = 14 * a.val + 22 * b.val + 23 * c.val := by decide
  have hgen_back : ∀ x : Fin 56,
      (∃ a : Fin 4, ∃ b : Fin 3, ∃ c : Fin 3,
        x.val = 14 * a.val + 22 * b.val + 23 * c.val) → x.val ∈ exAL := by decide
  rw [exA_mem_iff]
  constructor
  · rintro (h | h)
    · right
      have hlt := exA_below_lt n h
      rcases hgen_below ⟨n, hlt⟩ h with ⟨a, b, c, heq⟩
      exact ⟨a.val, b.val, c.val, heq⟩
    · left; exact h
  · rintro (h | ⟨a, b, c, rfl⟩)
    · exact Or.inr h
    · by_cases hge : 56 ≤ 14 * a + 22 * b + 23 * c
      · exact Or.inr hge
      · have ha : a < 4 := by omega
        have hb : b < 3 := by omega
        have hc : c < 3 := by omega
        have hlt : 14 * a + 22 * b + 23 * c < 56 := by omega
        exact Or.inl (hgen_back ⟨14 * a + 22 * b + 23 * c, hlt⟩
          ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, rfl⟩)

/-- **Example `ex:counter-A`**: the numerical semigroup `⟨14,22,23⟩ ∪ [56,∞)`
has multiplicity `14`, conductor `56`, `q = 4`, `ρ = 0`, profile `(3,0,0)`,
`|L| = 13`, `e = 7`, `d₄ = 10`, `Ap(S,14) = {0,22,23,44,45,46,57,61,62,63,66,67,68,69}`,
`α = (1,2,0,3,4)`, genus `43`, `W₀ = −1` and `W = 35`. -/
theorem ex_counter_A :
    exAS.mult = 14 ∧ exAS.conductor = 56 ∧ exAS.q = 4 ∧ exAS.rho = 0 ∧
    exAS.L = exAL ∧ exAS.L.card = 13 ∧
    exAS.embeddingDim = 7 ∧ exAS.primitives = exAPrims ∧
    exAS.Pleft = exAPleft ∧ exAS.Pleft.card = 3 ∧
    exAS.p 1 = 3 ∧ exAS.p 2 = 0 ∧ exAS.p 3 = 0 ∧
    exAS.apery = exAApery ∧
    exAS.alpha 0 = 1 ∧ exAS.alpha 1 = 2 ∧ exAS.alpha 2 = 0 ∧
    exAS.alpha 3 = 3 ∧ exAS.alpha 4 = 4 ∧
    exAS.dq = 10 ∧ exAS.genus = 43 ∧ exAS.W0 = -1 ∧ exAS.W = 35 := by
  refine ⟨exA_mult, exA_conductor, exA_q, exA_rho, exA_L_eq, exA_L_card,
    exA_embeddingDim, exA_primitives_eq, exA_Pleft_eq, exA_Pleft_card,
    exA_p_one, exA_p_two, exA_p_three, exA_apery_eq, exA_alpha_zero,
    exA_alpha_one, exA_alpha_two, exA_alpha_three, exA_alpha_four,
    exA_dq, exA_genus, exA_W0, exA_W⟩


/-! ## Example `ex:genus221`: `⟨60, 91, 94, 98⟩ ∪ [240, ∞)` -/

def exBL : Finset ℕ :=
  {0, 60, 91, 94, 98, 120, 151, 154, 158, 180, 182, 185, 188, 189, 192, 196,
    211, 214, 218}

abbrev exBMem (n : ℕ) : Prop := n ∈ exBL ∨ 240 ≤ n

def exBCarrier : Set ℕ := {n | exBMem n}

lemma exB_below_lt : ∀ n ∈ exBL, n < 240 := by decide

lemma exB_add_bounded :
    ∀ a ∈ exBL, ∀ b ∈ exBL, a + b < 240 → a + b ∈ exBL := by decide

lemma exB_zero_mem : (0 : ℕ) ∈ exBCarrier := by
  change exBMem 0
  decide

lemma exB_add_mem {a b : ℕ} (ha : a ∈ exBCarrier) (hb : b ∈ exBCarrier) :
    a + b ∈ exBCarrier := by
  change exBMem (a + b)
  change exBMem a at ha
  change exBMem b at hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · by_cases hlt : a + b < 240
      · exact Or.inl (exB_add_bounded a ha b hb hlt)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

lemma exB_finite_compl : {n : ℕ | n ∉ exBCarrier}.Finite := by
  refine Set.Finite.subset (Set.finite_Iio 240) ?_
  intro n hn
  simp only [Set.mem_Iio]
  by_contra h
  exact hn (Or.inr (Nat.le_of_not_lt h))

lemma exB_exists_gap : {n : ℕ | n ∉ exBCarrier}.Nonempty := by
  refine ⟨239, ?_⟩
  change ¬ exBMem 239
  decide

def exBS : NS where
  carrier := exBCarrier
  zero_mem := exB_zero_mem
  add_mem := fun ha hb => exB_add_mem ha hb
  finite_compl := exB_finite_compl
  exists_gap := exB_exists_gap

lemma exB_mem_iff (n : ℕ) : n ∈ exBS ↔ exBMem n := Iff.rfl

lemma exB_mem_of_ge {n : ℕ} (h : 240 ≤ n) : n ∈ exBS := by
  rw [exB_mem_iff]; exact Or.inr h

lemma exB_notMem_239 : (239 : ℕ) ∉ exBS := by
  rw [exB_mem_iff]; decide

lemma exB_conductor : exBS.conductor = 240 := by
  exact conductor_eq_of_gap_and_tail (S := exBS) (by norm_num) exB_notMem_239
    (fun n h => exB_mem_of_ge h)

lemma exB_L_eq : exBS.L = exBL := by
  exact L_eq_below_of_carrier exB_conductor exB_mem_iff exB_below_lt

lemma exB_L_card : exBS.L.card = 19 := by
  rw [exB_L_eq]; decide

lemma exB_mult : exBS.mult = 60 := by
  have hbelow : ∀ n, n ∈ exBS → n < 240 → n = 0 ∨ 60 ≤ n := by
    intro n hn hlt
    rw [exB_mem_iff] at hn
    rcases hn with h | h
    · have := exB_below_lt n h
      revert n h
      decide
    · omega
  exact mult_eq_of_below (S := exBS) (m := 60) (c := 240) (by norm_num) (by norm_num)
    (by rw [exB_mem_iff]; decide) hbelow

lemma exB_q : exBS.q = 4 := by
  unfold NS.q
  rw [exB_conductor, exB_mult]

lemma exB_rho : exBS.rho = 0 := by
  unfold NS.rho
  rw [exB_q, exB_mult, exB_conductor]

/-! ### Left primitives and profile -/

def exBPleft : Finset ℕ := {60, 91, 94, 98}

lemma exB_Pleft_eq : exBS.Pleft = exBPleft := by
  have hsmall : ∀ x ∈ exBL,
      (0 < x ∧ ∀ y ∈ exBL, 0 < y → y < x → x - y ∉ exBL) ↔
        x ∈ exBPleft := by decide
  ext x
  rw [NS.mem_Pleft, NS.mem_primitives]
  constructor
  · rintro ⟨hprim, hlt⟩
    have hlt240 : x < 240 := by rwa [exB_conductor] at hlt
    have hpos : 0 < x := hprim.2.1
    have hxBL : x ∈ exBL := by
      have hxS := hprim.1
      rw [exB_mem_iff] at hxS
      rcases hxS with h | h
      · exact h
      · omega
    have hcond : ∀ y ∈ exBL, 0 < y → y < x → x - y ∉ exBL := by
      intro y hyBL hy0 hyltx hySubBL
      have hyS : y ∈ exBS := (exB_mem_iff y).2 (Or.inl hyBL)
      have hsubS : x - y ∈ exBS := (exB_mem_iff (x - y)).2 (Or.inl hySubBL)
      have hnot := ((isPrimitive_iff_forall_sub_notMem hpos).1 hprim).2 y
        (Finset.mem_Icc.2 ⟨hy0, by omega⟩) hyS
      exact hnot hsubS
    exact (hsmall x hxBL).1 ⟨hpos, hcond⟩
  · intro hxPl
    have hxBL : x ∈ exBL := by
      have hsub : exBPleft ⊆ exBL := by decide
      exact hsub hxPl
    have hsmallx := (hsmall x hxBL).2 hxPl
    have hpos : 0 < x := hsmallx.1
    have hcond := hsmallx.2
    have hxS : x ∈ exBS := (exB_mem_iff x).2 (Or.inl hxBL)
    have hxlt240 : x < 240 := exB_below_lt x hxBL
    have hprim : exBS.IsPrimitive x := by
      rw [isPrimitive_iff_forall_sub_notMem hpos]
      refine ⟨hxS, ?_⟩
      intro y hy hyS hsubS
      have hy_pos : 0 < y := (Finset.mem_Icc.1 hy).1
      have hyle : y ≤ x - 1 := (Finset.mem_Icc.1 hy).2
      have hyltx : y < x := by omega
      have hyBL : y ∈ exBL := by
        rw [exB_mem_iff] at hyS
        rcases hyS with h | h
        · exact h
        · omega
      have hsubBL : x - y ∈ exBL := by
        rw [exB_mem_iff] at hsubS
        rcases hsubS with h | h
        · exact h
        · omega
      exact hcond y hyBL hy_pos hyltx hsubBL
    exact ⟨hprim, by rw [exB_conductor]; exact exB_below_lt x hxBL⟩

lemma exB_Pleft_card : exBS.Pleft.card = 4 := by
  rw [exB_Pleft_eq]; decide

lemma exB_Plevel_one_eq : exBS.Plevel 1 = exBPleft := by
  ext x
  rw [NS.mem_Plevel, NS.inLevel, exB_mult, exB_rho]
  constructor
  · rintro ⟨hxS, ⟨h1, h2⟩, hxP⟩
    have hxPl : x ∈ exBS.Pleft := by
      rw [NS.mem_Pleft]; exact ⟨hxP, by (rw [exB_conductor]; omega)⟩
    rwa [exB_Pleft_eq] at hxPl
  · intro hxPl
    have hPl : x ∈ exBS.Pleft := by rwa [exB_Pleft_eq]
    have hmemP := (NS.mem_Pleft).1 hPl
    have hprimS : x ∈ exBS := ((NS.mem_primitives).1 hmemP.1).1
    have hset : x = 60 ∨ x = 91 ∨ x = 94 ∨ x = 98 := by
      simpa [exBPleft] using hxPl
    rcases hset with rfl | rfl | rfl | rfl <;>
      exact ⟨hprimS, ⟨by omega, by omega⟩, hmemP.1⟩

lemma exB_Plevel_two_eq : exBS.Plevel 2 = ∅ := by
  ext x
  rw [NS.mem_Plevel, NS.inLevel, exB_mult, exB_rho]
  constructor
  · rintro ⟨hxS, ⟨h1, h2⟩, hxP⟩
    have hxPl : x ∈ exBS.Pleft := by
      rw [NS.mem_Pleft]; exact ⟨hxP, by (rw [exB_conductor]; omega)⟩
    rw [exB_Pleft_eq] at hxPl
    have hset : x = 60 ∨ x = 91 ∨ x = 94 ∨ x = 98 := by
      simpa [exBPleft] using hxPl
    rcases hset with rfl | rfl | rfl | rfl <;> omega
  · intro hx
    simp at hx

lemma exB_Plevel_three_eq : exBS.Plevel 3 = ∅ := by
  ext x
  rw [NS.mem_Plevel, NS.inLevel, exB_mult, exB_rho]
  constructor
  · rintro ⟨hxS, ⟨h1, h2⟩, hxP⟩
    have hxPl : x ∈ exBS.Pleft := by
      rw [NS.mem_Pleft]; exact ⟨hxP, by (rw [exB_conductor]; omega)⟩
    rw [exB_Pleft_eq] at hxPl
    have hset : x = 60 ∨ x = 91 ∨ x = 94 ∨ x = 98 := by
      simpa [exBPleft] using hxPl
    rcases hset with rfl | rfl | rfl | rfl <;> omega
  · intro hx
    simp at hx

lemma exB_p_one : exBS.p 1 = 4 := by
  unfold NS.p
  rw [exB_Plevel_one_eq]
  decide

lemma exB_p_two : exBS.p 2 = 0 := by
  unfold NS.p
  rw [exB_Plevel_two_eq]
  simp

lemma exB_p_three : exBS.p 3 = 0 := by
  unfold NS.p
  rw [exB_Plevel_three_eq]
  simp

/-! ### Apéry levels and `α` -/

lemma mem_Xlevel_iff_isApery {S : NS} {j x : ℕ} :
    x ∈ S.Xlevel j ↔ S.IsApery x ∧ S.inLevel j x := by
  rw [NS.mem_Xlevel, NS.mem_apery]

lemma mem_XqMinusP_iff_isApery {S : NS} {x : ℕ} :
    x ∈ S.XqMinusP ↔
      S.IsApery x ∧ S.inLevel S.q x ∧ x ∉ S.primitives := by
  unfold NS.XqMinusP
  rw [Finset.mem_filter, mem_Xlevel_iff_isApery]
  tauto

lemma exB_Xlevel_zero_eq : exBS.Xlevel 0 = {0} := by
  have hchk : ∀ x : Fin 300,
      ((exBMem x.val ∧ (x.val < 60 ∨ ¬ exBMem (x.val - 60))) ∧
        0 * 60 - 0 ≤ x.val ∧ x.val < (0 + 1) * 60 - 0) ↔
          x.val ∈ ({0} : Finset ℕ) := by decide
  have hTlt : ∀ x ∈ ({0} : Finset ℕ), x < 300 := by decide
  ext x
  rw [mem_Xlevel_iff_isApery, NS.IsApery, NS.inLevel, exB_mem_iff, exB_mult, exB_rho]
  constructor
  · rintro ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
    have hlt : x < 300 := by omega
    exact (hchk ⟨x, hlt⟩).1 ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exB_Xlevel_one_eq : exBS.Xlevel 1 = {91, 94, 98} := by
  have hchk : ∀ x : Fin 300,
      ((exBMem x.val ∧ (x.val < 60 ∨ ¬ exBMem (x.val - 60))) ∧
        1 * 60 - 0 ≤ x.val ∧ x.val < (1 + 1) * 60 - 0) ↔
          x.val ∈ ({91, 94, 98} : Finset ℕ) := by decide
  have hTlt : ∀ x ∈ ({91, 94, 98} : Finset ℕ), x < 300 := by decide
  ext x
  rw [mem_Xlevel_iff_isApery, NS.IsApery, NS.inLevel, exB_mem_iff, exB_mult, exB_rho]
  constructor
  · rintro ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
    have hlt : x < 300 := by omega
    exact (hchk ⟨x, hlt⟩).1 ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

lemma exB_Xlevel_two_eq : exBS.Xlevel 2 = ∅ := by
  have hchk : ∀ x : Fin 300,
      ((exBMem x.val ∧ (x.val < 60 ∨ ¬ exBMem (x.val - 60))) ∧
        2 * 60 - 0 ≤ x.val ∧ x.val < (2 + 1) * 60 - 0) ↔
          x.val ∈ (∅ : Finset ℕ) := by decide
  ext x
  rw [mem_Xlevel_iff_isApery, NS.IsApery, NS.inLevel, exB_mem_iff, exB_mult, exB_rho]
  constructor
  · rintro ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
    have hlt : x < 300 := by omega
    exact (hchk ⟨x, hlt⟩).1 ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
  · intro hx
    simp at hx

lemma exB_Xlevel_three_eq : exBS.Xlevel 3 = {182, 185, 188, 189, 192, 196} := by
  have hchk : ∀ x : Fin 300,
      ((exBMem x.val ∧ (x.val < 60 ∨ ¬ exBMem (x.val - 60))) ∧
        3 * 60 - 0 ≤ x.val ∧ x.val < (3 + 1) * 60 - 0) ↔
          x.val ∈ ({182, 185, 188, 189, 192, 196} : Finset ℕ) := by decide
  have hTlt : ∀ x ∈ ({182, 185, 188, 189, 192, 196} : Finset ℕ), x < 300 := by decide
  ext x
  rw [mem_Xlevel_iff_isApery, NS.IsApery, NS.inLevel, exB_mem_iff, exB_mult, exB_rho]
  constructor
  · rintro ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
    have hlt : x < 300 := by omega
    exact (hchk ⟨x, hlt⟩).1 ⟨⟨hxM, hltOrNot⟩, h1, h2⟩
  · intro hxT
    have hlt := hTlt x hxT
    exact (hchk ⟨x, hlt⟩).2 hxT

def exBDq : Finset ℕ :=
  {240, 242, 245, 248, 249, 252, 256, 271, 273, 274, 276, 278, 279, 280, 282,
    283, 286, 287, 290, 294}

lemma exB_Dq_eq : exBS.Dq = exBDq := by
  have hTlt : ∀ x ∈ exBDq, x < 300 := by decide
  have hchk : ∀ x : Fin 300,
      (240 ≤ x.val ∧ x.val < 300 ∧
        ∃ y ∈ exBL, 0 < y ∧ y < x.val ∧ x.val - y ∈ exBL) ↔
          x.val ∈ exBDq := by decide
  ext x
  rw [NS.mem_Dq]
  have hiff : exBS.inLevel exBS.q x ↔
      exBS.conductor ≤ x ∧ x < exBS.conductor + exBS.mult :=
    NS.inLevel_q_iff (S := exBS) (n := x)
  constructor
  · rintro ⟨hxS, hlev, hnotP⟩
    have hlev' := hiff.1 hlev
    clear hxS hlev
    simp only [exB_conductor, exB_mult] at hlev'
    have hxS : x ∈ exBS := exBS.mem_of_conductor_le (by rw [exB_conductor]; exact hlev'.1)
    have hpos : 0 < x := by omega
    have hnotPrim : ¬ exBS.IsPrimitive x := by
      intro hp
      exact hnotP ((NS.mem_primitives).2 hp)
    have hex : ∃ y ∈ exBL, 0 < y ∧ y < x ∧ x - y ∈ exBL := by
      by_contra hno
      apply hnotPrim
      rw [isPrimitive_iff_forall_sub_notMem hpos]
      refine ⟨hxS, ?_⟩
      intro y hy hyS hsubS
      have hypos : 0 < y := (Finset.mem_Icc.1 hy).1
      have hyle : y ≤ x - 1 := (Finset.mem_Icc.1 hy).2
      have hsubpos : 0 < x - y := by omega
      have hy60 : 60 ≤ y := by
        have := NS.mult_le (S := exBS) hyS hypos
        rwa [exB_mult] at this
      have hz60 : 60 ≤ x - y := by
        have := NS.mult_le (S := exBS) hsubS hsubpos
        rwa [exB_mult] at this
      have hyBL : y ∈ exBL := by
        rw [exB_mem_iff] at hyS
        rcases hyS with h | h
        · exact h
        · omega
      have hsubBL : x - y ∈ exBL := by
        rw [exB_mem_iff] at hsubS
        rcases hsubS with h | h
        · exact h
        · omega
      exact hno ⟨y, hyBL, hypos, by omega, hsubBL⟩
    have hlt : x < 300 := by omega
    have hc := (hchk ⟨x, hlt⟩).1
    dsimp only at hc
    change (240 ≤ x ∧ x < 300 ∧
      ∃ y ∈ exBL, 0 < y ∧ y < x ∧ x - y ∈ exBL) → x ∈ exBDq at hc
    exact hc ⟨by omega, by omega, hex⟩
  · intro hxT
    have hlt := hTlt x hxT
    have h := (hchk ⟨x, hlt⟩).2 hxT
    dsimp only at h
    change 240 ≤ x ∧ x < 300 ∧
      ∃ y ∈ exBL, 0 < y ∧ y < x ∧ x - y ∈ exBL at h
    have hxS : x ∈ exBS := exBS.mem_of_conductor_le (by rw [exB_conductor]; exact h.1)
    have hlev : exBS.inLevel exBS.q x := by
      rw [hiff, exB_conductor, exB_mult]
      exact ⟨h.1, h.2.1⟩
    have hnotPrim : ¬ exBS.IsPrimitive x := by
      rintro hp
      rcases h.2.2 with ⟨y, hyBL, hypos, hylt, hsubBL⟩
      have hyS : y ∈ exBS := (exB_mem_iff y).2 (Or.inl hyBL)
      have hsubS : x - y ∈ exBS := (exB_mem_iff (x - y)).2 (Or.inl hsubBL)
      have hnot := ((isPrimitive_iff_forall_sub_notMem (by omega : 0 < x)).1 hp).2 y
        (Finset.mem_Icc.2 ⟨hypos, by omega⟩) hyS
      exact hnot hsubS
    have hnotP : x ∉ exBS.primitives := by
      intro hmemP
      exact hnotPrim ((NS.mem_primitives).1 hmemP)
    exact ⟨hxS, hlev, hnotP⟩

lemma exB_dq : exBS.dq = 20 := by
  unfold NS.dq
  rw [exB_Dq_eq]
  decide

def exBXqMinusP : Finset ℕ :=
  {273, 276, 279, 280, 282, 283, 286, 287, 290, 294}

lemma exB_XqMinusP_eq : exBS.XqMinusP = exBXqMinusP := by
  have hTlt : ∀ x ∈ exBXqMinusP, x < 300 := by decide
  have hchk : ∀ x : Fin 300,
      ((exBMem x.val ∧ (x.val < 60 ∨ ¬ exBMem (x.val - 60))) ∧
        x.val ∈ exBDq) ↔ x.val ∈ exBXqMinusP := by decide
  have hDqmem : ∀ x, x ∈ exBS.Dq ↔ x ∈ exBDq := by
    intro x; rw [exB_Dq_eq]
  ext x
  rw [mem_XqMinusP_iff_isApery]
  constructor
  · rintro ⟨hAp, hlev, hnotP⟩
    have hlt : x < 300 := by
      have h' := (NS.inLevel_q_iff (S := exBS) (n := x)).1 hlev
      simp only [exB_conductor, exB_mult] at h'
      omega
    have hAp' : exBMem x ∧ (x < 60 ∨ ¬ exBMem (x - 60)) := by
      rw [NS.IsApery, exB_mem_iff, exB_mult] at hAp
      exact hAp
    have hDq : x ∈ exBDq := hDqmem x |>.1 (by
      rw [NS.mem_Dq]
      exact ⟨hAp.1, hlev, hnotP⟩)
    have hc := (hchk ⟨x, hlt⟩).1
    change ((exBMem x ∧ (x < 60 ∨ ¬ exBMem (x - 60))) ∧ x ∈ exBDq) →
      x ∈ exBXqMinusP at hc
    exact hc ⟨hAp', hDq⟩
  · intro hxT
    have hlt := hTlt x hxT
    have hc := (hchk ⟨x, hlt⟩).2 hxT
    change ((exBMem x ∧ (x < 60 ∨ ¬ exBMem (x - 60))) ∧ x ∈ exBDq) at hc
    have hAp' := hc.1
    have hDq := hc.2
    have hDq' := (NS.mem_Dq).1 ((hDqmem x).2 hDq)
    have hAp : exBS.IsApery x := by
      rw [NS.IsApery, exB_mem_iff, exB_mult]
      exact hAp'
    exact ⟨hAp, hDq'.2.1, hDq'.2.2⟩

lemma exB_alpha_zero : exBS.alpha 0 = 1 := by
  unfold NS.alpha
  rw [exB_q]
  norm_num
  rw [exB_Xlevel_zero_eq]
  decide

lemma exB_alpha_one : exBS.alpha 1 = 3 := by
  unfold NS.alpha
  rw [exB_q]
  norm_num
  rw [exB_Xlevel_one_eq]
  decide

lemma exB_alpha_two : exBS.alpha 2 = 0 := by
  unfold NS.alpha
  rw [exB_q]
  norm_num
  rw [exB_Xlevel_two_eq]

lemma exB_alpha_three : exBS.alpha 3 = 6 := by
  unfold NS.alpha
  rw [exB_q]
  norm_num
  rw [exB_Xlevel_three_eq]
  decide

lemma exB_alpha_four : exBS.alpha 4 = 10 := by
  unfold NS.alpha
  rw [exB_q]
  norm_num
  rw [exB_XqMinusP_eq]
  decide

lemma exB_p_four : exBS.p 4 = 40 := by
  have h := NS.p_q_add_dq exBS
  rw [exB_q, exB_mult, exB_dq] at h
  omega

lemma exB_embeddingDim : exBS.embeddingDim = 44 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, exB_Pleft_card, exB_q, exB_p_four]

lemma exB_genus : exBS.genus = 221 := by
  rw [genus_eq_conductor_sub_L_card, exB_conductor, exB_L_card]

lemma exB_W0 : exBS.W0 = -4 := by
  unfold NS.W0
  rw [exB_Pleft_card, exB_L_card, exB_q, exB_dq, exB_rho]
  norm_num

lemma exB_W0_choose : exBS.W0 = -((Nat.choose 4 3 : ℕ) : ℤ) := by
  rw [exB_W0]; norm_num

lemma exB_W : exBS.W = 596 := by
  unfold NS.W
  rw [exB_embeddingDim, exB_L_card, exB_conductor]
  norm_num

lemma exB_generated_iff (n : ℕ) :
    n ∈ exBS ↔ 240 ≤ n ∨
      ∃ a b c d : ℕ, n = 60 * a + 91 * b + 94 * c + 98 * d := by
  have hgen_below : ∀ x ∈ exBL,
      ∃ a : Fin 4, ∃ b : Fin 3, ∃ c : Fin 3, ∃ d : Fin 3,
        x = 60 * a.val + 91 * b.val + 94 * c.val + 98 * d.val := by decide
  have hgen_back : ∀ a : Fin 4, ∀ b : Fin 3, ∀ c : Fin 3, ∀ d : Fin 3,
      60 * a.val + 91 * b.val + 94 * c.val + 98 * d.val < 240 →
        60 * a.val + 91 * b.val + 94 * c.val + 98 * d.val ∈ exBL := by decide
  rw [exB_mem_iff]
  constructor
  · rintro (h | h)
    · right
      rcases hgen_below n h with ⟨a, b, c, d, heq⟩
      exact ⟨a.val, b.val, c.val, d.val, heq⟩
    · left; exact h
  · rintro (h | ⟨a, b, c, d, rfl⟩)
    · exact Or.inr h
    · by_cases hge : 240 ≤ 60 * a + 91 * b + 94 * c + 98 * d
      · exact Or.inr hge
      · have ha : a < 4 := by omega
        have hb : b < 3 := by omega
        have hc : c < 3 := by omega
        have hd : d < 3 := by omega
        have hlt : 60 * a + 91 * b + 94 * c + 98 * d < 240 := by omega
        exact Or.inl (hgen_back ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hlt)

theorem ex_genus221 :
    exBS.mult = 60 ∧ exBS.conductor = 240 ∧ exBS.q = 4 ∧ exBS.rho = 0 ∧
    exBS.L = exBL ∧ exBS.L.card = 19 ∧
    exBS.Pleft = exBPleft ∧ exBS.Pleft.card = 4 ∧
    exBS.p 1 = 4 ∧ exBS.p 2 = 0 ∧ exBS.p 3 = 0 ∧ exBS.p 4 = 40 ∧
    exBS.alpha 0 = 1 ∧ exBS.alpha 1 = 3 ∧ exBS.alpha 2 = 0 ∧
    exBS.alpha 3 = 6 ∧ exBS.alpha 4 = 10 ∧
    exBS.dq = 20 ∧ exBS.embeddingDim = 44 ∧ exBS.genus = 221 ∧
    exBS.W0 = -4 ∧ exBS.W0 = -((Nat.choose 4 3 : ℕ) : ℤ) ∧ exBS.W = 596 := by
  refine ⟨exB_mult, exB_conductor, exB_q, exB_rho, exB_L_eq, exB_L_card,
    exB_Pleft_eq, exB_Pleft_card, exB_p_one, exB_p_two, exB_p_three, exB_p_four,
    exB_alpha_zero, exB_alpha_one, exB_alpha_two, exB_alpha_three, exB_alpha_four,
    exB_dq, exB_embeddingDim, exB_genus, exB_W0, exB_W0_choose, exB_W⟩


end NumericalSemigroup

#print axioms NumericalSemigroup.ef43_family
#print axioms NumericalSemigroup.refute_EF43_conjecture
#print axioms NumericalSemigroup.refute_EF43_conjecture_with_conj42_remark
#print axioms NumericalSemigroup.ef43_alpha_zero
#print axioms NumericalSemigroup.ef43_alpha_vector
#print axioms NumericalSemigroup.ef43_dq_eq_sum_alpha
#print axioms NumericalSemigroup.ef43_profile
#print axioms NumericalSemigroup.ef43_embeddingDim_decomp
#print axioms NumericalSemigroup.ef43_W0_numeric
#print axioms NumericalSemigroup.ef43_W0_ge_five
#print axioms NumericalSemigroup.ef43_conjecture42_not_refuted
#print axioms NumericalSemigroup.ef43_not_refutes_conjecture42

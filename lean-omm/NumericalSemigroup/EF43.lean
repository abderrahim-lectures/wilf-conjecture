import NumericalSemigroup.Basic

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

/-- The numerical semigroup `S_m = ⟨m, m+2, m+3⟩ ∪ [3m+2, ∞)`. -/
def EF43S (m : ℕ) (hm : 10 ≤ m) : NS where
  carrier := fun n => EF43Below m n ∨ 3 * m + 2 ≤ n
  zero_mem := Or.inl (by simp [EF43Below])
  add_mem := by
    intro a b ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact ef43_below_closed hm a ha b hb
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio (3 * m + 2))
    intro n hn
    exact Nat.lt_of_not_ge (fun hge => hn (Or.inr hge))
  exists_gap := ⟨3 * m + 1, by
    rintro (h | h)
    · exact ef43_not_below_three_m_add_one hm h
    · omega⟩

lemma ef43_mem_iff {m : ℕ} (hm : 10 ≤ m) {n : ℕ} :
    n ∈ EF43S m hm ↔ EF43Below m n ∨ 3 * m + 2 ≤ n := Iff.rfl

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

lemma ef43_alpha_one {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 1 = 0 := by
  unfold NS.alpha
  rw [if_pos (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_one_eq hm]
  simp

lemma ef43_alpha_two {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 2 = 2 := by
  unfold NS.alpha
  rw [if_pos (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_two_eq hm]
  rw [Finset.card_pair (by omega)]

lemma ef43_alpha_three {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 3 = 3 := by
  unfold NS.alpha
  rw [if_pos (by rw [ef43_q_eq hm]; norm_num), ef43_Xlevel_three_eq hm]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_pair (by omega)]

lemma ef43_alpha_four {m : ℕ} (hm : 10 ≤ m) : (EF43S m hm).alpha 4 = 3 := by
  unfold NS.alpha
  rw [if_neg (by rw [ef43_q_eq hm]; norm_num), if_pos (by rw [ef43_q_eq hm])]
  rw [ef43_XqMinusP_eq hm]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_pair (by omega)]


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

/-! ### The main theorems -/

/-- For every `m ≥ 10`, the semigroup `S_m = ⟨m, m+2, m+3⟩_{3m+2}` has
`q = 4`, `ρ = m−2`, `|P ∩ L| = 3`, profile `(1,2,0)`, `α = (1,0,2,3,3)`,
`W₀ = m−5`, `W₀ − ρ = −3` and `W = 8m−68`. -/
theorem ef43_family (m : ℕ) (hm : 10 ≤ m) :
    (EF43S m hm).mult = m ∧ (EF43S m hm).conductor = 3 * m + 2 ∧
    (EF43S m hm).q = 4 ∧ (EF43S m hm).rho = m - 2 ∧
    (EF43S m hm).Pleft.card = 3 ∧ (EF43S m hm).L.card = 11 ∧
    (EF43S m hm).p 1 = 1 ∧ (EF43S m hm).p 2 = 2 ∧ (EF43S m hm).p 3 = 0 ∧
    (EF43S m hm).alpha 1 = 0 ∧ (EF43S m hm).alpha 2 = 2 ∧
    (EF43S m hm).alpha 3 = 3 ∧ (EF43S m hm).alpha 4 = 3 ∧
    (EF43S m hm).dq = 9 ∧ (EF43S m hm).embeddingDim = m - 6 ∧
    (EF43S m hm).W0 = (m : ℤ) - 5 ∧
    (EF43S m hm).W0 - ((EF43S m hm).rho : ℤ) = -3 ∧
    (EF43S m hm).W = 8 * (m : ℤ) - 68 :=
  ⟨ef43_mult_eq hm, ef43_conductor_eq hm, ef43_q_eq hm, ef43_rho_eq hm,
    ef43_Pleft_card hm, ef43_L_card hm, ef43_p_one hm, ef43_p_two hm, ef43_p_three hm,
    ef43_alpha_one hm, ef43_alpha_two hm, ef43_alpha_three hm, ef43_alpha_four hm,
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

end NumericalSemigroup

#print axioms NumericalSemigroup.refute_EF43_conjecture
#print axioms NumericalSemigroup.ef43_family

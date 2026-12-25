import RITBase
open MeasureTheory

namespace SimplexRIT

noncomputable section

abbrev E3 := Fin 3 → ℝ

def BD (d : ℝ) : Set E3 :=
  {z | (∑ i, max (z i) 0) ≤ d ∧ (∑ i, max (-z i) 0) ≤ d}

lemma BD_symm (d : ℝ) {z : E3} (hz : z ∈ BD d) : -z ∈ BD d := by
  rcases hz with ⟨h1, h2⟩
  constructor
  · simpa [Pi.neg_apply, neg_neg] using h2
  · simpa [Pi.neg_apply, neg_neg] using h1

lemma max_add_le (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
  have hx : x ≤ max x 0 := le_max_left _ _
  have hy : y ≤ max y 0 := le_max_left _ _
  have h0 : 0 ≤ max x 0 := le_max_right _ _
  have h0' : 0 ≤ max y 0 := le_max_right _ _
  apply max_le
  · nlinarith
  · nlinarith

lemma BD_convex (d : ℝ) : Convex ℝ (BD d) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  constructor
  · calc ∑ i, max ((a • x + b • y) i) 0
        = ∑ i, max (a * x i + b * y i) 0 := by
          apply Finset.sum_congr rfl; intro i _; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ i, (a * max (x i) 0 + b * max (y i) 0) := by
          apply Finset.sum_le_sum; intro i _
          exact max_add_le a b (x i) (y i) ha hb
      _ = a * (∑ i, max (x i) 0) + b * (∑ i, max (y i) 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * d + b * d := by gcongr
      _ = d := by rw [← add_mul, hab, one_mul]
  · calc ∑ i, max (-(a • x + b • y) i) 0
        = ∑ i, max (a * (-(x i)) + b * (-(y i))) 0 := by
          apply Finset.sum_congr rfl; intro i _
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf
      _ ≤ ∑ i, (a * max (-(x i)) 0 + b * max (-(y i)) 0) := by
          apply Finset.sum_le_sum; intro i _
          exact max_add_le a b (-(x i)) (-(y i)) ha hb
      _ = a * (∑ i, max (-(x i)) 0) + b * (∑ i, max (-(y i)) 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * d + b * d := by gcongr
      _ = d := by rw [← add_mul, hab, one_mul]

def cell (N : ℕ) (n : Fin 3 → ℤ) : Set E3 :=
  Set.univ.pi fun i => Set.Ico ((n i : ℝ) / N) (((n i : ℝ) + 1) / N)

lemma measurableSet_cell (N : ℕ) (n : Fin 3 → ℤ) : MeasurableSet (cell N n) := by
  unfold cell
  exact MeasurableSet.pi Set.countable_univ fun i _ => measurableSet_Ico

lemma volume_cell_real {N : ℕ} (hN : 0 < N) (n : Fin 3 → ℤ) :
    volume.real (cell N n) = (1 / (N : ℝ)) ^ 3 := by
  unfold cell
  have hle : (fun i : Fin 3 => (n i : ℝ) / N) ≤ (fun i : Fin 3 => ((n i : ℝ) + 1) / N) := by
    intro i
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    apply div_le_div_of_nonneg_right _ hNpos.le
    linarith
  rw [Measure.real, Real.volume_pi_Ico_toReal hle]
  have hprod : (∏ i : Fin 3, (((n i : ℝ) + 1) / N - (n i : ℝ) / N)) =
      ∏ _i : Fin 3, (1 / (N : ℝ)) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hprod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma cell_disjoint {N : ℕ} (hN : 0 < N) {n m : Fin 3 → ℤ} (hne : n ≠ m) :
    Disjoint (cell N n) (cell N m) := by
  rw [Set.disjoint_left]
  intro z hzn hzm
  apply hne
  funext i
  have h1 := hzn i (Set.mem_univ i)
  have h2 := hzm i (Set.mem_univ i)
  simp only [Set.mem_Ico] at h1 h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt1 : (n i : ℝ) < (n i : ℝ) + 1 := by linarith
  have hlt2 : (m i : ℝ) < (m i : ℝ) + 1 := by linarith
  have hdiv1 : (n i : ℝ) / N < ((n i : ℝ) + 1) / N := by exact div_lt_div_of_pos_right hlt1 hNpos
  have hdiv2 : (m i : ℝ) / N < ((m i : ℝ) + 1) / N := by exact div_lt_div_of_pos_right hlt2 hNpos
  have hle1 : (n i : ℝ) ≤ (m i : ℝ) := by
    by_contra hnot
    have hlt : (m i : ℝ) < (n i : ℝ) := by linarith
    have hlti : m i < n i := Int.cast_lt.mp hlt
    have h1 : (m i : ℝ) + 1 ≤ (n i : ℝ) := by
      have : m i + 1 ≤ n i := by omega
      exact_mod_cast this
    have hdiv : ((m i : ℝ) + 1) / N ≤ (n i : ℝ) / N := by
      exact div_le_div_of_nonneg_right h1 hNpos.le
    linarith
  have hle2 : (m i : ℝ) ≤ (n i : ℝ) := by
    by_contra hnot
    have hlt : (n i : ℝ) < (m i : ℝ) := by linarith
    have hlti : n i < m i := Int.cast_lt.mp hlt
    have h1 : (n i : ℝ) + 1 ≤ (m i : ℝ) := by
      have : n i + 1 ≤ m i := by omega
      exact_mod_cast this
    have hdiv : ((n i : ℝ) + 1) / N ≤ (m i : ℝ) / N := by
      exact div_le_div_of_nonneg_right h1 hNpos.le
    linarith
  exact_mod_cast le_antisymm hle1 hle2

end

end SimplexRIT
open MeasureTheory

namespace SimplexRIT

noncomputable section

lemma count_two_le_card (s : Multiset (Fin 4)) (a b : Fin 4) (hab : a ≠ b) :
    s.count a + s.count b ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.card_cons, Multiset.count_cons, Multiset.count_cons]
    by_cases hya : y = a
    · subst hya
      have hba : b ≠ y := fun h => hab h.symm
      simp [hba]
      omega
    · have hay : a ≠ y := fun h => hya h.symm
      by_cases hyb : y = b
      · subst hyb
        simp [hay]
        omega
      · have hby : b ≠ y := fun h => hyb h.symm
        simp [hay, hby]
        omega

lemma sum_count_fin4 (s : Multiset (Fin 4)) :
    ∑ x : Fin 4, s.count x = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons]
    have h : ∀ x : Fin 4, (a ::ₘ s).count x = s.count x + (if x = a then 1 else 0) := by
      intro x
      by_cases hx : x = a <;> simp [Multiset.count_cons, hx]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih]
    simp

lemma sum_count_fin3 (s : Multiset (Fin 3)) :
    ∑ x : Fin 3, s.count x = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons]
    have h : ∀ x : Fin 3, (a ::ₘ s).count x = s.count x + (if x = a then 1 else 0) := by
      intro x
      by_cases hx : x = a <;> simp [Multiset.count_cons, hx]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih]
    simp

end
end SimplexRIT

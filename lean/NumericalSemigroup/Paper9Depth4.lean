import NumericalSemigroup.Paper9Core

namespace NumericalSemigroup.Paper9

open scoped BigOperators

/-- The three degree-two shift sums in Theorem B. -/
def pShift (u v : ℤ) : Fin 3 → ℤ
  | 0 => 2 * u
  | 1 => u + v
  | 2 => 2 * v

/-- The four degree-three shift sums in Theorem B. -/
def qShift (u v : ℤ) : Fin 4 → ℤ
  | 0 => 3 * u
  | 1 => 2 * u + v
  | 2 => u + 2 * v
  | 3 => 3 * v

/-- The five degree-four shift sums in Theorem B. -/
def rShift (u v : ℤ) : Fin 5 → ℤ
  | 0 => 4 * u
  | 1 => 3 * u + v
  | 2 => 2 * u + 2 * v
  | 3 => u + 3 * v
  | 4 => 4 * v

def pIndex : Finset (Fin 3) := {0, 1, 2}
def qIndex : Finset (Fin 4) := {0, 1, 2, 3}
def rIndex : Finset (Fin 5) := {0, 1, 2, 3, 4}

/-- Indices whose degree-two sum lies below the top-box endpoint. -/
def pBelow (u v τ : ℤ) : Finset (Fin 3) :=
  pIndex.filter fun i => pShift u v i < τ

/-- Indices whose degree-two sum lies at or above the top-box endpoint. -/
def pAbove (u v τ : ℤ) : Finset (Fin 3) :=
  pIndex.filter fun i => ¬pShift u v i < τ

/-- Indices whose degree-three sum lies below the top-box endpoint. -/
def qBelow (u v τ : ℤ) : Finset (Fin 4) :=
  qIndex.filter fun i => qShift u v i < τ

/-- Indices whose shifted degree-three sum lies in the top box. -/
def qMiddle (u v m τ : ℤ) : Finset (Fin 4) :=
  qIndex.filter fun i => ¬qShift u v i < τ ∧ qShift u v i < m + τ

/-- Indices whose degree-four sum lies below the top-box endpoint. -/
def rBelow (u v τ : ℤ) : Finset (Fin 5) :=
  rIndex.filter fun i => rShift u v i < τ

/-- The lower shifted Apéry levels `A₀ ∪ A₁`. -/
def lower01 (u v : ℤ) : Finset ℤ := {0, u, v}

/-- The explicit level-two set in equation (eq:sets). -/
def modelA2 (u v τ : ℤ) : Finset ℤ :=
  (pBelow u v τ).image (pShift u v) \ {u, v}

/-- The explicit level-three set in equation (eq:sets). -/
def modelA3 (u v m τ : ℤ) : Finset ℤ :=
  ((pAbove u v τ).image (fun i => pShift u v i - m) ∪
    (qBelow u v τ).image (qShift u v)) \
    (lower01 u v ∪ modelA2 u v τ)

/-- The explicit level-four set in equation (eq:sets). -/
def modelA4 (u v m τ : ℤ) : Finset ℤ :=
  ((qMiddle u v m τ).image (fun i => qShift u v i - m) ∪
    (rBelow u v τ).image (rShift u v)) \
    (lower01 u v ∪ modelA2 u v τ ∪ modelA3 u v m τ)

lemma card_modelA3_le_index_sum (u v m τ : ℤ) :
    (modelA3 u v m τ).card ≤ (pAbove u v τ).card + (qBelow u v τ).card := by
  classical
  calc
    (modelA3 u v m τ).card ≤
        ((pAbove u v τ).image (fun i => pShift u v i - m) ∪
          (qBelow u v τ).image (qShift u v)).card :=
      Finset.card_le_card (Finset.sdiff_subset)
    _ ≤ ((pAbove u v τ).image (fun i => pShift u v i - m)).card +
          ((qBelow u v τ).image (qShift u v)).card :=
      Finset.card_union_le _ _
    _ ≤ (pAbove u v τ).card + (qBelow u v τ).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le

lemma card_modelA4_le_index_sum (u v m τ : ℤ) :
    (modelA4 u v m τ).card ≤ (qMiddle u v m τ).card + (rBelow u v τ).card := by
  classical
  calc
    (modelA4 u v m τ).card ≤
        ((qMiddle u v m τ).image (fun i => qShift u v i - m) ∪
          (rBelow u v τ).image (rShift u v)).card :=
      Finset.card_le_card Finset.sdiff_subset
    _ ≤ ((qMiddle u v m τ).image (fun i => qShift u v i - m)).card +
          ((rBelow u v τ).image (rShift u v)).card :=
      Finset.card_union_le _ _
    _ ≤ (qMiddle u v m τ).card + (rBelow u v τ).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le

lemma index_sum_three_le_four (u v τ : ℤ) (hu : 0 < u) (huv : u < v) :
    (pAbove u v τ).card + (qBelow u v τ).card ≤ 4 := by
  classical
  by_cases h2 : 2 * v < τ
  · have h0 : 2 * u < τ := by omega
    have h1 : u + v < τ := by omega
    have hp : (pAbove u v τ).card = 0 := by
      simp [pAbove, pIndex, pShift, h0, h1, h2]
    have hq : (qBelow u v τ).card ≤ 4 := by
      calc
        (qBelow u v τ).card ≤ qIndex.card := by
          unfold qBelow
          exact Finset.card_le_card (Finset.filter_subset _ _)
        _ = 4 := by decide
    omega
  · by_cases h1 : u + v < τ
    · have h0 : 2 * u < τ := by omega
      have hq2 : ¬u + 2 * v < τ := by omega
      have hq3 : ¬3 * v < τ := by omega
      have hpSet : pAbove u v τ = {2} := by
        ext i
        fin_cases i <;> simp [pAbove, pIndex, pShift] at * <;> omega
      have hp : (pAbove u v τ).card = 1 := by rw [hpSet]; decide
      have hsub : qBelow u v τ ⊆ {0, 1} := by
        intro i hi
        rw [qBelow, Finset.mem_filter] at hi
        fin_cases i <;> simp_all [qIndex, qShift] <;> omega
      have hq : (qBelow u v τ).card ≤ 2 := by
        calc
          (qBelow u v τ).card ≤ ({0, 1} : Finset (Fin 4)).card :=
            Finset.card_le_card hsub
          _ = 2 := by decide
      omega
    · have hq1 : ¬2 * u + v < τ := by omega
      have hq2 : ¬u + 2 * v < τ := by omega
      have hq3 : ¬3 * v < τ := by omega
      have hsub : qBelow u v τ ⊆ {0} := by
        intro i hi
        rw [qBelow, Finset.mem_filter] at hi
        fin_cases i <;> simp_all [qIndex, qShift] <;> omega
      have hq : (qBelow u v τ).card ≤ 1 := by
        calc
          (qBelow u v τ).card ≤ ({0} : Finset (Fin 4)).card :=
            Finset.card_le_card hsub
          _ = 1 := by decide
      have hp : (pAbove u v τ).card ≤ 3 := by
        calc
          (pAbove u v τ).card ≤ pIndex.card := by
            unfold pAbove
            exact Finset.card_le_card (Finset.filter_subset _ _)
          _ = 3 := by decide
      omega

lemma model_a3_le_four (u v m τ : ℤ) (hu : 0 < u) (huv : u < v) :
    (modelA3 u v m τ).card ≤ 4 :=
  (card_modelA3_le_index_sum u v m τ).trans (index_sum_three_le_four u v τ hu huv)

lemma index_sum_three_le_three_of_pTwo_above (u v τ : ℤ)
    (hu : 0 < u) (huv : u < v) (h2 : ¬2 * v < τ) :
    (pAbove u v τ).card + (qBelow u v τ).card ≤ 3 := by
  classical
  by_cases h1 : u + v < τ
  · have h0 : 2 * u < τ := by omega
    have hq2 : ¬u + 2 * v < τ := by omega
    have hq3 : ¬3 * v < τ := by omega
    have hpSet : pAbove u v τ = {2} := by
      ext i
      fin_cases i <;> simp [pAbove, pIndex, pShift] at * <;> omega
    have hp : (pAbove u v τ).card = 1 := by rw [hpSet]; decide
    have hsub : qBelow u v τ ⊆ {0, 1} := by
      intro i hi
      rw [qBelow, Finset.mem_filter] at hi
      fin_cases i <;> simp_all [qIndex, qShift] <;> omega
    have hq : (qBelow u v τ).card ≤ 2 := by
      calc
        (qBelow u v τ).card ≤ ({0, 1} : Finset (Fin 4)).card :=
          Finset.card_le_card hsub
        _ = 2 := by decide
    omega
  · by_cases h0 : 2 * u < τ
    · have hpSet : pAbove u v τ = {1, 2} := by
        ext i
        fin_cases i <;> simp [pAbove, pIndex, pShift] at * <;> omega
      have hp : (pAbove u v τ).card = 2 := by rw [hpSet]; decide
      have hq1 : ¬2 * u + v < τ := by omega
      have hq2 : ¬u + 2 * v < τ := by omega
      have hq3 : ¬3 * v < τ := by omega
      have hsub : qBelow u v τ ⊆ {0} := by
        intro i hi
        rw [qBelow, Finset.mem_filter] at hi
        fin_cases i <;> simp_all [qIndex, qShift] <;> omega
      have hq : (qBelow u v τ).card ≤ 1 := by
        calc
          (qBelow u v τ).card ≤ ({0} : Finset (Fin 4)).card :=
            Finset.card_le_card hsub
          _ = 1 := by decide
      omega
    · have hpSet : pAbove u v τ = pIndex := by
        ext i
        fin_cases i <;> simp [pAbove, pIndex, pShift] at * <;> omega
      have hp : (pAbove u v τ).card = 3 := by rw [hpSet]; decide
      have hq0 : ¬3 * u < τ := by omega
      have hq1 : ¬2 * u + v < τ := by omega
      have hq2 : ¬u + 2 * v < τ := by omega
      have hq3 : ¬3 * v < τ := by omega
      have hqSet : qBelow u v τ = ∅ := by
        ext i
        simp only [qBelow, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨-, hi⟩
        fin_cases i <;> simp [qShift] at hi <;> omega
      have hq : (qBelow u v τ).card = 0 := by rw [hqSet]; rfl
      omega

lemma modelA3_subset_two_of_v_eq_two_mul (u m τ : ℤ) (hu : 0 < u)
    (h0 : 2 * u < τ) (h1 : 3 * u < τ) (h2 : 4 * u < τ) :
    modelA3 u (2 * u) m τ ⊆ {5 * u, 6 * u} := by
  classical
  have hpAbove : pAbove u (2 * u) τ = ∅ := by
    ext i
    fin_cases i <;> simp [pAbove, pIndex, pShift] at * <;> omega
  have hp1 : (1 : Fin 3) ∈ pBelow u (2 * u) τ := by
    rw [pBelow, Finset.mem_filter]
    refine ⟨by simp [pIndex], ?_⟩
    change u + 2 * u < τ
    omega
  have hp2 : (2 : Fin 3) ∈ pBelow u (2 * u) τ := by
    rw [pBelow, Finset.mem_filter]
    refine ⟨by simp [pIndex], ?_⟩
    change 2 * (2 * u) < τ
    omega
  have hA2_3 : 3 * u ∈ modelA2 u (2 * u) τ := by
    rw [modelA2, Finset.mem_sdiff]
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨1, hp1, ?_⟩
      change u + 2 * u = 3 * u
      ring
    · simp [show 3 * u ≠ u by omega, show 3 * u ≠ 2 * u by omega]
  have hA2_4 : 4 * u ∈ modelA2 u (2 * u) τ := by
    rw [modelA2, Finset.mem_sdiff]
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨2, hp2, ?_⟩
      change 2 * (2 * u) = 4 * u
      ring
    · simp [show 4 * u ≠ u by omega, show 4 * u ≠ 2 * u by omega]
  intro x hx
  rw [modelA3, Finset.mem_sdiff] at hx
  rcases hx with ⟨hcand, hlower⟩
  rw [Finset.mem_union] at hcand
  rcases hcand with hp | hq
  · rw [hpAbove] at hp
    simp at hp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    fin_cases i <;> simp [qShift] at * <;> ring_nf at * <;>
      simp_all [lower01, hA2_3, hA2_4] <;> omega

lemma modelA2_card_eq_three_of_all_below_of_ne (u v τ : ℤ)
    (hu : 0 < u) (huv : u < v) (h0 : 2 * u < τ) (h1 : u + v < τ)
    (h2 : 2 * v < τ) (hv : v ≠ 2 * u) :
    (modelA2 u v τ).card = 3 := by
  classical
  have mem_model (i : Fin 3) (hi : pShift u v i < τ)
      (hneu : pShift u v i ≠ u) (hnev : pShift u v i ≠ v) :
      pShift u v i ∈ modelA2 u v τ := by
    rw [modelA2, Finset.mem_sdiff]
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, hi⟩, rfl⟩
      fin_cases i <;> simp [pIndex]
    · simp [hneu, hnev]
  have hA2 : modelA2 u v τ = {2 * u, u + v, 2 * v} := by
    ext x
    constructor
    · intro hx
      rw [modelA2, Finset.mem_sdiff] at hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx.1
      fin_cases i <;> simp [pShift] at * <;> omega
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · apply mem_model 0 <;> dsimp [pShift] <;> omega
      · apply mem_model 1 <;> dsimp [pShift] <;> omega
      · apply mem_model 2 <;> dsimp [pShift] <;> omega
  rw [hA2]
  have h01 : 2 * u ≠ u + v := by omega
  have h02 : 2 * u ≠ 2 * v := by omega
  have h12 : u + v ≠ 2 * v := by omega
  simp [h01, h02, h12]

lemma model_a3_le_three_of_a2_le_two (u v m τ : ℤ)
    (hu : 0 < u) (huv : u < v) (ha2 : (modelA2 u v τ).card ≤ 2) :
    (modelA3 u v m τ).card ≤ 3 := by
  classical
  by_cases h2 : 2 * v < τ
  · have h0 : 2 * u < τ := by omega
    have h1 : u + v < τ := by omega
    by_cases hv : v = 2 * u
    · subst v
      have h1' : 3 * u < τ := by omega
      have h2' : 4 * u < τ := by omega
      have hsub := modelA3_subset_two_of_v_eq_two_mul u m τ hu h0 h1' h2'
      have hle : (modelA3 u (2 * u) m τ).card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    · have hcard := modelA2_card_eq_three_of_all_below_of_ne
        u v τ hu huv h0 h1 h2 hv
      omega
  · exact (card_modelA3_le_index_sum u v m τ).trans
      (index_sum_three_le_three_of_pTwo_above u v τ hu huv h2)

lemma qBelow_add_qMiddle_card_le_four (u v m τ : ℤ) :
    (qBelow u v τ).card + (qMiddle u v m τ).card ≤ 4 := by
  classical
  have hdisj : Disjoint (qBelow u v τ) (qMiddle u v m τ) := by
    rw [Finset.disjoint_left]
    intro i hiB hiM
    exact (Finset.mem_filter.mp hiM).2.1 (Finset.mem_filter.mp hiB).2
  have hsub : qBelow u v τ ∪ qMiddle u v m τ ⊆ qIndex := by
    apply Finset.union_subset
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
  have hcard := (Finset.card_le_card hsub).trans (by decide : qIndex.card ≤ 4)
  rwa [Finset.card_union_of_disjoint hdisj] at hcard

lemma index_sum_four_le_four_of_qThree_above (u v m τ : ℤ)
    (hu : 0 < u) (huv : u < v) (h3 : ¬3 * v < τ) :
    (qMiddle u v m τ).card + (rBelow u v τ).card ≤ 4 := by
  classical
  have hpartition := qBelow_add_qMiddle_card_le_four u v m τ
  by_cases h0 : 3 * u < τ
  · by_cases h1 : 2 * u + v < τ
    · by_cases h2 : u + 2 * v < τ
      · have hsubB : ({0, 1, 2} : Finset (Fin 4)) ⊆ qBelow u v τ := by
          intro i hi
          rw [qBelow, Finset.mem_filter]
          fin_cases i <;> simp [qIndex, qShift] at * <;> omega
        have hb : 3 ≤ (qBelow u v τ).card := by
          calc
            3 = ({0, 1, 2} : Finset (Fin 4)).card := by decide
            _ ≤ (qBelow u v τ).card := Finset.card_le_card hsubB
        have hsubR : rBelow u v τ ⊆ {0, 1, 2} := by
          intro i hi
          rw [rBelow, Finset.mem_filter] at hi
          fin_cases i <;> simp [rIndex, rShift] at * <;> omega
        have hr : (rBelow u v τ).card ≤ 3 := by
          calc
            (rBelow u v τ).card ≤ ({0, 1, 2} : Finset (Fin 5)).card :=
              Finset.card_le_card hsubR
            _ = 3 := by decide
        omega
      · have hsubB : ({0, 1} : Finset (Fin 4)) ⊆ qBelow u v τ := by
          intro i hi
          rw [qBelow, Finset.mem_filter]
          fin_cases i <;> simp [qIndex, qShift] at * <;> omega
        have hb : 2 ≤ (qBelow u v τ).card := by
          calc
            2 = ({0, 1} : Finset (Fin 4)).card := by decide
            _ ≤ (qBelow u v τ).card := Finset.card_le_card hsubB
        have hsubR : rBelow u v τ ⊆ {0, 1} := by
          intro i hi
          rw [rBelow, Finset.mem_filter] at hi
          fin_cases i <;> simp [rIndex, rShift] at * <;> omega
        have hr : (rBelow u v τ).card ≤ 2 := by
          calc
            (rBelow u v τ).card ≤ ({0, 1} : Finset (Fin 5)).card :=
              Finset.card_le_card hsubR
            _ = 2 := by decide
        omega
    · have hsubB : ({0} : Finset (Fin 4)) ⊆ qBelow u v τ := by
        intro i hi
        rw [qBelow, Finset.mem_filter]
        fin_cases i <;> simp [qIndex, qShift] at * <;> omega
      have hb : 1 ≤ (qBelow u v τ).card := by
        calc
          1 = ({0} : Finset (Fin 4)).card := by decide
          _ ≤ (qBelow u v τ).card := Finset.card_le_card hsubB
      have hsubR : rBelow u v τ ⊆ {0} := by
        intro i hi
        rw [rBelow, Finset.mem_filter] at hi
        fin_cases i <;> simp [rIndex, rShift] at * <;> omega
      have hr : (rBelow u v τ).card ≤ 1 := by
        calc
          (rBelow u v τ).card ≤ ({0} : Finset (Fin 5)).card :=
            Finset.card_le_card hsubR
          _ = 1 := by decide
      omega
  · have hrSet : rBelow u v τ = ∅ := by
      ext i
      simp only [rBelow, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨-, hi⟩
      fin_cases i <;> simp [rShift] at hi <;> omega
    have hr : (rBelow u v τ).card = 0 := by rw [hrSet]; rfl
    have hm : (qMiddle u v m τ).card ≤ 4 := by omega
    omega

lemma qMiddle_eq_empty_of_qThree_below (u v m τ : ℤ)
    (hu : 0 < u) (huv : u < v) (h3 : 3 * v < τ) :
    qMiddle u v m τ = ∅ := by
  classical
  have h0 : 3 * u < τ := by omega
  have h1 : 2 * u + v < τ := by omega
  have h2 : u + 2 * v < τ := by omega
  ext i
  fin_cases i <;> simp [qMiddle, qIndex, qShift] at * <;> omega

lemma qBelow_eq_index_of_qThree_below (u v τ : ℤ)
    (hu : 0 < u) (huv : u < v) (h3 : 3 * v < τ) :
    qBelow u v τ = qIndex := by
  classical
  have h0 : 3 * u < τ := by omega
  have h1 : 2 * u + v < τ := by omega
  have h2 : u + 2 * v < τ := by omega
  ext i
  constructor
  · intro hi
    rw [qBelow, Finset.mem_filter] at hi
    exact hi.1
  · intro hi
    rw [qBelow, Finset.mem_filter]
    refine ⟨hi, ?_⟩
    fin_cases i <;> simp [qShift] at * <;> omega

lemma index_sum_four_le_five (u v m τ : ℤ)
    (hu : 0 < u) (huv : u < v) :
    (qMiddle u v m τ).card + (rBelow u v τ).card ≤ 5 := by
  classical
  by_cases h3 : 3 * v < τ
  · have hmSet := qMiddle_eq_empty_of_qThree_below u v m τ hu huv h3
    have hm : (qMiddle u v m τ).card = 0 := by rw [hmSet]; rfl
    have hr : (rBelow u v τ).card ≤ 5 := by
      calc
        (rBelow u v τ).card ≤ rIndex.card := by
          unfold rBelow
          exact Finset.card_le_card (Finset.filter_subset _ _)
        _ = 5 := by decide
    omega
  · have hle := index_sum_four_le_four_of_qThree_above u v m τ hu huv h3
    omega

lemma index_sum_four_eq_five_imp (u v m τ : ℤ)
    (hu : 0 < u) (huv : u < v)
    (hsum : (qMiddle u v m τ).card + (rBelow u v τ).card = 5) :
    (qBelow u v τ).card = 4 ∧ (rBelow u v τ).card = 5 := by
  classical
  have h3 : 3 * v < τ := by
    by_contra hn
    have hle := index_sum_four_le_four_of_qThree_above u v m τ hu huv hn
    omega
  have hbSet := qBelow_eq_index_of_qThree_below u v τ hu huv h3
  have hb : (qBelow u v τ).card = 4 := by rw [hbSet]; decide
  have hmSet := qMiddle_eq_empty_of_qThree_below u v m τ hu huv h3
  have hm : (qMiddle u v m τ).card = 0 := by rw [hmSet]; rfl
  exact ⟨hb, by omega⟩

lemma modelA2_eq_of_v_eq_two_mul (u τ : ℤ) (hu : 0 < u)
    (h0 : 2 * u < τ) (h1 : 3 * u < τ) (h2 : 4 * u < τ) :
    modelA2 u (2 * u) τ = {3 * u, 4 * u} := by
  classical
  have mem_model (i : Fin 3) (hi : pShift u (2 * u) i < τ)
      (hneu : pShift u (2 * u) i ≠ u) (hnev : pShift u (2 * u) i ≠ 2 * u) :
      pShift u (2 * u) i ∈ modelA2 u (2 * u) τ := by
    rw [modelA2, Finset.mem_sdiff]
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, hi⟩, rfl⟩
      fin_cases i <;> simp [pIndex]
    · simp [hneu, hnev]
  ext x
  constructor
  · intro hx
    rw [modelA2, Finset.mem_sdiff] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx.1
    have hnot := hx.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
    fin_cases i <;> simp [pShift] at hnot ⊢ <;> ring_nf at hnot ⊢ <;> simp_all <;> omega
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have hmem : pShift u (2 * u) 1 ∈ modelA2 u (2 * u) τ := by
        apply mem_model 1 <;> dsimp [pShift] <;> ring_nf at * <;> omega
      dsimp [pShift] at hmem
      ring_nf at hmem ⊢
      exact hmem
    · have hmem : pShift u (2 * u) 2 ∈ modelA2 u (2 * u) τ := by
        apply mem_model 2 <;> dsimp [pShift] <;> ring_nf at * <;> omega
      dsimp [pShift] at hmem
      ring_nf at hmem ⊢
      exact hmem

lemma modelA3_eq_of_v_eq_two_mul (u m τ : ℤ) (hu : 0 < u)
    (h0 : 2 * u < τ) (h1 : 3 * u < τ) (h2 : 4 * u < τ)
    (h5 : 5 * u < τ) (h6 : 6 * u < τ) :
    modelA3 u (2 * u) m τ = {5 * u, 6 * u} := by
  classical
  apply Finset.Subset.antisymm
  · exact modelA3_subset_two_of_v_eq_two_mul u m τ hu h0 h1 h2
  · have hA2 := modelA2_eq_of_v_eq_two_mul u τ hu h0 h1 h2
    have mem_model (i : Fin 4) (hi : qShift u (2 * u) i < τ)
        (hne : qShift u (2 * u) i ∉ lower01 u (2 * u) ∪ modelA2 u (2 * u) τ) :
        qShift u (2 * u) i ∈ modelA3 u (2 * u) m τ := by
      rw [modelA3, Finset.mem_sdiff]
      constructor
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_filter.mpr ⟨?_, hi⟩, rfl⟩
        fin_cases i <;> simp [qIndex]
      · exact hne
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have hmem : qShift u (2 * u) 2 ∈ modelA3 u (2 * u) m τ := by
        apply mem_model 2
        · rw [Finset.mem_union, not_or, hA2]
          constructor
          · simp [lower01, qShift] <;> ring_nf at * <;> omega
          · simp [qShift] <;> ring_nf at * <;> omega
        · change u + 2 * (2 * u) < τ
          ring_nf
          omega
      dsimp [qShift] at hmem
      ring_nf at hmem ⊢
      exact hmem
    · have hmem : qShift u (2 * u) 3 ∈ modelA3 u (2 * u) m τ := by
        apply mem_model 3
        · rw [Finset.mem_union, not_or, hA2]
          constructor
          · simp [lower01, qShift] <;> ring_nf at * <;> omega
          · simp [qShift] <;> ring_nf at * <;> omega
        · change 3 * (2 * u) < τ
          ring_nf
          omega
      dsimp [qShift] at hmem
      ring_nf at hmem ⊢
      exact hmem

lemma modelA4_card_le_two_of_v_eq_two_mul (u m τ : ℤ) (hu : 0 < u)
    (h0 : 2 * u < τ) (h1 : 3 * u < τ) (h2 : 4 * u < τ)
    (h5 : 5 * u < τ) (h6 : 6 * u < τ) :
    (modelA4 u (2 * u) m τ).card ≤ 2 := by
  classical
  have hA2 := modelA2_eq_of_v_eq_two_mul u τ hu h0 h1 h2
  have hA3 := modelA3_eq_of_v_eq_two_mul u m τ hu h0 h1 h2 h5 h6
  have hm : qMiddle u (2 * u) m τ = ∅ := by
    apply qMiddle_eq_empty_of_qThree_below u (2 * u) m τ hu (by omega)
    ring_nf
    omega
  have hsub : modelA4 u (2 * u) m τ ⊆ {7 * u, 8 * u} := by
    intro x hx
    rw [modelA4, Finset.mem_sdiff] at hx
    rcases hx with ⟨hcand, hlower⟩
    rw [Finset.mem_union] at hcand
    rcases hcand with hp | hq
    · rw [hm] at hp
      simp at hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      fin_cases i <;> simp [rShift] at * <;> ring_nf at * <;>
        simp_all [lower01, hA2, hA3] <;> omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma model_a4_le_five (u v m τ : ℤ) (hu : 0 < u) (huv : u < v) :
    (modelA4 u v m τ).card ≤ 5 :=
  (card_modelA4_le_index_sum u v m τ).trans (index_sum_four_le_five u v m τ hu huv)

lemma model_a2_eq_three_of_a4_eq_five (u v m τ : ℤ)
    (hu : 0 < u) (huv : u < v) (ha4 : (modelA4 u v m τ).card = 5) :
    (modelA2 u v τ).card = 3 := by
  classical
  have hindexLE := card_modelA4_le_index_sum u v m τ
  have hindex5 := index_sum_four_le_five u v m τ hu huv
  have hindex : (qMiddle u v m τ).card + (rBelow u v τ).card = 5 := by omega
  have hqcard := (index_sum_four_eq_five_imp u v m τ hu huv hindex).1
  have hqsub : qBelow u v τ ⊆ qIndex := by
    unfold qBelow
    exact Finset.filter_subset _ _
  have hqSet : qBelow u v τ = qIndex := by
    apply Finset.eq_of_subset_of_card_le hqsub
    rw [hqcard]
    decide
  have hq0 : 3 * u < τ := by
    have hi : (0 : Fin 4) ∈ qBelow u v τ := by rw [hqSet]; simp [qIndex]
    rw [qBelow, Finset.mem_filter] at hi
    simpa [qShift] using hi.2
  have hq1 : 2 * u + v < τ := by
    have hi : (1 : Fin 4) ∈ qBelow u v τ := by rw [hqSet]; simp [qIndex]
    rw [qBelow, Finset.mem_filter] at hi
    simpa [qShift] using hi.2
  have hq2 : u + 2 * v < τ := by
    have hi : (2 : Fin 4) ∈ qBelow u v τ := by rw [hqSet]; simp [qIndex]
    rw [qBelow, Finset.mem_filter] at hi
    simpa [qShift] using hi.2
  have hq3 : 3 * v < τ := by
    have hi : (3 : Fin 4) ∈ qBelow u v τ := by rw [hqSet]; simp [qIndex]
    rw [qBelow, Finset.mem_filter] at hi
    simpa [qShift] using hi.2
  have hp0 : 2 * u < τ := by omega
  have hp1 : u + v < τ := by omega
  have hp2 : 2 * v < τ := by omega
  by_cases hv : v = 2 * u
  · subst v
    have hq0' : 3 * u < τ := by omega
    have hq1' : 4 * u < τ := by omega
    have hq2' : 5 * u < τ := by omega
    have hq3' : 6 * u < τ := by omega
    have hle := modelA4_card_le_two_of_v_eq_two_mul u m τ hu
      hp0 hq0' hq1' hq2' hq3'
    omega
  · exact modelA2_card_eq_three_of_all_below_of_ne
      u v τ hu huv hp0 hp1 hp2 hv

lemma model_a2_le_three (u v τ : ℤ) :
    (modelA2 u v τ).card ≤ 3 := by
  classical
  calc
    (modelA2 u v τ).card ≤ ((pBelow u v τ).image (pShift u v)).card :=
      Finset.card_le_card Finset.sdiff_subset
    _ ≤ (pBelow u v τ).card := Finset.card_image_le
    _ ≤ pIndex.card := by
      unfold pBelow
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = 3 := by decide

lemma model_thm_B_bound (u v m τ : ℤ) (hu : 0 < u) (huv : u < v) :
    4 * (modelA4 u v m τ).card + (modelA3 u v m τ).card ≤
      19 + 2 * (modelA2 u v τ).card := by
  have ha2 := model_a2_le_three u v τ
  have ha3 := model_a3_le_four u v m τ hu huv
  have ha3' := model_a3_le_three_of_a2_le_two u v m τ hu huv
  have ha4 := model_a4_le_five u v m τ hu huv
  have ha4' := model_a2_eq_three_of_a4_eq_five u v m τ hu huv
  have h3cases : 3 ≤ (modelA2 u v τ).card ∨ (modelA3 u v m τ).card ≤ 3 := by
    by_cases h : (modelA2 u v τ).card ≤ 2
    · exact Or.inr (ha3' h)
    · exact Or.inl (by omega)
  have h4cases : (modelA4 u v m τ).card ≤ 4 ∨ 3 ≤ (modelA2 u v τ).card := by
    by_cases h : (modelA4 u v m τ).card = 5
    · exact Or.inr (by have := ha4' h; omega)
    · exact Or.inl (by omega)
  rcases h3cases with h2 | h3 <;> rcases h4cases with h2' | h4 <;> omega

lemma model_thm_B_eq_iff (u v m τ : ℤ) (hu : 0 < u) (huv : u < v) :
    (4 * (modelA4 u v m τ).card + (modelA3 u v m τ).card =
      19 + 2 * (modelA2 u v τ).card) ↔
    ((modelA2 u v τ).card = 0 ∧ (modelA3 u v m τ).card = 3 ∧
      (modelA4 u v m τ).card = 4) := by
  have ha2 := model_a2_le_three u v τ
  have ha3 := model_a3_le_four u v m τ hu huv
  have ha3' := model_a3_le_three_of_a2_le_two u v m τ hu huv
  have ha4 := model_a4_le_five u v m τ hu huv
  have ha4' := model_a2_eq_three_of_a4_eq_five u v m τ hu huv
  have h3cases : 3 ≤ (modelA2 u v τ).card ∨ (modelA3 u v m τ).card ≤ 3 := by
    by_cases h : (modelA2 u v τ).card ≤ 2
    · exact Or.inr (ha3' h)
    · exact Or.inl (by omega)
  have h4cases : (modelA4 u v m τ).card ≤ 4 ∨ 3 ≤ (modelA2 u v τ).card := by
    by_cases h : (modelA4 u v m τ).card = 5
    · exact Or.inr (by have := ha4' h; omega)
    · exact Or.inl (by omega)
  constructor
  · intro heq
    rcases h3cases with h2 | h3 <;> rcases h4cases with h2' | h4 <;> omega
  · rintro ⟨h2, h3, h4⟩
    rw [h2, h3, h4]

/-- The shifted `W₀` expression in Theorem B, with natural level counts. -/
def modelW0 (ρ : ℤ) (a2 a3 a4 : ℕ) : ℤ :=
  ρ + 18 + 2 * (a2 : ℤ) - (a3 : ℤ) - 4 * (a4 : ℤ)

lemma model_Bshape (ρ : ℤ) (a2 a3 a4 : ℕ) (hρ : 0 ≤ ρ)
    (hbound : 4 * a4 + a3 ≤ 19 + 2 * a2) :
    -1 ≤ modelW0 ρ a2 a3 a4 := by
  have hboundZ : 4 * (a4 : ℤ) + (a3 : ℤ) ≤ 19 + 2 * (a2 : ℤ) := by
    exact_mod_cast hbound
  unfold modelW0
  omega

lemma model_Bnear_iff (ρ : ℤ) (a2 a3 a4 : ℕ) (hρ : 0 ≤ ρ)
    (hbound : 4 * a4 + a3 ≤ 19 + 2 * a2)
    (heq : (4 * a4 + a3 = 19 + 2 * a2) ↔ (a2 = 0 ∧ a3 = 3 ∧ a4 = 4)) :
    (modelW0 ρ a2 a3 a4 < 0) ↔ (ρ = 0 ∧ a2 = 0 ∧ a3 = 3 ∧ a4 = 4) := by
  have hboundZ : 4 * (a4 : ℤ) + (a3 : ℤ) ≤ 19 + 2 * (a2 : ℤ) := by
    exact_mod_cast hbound
  constructor
  · intro hneg
    unfold modelW0 at hneg
    have hρ0 : ρ = 0 := by omega
    have heqZ : 4 * (a4 : ℤ) + (a3 : ℤ) = 19 + 2 * (a2 : ℤ) := by omega
    have heqN : 4 * a4 + a3 = 19 + 2 * a2 := by exact_mod_cast heqZ
    exact ⟨hρ0, (heq.mp heqN).1, (heq.mp heqN).2.1, (heq.mp heqN).2.2⟩
  · rintro ⟨hρ0, h2, h3, h4⟩
    subst ρ
    subst a2
    subst a3
    subst a4
    norm_num [modelW0]

/-- The near-miss pattern `(a₂,a₃,a₄) = (0,3,4)` at `ρ = 0`. -/
def nearPattern (m u v : ℕ) : Bool :=
  let mm : ℤ := m
  let uu : ℤ := u
  let vv : ℤ := v
  ((modelA2 uu vv mm).card == 0) &&
    ((modelA3 uu vv mm mm).card == 3) &&
    ((modelA4 uu vv mm mm).card == 4)

/-- Exact finite obstruction for all 202 pairs `1 ≤ u < v < m` with `m ∈ {10,11,12,13}`.
(The paper prints `6+10+15+21=52`; the correct pair count is
`C(9,2)+C(10,2)+C(11,2)+C(12,2) = 36+45+55+66 = 202`, recorded as an erratum.) -/
def smallMObstruction : Bool :=
  [10, 11, 12, 13].all fun m =>
    (List.range m).all fun u =>
      (List.range m).all fun v =>
        if 1 ≤ u ∧ u < v ∧ v < m then !nearPattern m u v else true

theorem small_m_obstruction : smallMObstruction = true := by
  decide

theorem witness_m14 : nearPattern 14 8 9 = true := by
  decide

theorem witness_m14_counts :
    (modelA2 (8 : ℤ) (9 : ℤ) (14 : ℤ)).card = 0 ∧
    (modelA3 (8 : ℤ) (9 : ℤ) (14 : ℤ) (14 : ℤ)).card = 3 ∧
    (modelA4 (8 : ℤ) (9 : ℤ) (14 : ℤ) (14 : ℤ)).card = 4 := by
  decide

/-- Depth four with concentrated left profile `(3,0,0)`. -/
def ConcentratedQ4N3 (S : NS) : Prop :=
  S.q = 4 ∧ S.p 1 = 3 ∧ S.p 2 = 0 ∧ S.p 3 = 0

lemma Pleft_card_eq_three_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) : S.Pleft.card = 3 := by
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  have hsum := Paper7.Pleft_card_eq_sum_p S (show 2 ≤ S.q by omega)
  rw [hq] at hsum
  have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  rw [hIcc] at hsum
  simpa [hp1, hp2, hp3] using hsum

lemma alpha_one_eq_two_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) : S.alpha 1 = 2 := by
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  have ha := (Paper7.lem_alpha S (show 2 ≤ S.q by omega)).2.1
  rw [hp1] at ha
  norm_num at ha
  exact ha

lemma W0_eq_modelW0_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) :
    S.W0 = modelW0 (S.rho : ℤ) (S.alpha 2) (S.alpha 3) (S.alpha 4) := by
  have hn := Pleft_card_eq_three_of_concentratedQ4N3 h
  have ha1 := alpha_one_eq_two_of_concentratedQ4N3 h
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  have hslack := q4_slack S hq
  rw [hn, ha1] at hslack
  norm_num at hslack
  unfold modelW0
  linarith

lemma L_card_eq_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) :
    S.L.card = 10 + 2 * S.alpha 2 + S.alpha 3 := by
  have ha0 := (Paper7.lem_alpha S (show 2 ≤ S.q by
    rcases h with ⟨hq, -, -, -⟩
    omega)).1
  have ha1 := alpha_one_eq_two_of_concentratedQ4N3 h
  have hsum := (Paper7.prop_45 S (show 2 ≤ S.q by
    rcases h with ⟨hq, -, -, -⟩
    omega)).2
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  rw [hq] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero] at hsum
  rw [ha0, ha1] at hsum
  norm_num at hsum
  omega

lemma dq_eq_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) :
    S.dq = 3 + S.alpha 2 + S.alpha 3 + S.alpha 4 := by
  have ha0 := (Paper7.lem_alpha S (show 2 ≤ S.q by
    rcases h with ⟨hq, -, -, -⟩
    omega)).1
  have ha1 := alpha_one_eq_two_of_concentratedQ4N3 h
  have hsum := (Paper7.prop_45 S (show 2 ≤ S.q by
    rcases h with ⟨hq, -, -, -⟩
    omega)).1
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  rw [hq] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero] at hsum
  rw [ha0, ha1] at hsum
  norm_num at hsum
  omega

/-- Logical form of the near-miss pattern, with a decidable finite bridge. -/
def nearPatternProp (m u v : ℕ) : Prop :=
  (modelA2 (u : ℤ) (v : ℤ) (m : ℤ)).card = 0 ∧
  (modelA3 (u : ℤ) (v : ℤ) (m : ℤ) (m : ℤ)).card = 3 ∧
  (modelA4 (u : ℤ) (v : ℤ) (m : ℤ) (m : ℤ)).card = 4

lemma nearPattern_eq_true_iff (m u v : ℕ) :
    nearPattern m u v = true ↔ nearPatternProp m u v := by
  simp [nearPattern, nearPatternProp, Bool.and_eq_true]
  tauto

/-- The finite obstruction as a proposition (proved by kernel reduction). -/
def smallMObstructionProp : Prop := smallMObstruction = true

theorem small_m_obstruction_prop : smallMObstructionProp :=
  small_m_obstruction

lemma not_nearPatternProp_of_small {m u v : ℕ}
    (hm : m ∈ Finset.Icc 10 13) (hu : u ∈ Finset.range m)
    (hv : v ∈ Finset.range m) (hu1 : 1 ≤ u) (huv : u < v) (hvm : v < m) :
    ¬nearPatternProp m u v := by
  have hall := small_m_obstruction
  unfold smallMObstruction at hall
  have hmList : m ∈ [10, 11, 12, 13] := by
    rw [Finset.mem_Icc] at hm
    simp only [List.mem_cons, List.mem_singleton]
    omega
  have h1 := (List.all_eq_true.mp hall) m hmList
  have h2 := (List.all_eq_true.mp h1) u (by simpa using hu)
  have h3 := (List.all_eq_true.mp h2) v (by simpa using hv)
  rw [if_pos ⟨hu1, huv, hvm⟩] at h3
  have hnottrue : nearPattern m u v ≠ true := by
    intro ht
    rw [ht] at h3
    simp at h3
  intro hp
  exact hnottrue ((nearPattern_eq_true_iff m u v).mpr hp)

/-- The missing semigroup-to-model identification in equation (eq:sets). -/
def ConcentratedModelBridge (S : NS) (u v : ℕ) : Prop :=
  let τ : ℤ := (S.mult : ℤ) - (S.rho : ℤ)
  S.alpha 2 = (modelA2 (u : ℤ) (v : ℤ) τ).card ∧
  S.alpha 3 = (modelA3 (u : ℤ) (v : ℤ) (S.mult : ℤ) τ).card ∧
  S.alpha 4 = (modelA4 (u : ℤ) (v : ℤ) (S.mult : ℤ) τ).card

/-- Theorem B after the explicit equation-(eq:sets) bridge is supplied. -/
theorem thm_B_of_bridge {S : NS} {u v : ℕ}
    (hprofile : ConcentratedQ4N3 S) (hbridge : ConcentratedModelBridge S u v)
    (hu : 1 ≤ u) (huv : u < v) :
    S.W0 = (S.rho : ℤ) + 18 + 2 * (S.alpha 2 : ℤ) -
        (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) ∧
      4 * S.alpha 4 + S.alpha 3 ≤ 19 + 2 * S.alpha 2 ∧
      (4 * S.alpha 4 + S.alpha 3 = 19 + 2 * S.alpha 2 ↔
        (S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 4)) := by
  have huZ : 0 < (u : ℤ) := by exact_mod_cast (show 0 < u by omega)
  have huvZ : (u : ℤ) < (v : ℤ) := by exact_mod_cast huv
  rcases hbridge with ⟨ha2, ha3, ha4⟩
  have hbound := model_thm_B_bound (u : ℤ) (v : ℤ) (S.mult : ℤ)
    ((S.mult : ℤ) - (S.rho : ℤ)) huZ huvZ
  have heq := model_thm_B_eq_iff (u : ℤ) (v : ℤ) (S.mult : ℤ)
    ((S.mult : ℤ) - (S.rho : ℤ)) huZ huvZ
  rw [← ha2, ← ha3, ← ha4] at hbound heq
  refine ⟨?_, hbound, heq⟩
  simpa [modelW0] using W0_eq_modelW0_of_concentratedQ4N3 hprofile

theorem cor_Bshape_of_bridge {S : NS} {u v : ℕ}
    (hprofile : ConcentratedQ4N3 S) (hbridge : ConcentratedModelBridge S u v)
    (hu : 1 ≤ u) (huv : u < v) : -1 ≤ S.W0 := by
  have h := thm_B_of_bridge hprofile hbridge hu huv
  rw [h.1]
  have hbZ : 4 * (S.alpha 4 : ℤ) + (S.alpha 3 : ℤ) ≤
      19 + 2 * (S.alpha 2 : ℤ) := by exact_mod_cast h.2.1
  have hρ : 0 ≤ (S.rho : ℤ) := by positivity
  linarith

theorem cor_Bnear_iff_of_bridge {S : NS} {u v : ℕ}
    (hprofile : ConcentratedQ4N3 S) (hbridge : ConcentratedModelBridge S u v)
    (hu : 1 ≤ u) (huv : u < v) :
    (S.W0 < 0) ↔ (S.rho = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 4) := by
  have h := thm_B_of_bridge hprofile hbridge hu huv
  have hnear := model_Bnear_iff (S.rho : ℤ) (S.alpha 2) (S.alpha 3) (S.alpha 4)
    (by positivity) h.2.1 h.2.2
  rw [h.1]
  simpa [modelW0] using hnear

lemma mult_ge_fourteen_of_bridge {S : NS} {u v : ℕ}
    (hprofile : ConcentratedQ4N3 S) (hbridge : ConcentratedModelBridge S u v)
    (hu : 1 ≤ u) (huv : u < v) (hvt : v < S.mult - S.rho)
    (hnear : S.W0 < 0) : 14 ≤ S.mult := by
  have hshape := (cor_Bnear_iff_of_bridge hprofile hbridge hu huv).mp hnear
  rcases hshape with ⟨hρ0, ha2, ha3, ha4⟩
  have hdq := dq_eq_of_concentratedQ4N3 hprofile
  rw [ha2, ha3, ha4] at hdq
  norm_num at hdq
  have hm10 : 10 ≤ S.mult := by
    have hpadd := S.p_q_add_dq
    omega
  by_contra hm
  have hmIcc : S.mult ∈ Finset.Icc 10 13 := by
    rw [Finset.mem_Icc]
    omega
  have hvt' : v < S.mult := by simpa [hρ0] using hvt
  have huMem : u ∈ Finset.range S.mult := Finset.mem_range.mpr (by omega)
  have hvMem : v ∈ Finset.range S.mult := Finset.mem_range.mpr hvt'
  rcases hbridge with ⟨hb2, hb3, hb4⟩
  rw [hρ0] at hb2 hb3 hb4
  norm_num at hb2 hb3 hb4
  have hpatt : nearPatternProp S.mult u v := by
    unfold nearPatternProp
    rw [← hb2, ← hb3, ← hb4]
    exact ⟨ha2, ha3, ha4⟩
  exact not_nearPatternProp_of_small hmIcc huMem hvMem hu huv hvt' hpatt

/-- Full near-miss corollary after the explicit equation-(eq:sets) bridge. -/
theorem cor_Bnear_of_bridge {S : NS} {u v : ℕ}
    (hprofile : ConcentratedQ4N3 S) (hbridge : ConcentratedModelBridge S u v)
    (hu : 1 ≤ u) (huv : u < v) (hvt : v < S.mult - S.rho) :
    ((S.W0 < 0) ↔ (S.rho = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 4)) ∧
    (S.W0 < 0 → S.L.card = 13 ∧ S.dq = 10 ∧ S.W0 = -1 ∧
      S.p S.q = S.mult - 10 ∧ 14 ≤ S.mult ∧
      S.W = 9 * (S.mult : ℤ) - 91 ∧ 35 ≤ S.W) := by
  refine ⟨cor_Bnear_iff_of_bridge hprofile hbridge hu huv, ?_⟩
  intro hnear
  have hshape := (cor_Bnear_iff_of_bridge hprofile hbridge hu huv).mp hnear
  rcases hshape with ⟨hρ0, ha2, ha3, ha4⟩
  have hm14 := mult_ge_fourteen_of_bridge hprofile hbridge hu huv hvt hnear
  have hL := L_card_eq_of_concentratedQ4N3 hprofile
  rw [ha2, ha3] at hL
  norm_num at hL
  have hdq := dq_eq_of_concentratedQ4N3 hprofile
  rw [ha2, ha3, ha4] at hdq
  norm_num at hdq
  have hW0 := (thm_B_of_bridge hprofile hbridge hu huv).1
  rw [hρ0, ha2, ha3, ha4] at hW0
  norm_num at hW0
  have hpadd := S.p_q_add_dq
  rw [hprofile.1, hdq] at hpadd
  have hpq : S.p S.q = S.mult - 10 := by
    rw [hprofile.1]
    omega
  have hW := S.wilf_eq_pq_add_W0
  rw [hW0, hL, hprofile.1] at hW
  have hpqZ : (S.p S.q : ℤ) = (S.mult : ℤ) - 10 := by
    rw [hpq, Nat.cast_sub (by omega : 10 ≤ S.mult)]
    norm_num
  have hpqZ4 : (S.p 4 : ℤ) = (S.mult : ℤ) - 10 := by
    rw [← hprofile.1]
    exact hpqZ
  rw [hpqZ4] at hW
  have hWformula : S.W = 9 * (S.mult : ℤ) - 91 := by
    rw [hW]
    ring
  have hm14Z : (14 : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast hm14
  exact ⟨hL, hdq, hW0, hpq, hm14, hWformula, by linarith⟩

end NumericalSemigroup.Paper9

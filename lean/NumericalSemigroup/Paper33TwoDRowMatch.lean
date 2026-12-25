import NumericalSemigroup.Paper33TwoDBase
import NumericalSemigroup.Paper33TwoDArith
import NumericalSemigroup.Paper33TwoDL2

/-!
# Row and column matchings for the proof of `thm:2dmatching`

For a 2D downset `Y` with row widths `λ_i`, height `r`:
* row `0` is covered on the points `(0,j)`, `1 ≤ j ≤ λ_0 - 2`, by the
  reflection `j ↦ λ_0 - 1 - j` (sum `(0, λ_0-1) ∈ Y`);
* for each `i ≥ 1` with `2i < r`, the prefix of row `i` of length `λ_{2i}` is
  covered by `j ↦ λ_{2i} - 1 - j` (sum `(2i, λ_{2i}-1) ∈ Y`).

The resulting matching `rowMatching Y` covers `R = E(Y) - 2` vertices of
`G(Y)`. The column matching is obtained by applying the same construction to
`transpose Y`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-- Split the sum over `range t` at `0`. -/
lemma sum_range_eq_zero_add_Ico (f : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ i ∈ Finset.range t, f i) = f 0 + ∑ i ∈ Finset.Ico 1 t, f i := by
  have h : Finset.range t = insert 0 (Finset.Ico 1 t) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_insert (by simp [Finset.mem_Ico])]

/-- Cardinality of `Ico 1 (λ - 1)` for `λ ≥ 1`, equal to `λ - 2`. -/
lemma card_Ico_one_sub_one {lam : ℕ} (hlam : 1 ≤ lam) :
    (Finset.Ico 1 (lam - 1)).card = lam - 2 := by
  rw [Nat.card_Ico]
  omega

/-- The special row-0 set `{(0,j) : 1 ≤ j < λ_0 - 1}`. -/
def row0Set (Y : Finset P2) : Finset P2 :=
  (Finset.Ico 1 (rowWidth Y 0 - 1)).image (fun j => (0, j))

/-- The reflected rows `i ≥ 1` with `2i < r`. -/
def rowRestSet (Y : Finset P2) : Finset P2 :=
  (Finset.Ico 1 ((height Y + 1) / 2)).biUnion
    (fun i => rowPrefix i (rowWidth Y (2 * i)))

lemma mem_row0Set {Y : Finset P2} {u : P2} :
    u ∈ row0Set Y ↔ u.1 = 0 ∧ 1 ≤ u.2 ∧ u.2 < rowWidth Y 0 - 1 := by
  unfold row0Set
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, hju⟩
    rw [Finset.mem_Ico] at hj
    rw [← hju]
    exact ⟨rfl, hj.1, hj.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine Finset.mem_image.mpr ⟨u.2, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      exact ⟨h2, h3⟩
    · apply Prod.ext <;> simp [h1]

lemma mem_rowRestSet {Y : Finset P2} {u : P2} :
    u ∈ rowRestSet Y ↔
      1 ≤ u.1 ∧ 2 * u.1 < height Y ∧ u.2 < rowWidth Y (2 * u.1) := by
  unfold rowRestSet
  constructor
  · intro hu
    rw [Finset.mem_biUnion] at hu
    rcases hu with ⟨i, hi, hui⟩
    rw [Finset.mem_Ico] at hi
    rw [mem_rowPrefix] at hui
    have h2i : 2 * i < height Y := (lt_div2_add_one_iff).mp hi.2
    rw [hui.1]
    exact ⟨hi.1, h2i, hui.2⟩
  · rintro ⟨h1, h2, h3⟩
    rw [Finset.mem_biUnion]
    have hi : u.1 ∈ Finset.Ico 1 ((height Y + 1) / 2) := by
      rw [Finset.mem_Ico]
      exact ⟨h1, (lt_div2_add_one_iff).mpr h2⟩
    refine ⟨u.1, hi, ?_⟩
    rw [mem_rowPrefix]
    exact ⟨rfl, h3⟩

/-- The row matching `M_row` of the proof of `thm:2dmatching`. -/
def rowMatching (Y : Finset P2) (hY : IsDown2 Y) : LoopyMatch Y := by
  classical
  let S0 : Finset P2 := row0Set Y
  let S1 : Finset P2 := rowRestSet Y
  let S : Finset P2 := S0 ∪ S1
  let partner : P2 → P2 := fun u =>
    if _ : u ∈ S0 then (0, rowWidth Y 0 - 1 - u.2)
    else if _ : u ∈ S1 then (u.1, rowWidth Y (2 * u.1) - 1 - u.2)
    else z2
  have hpart0 : ∀ u ∈ S0, partner u = (0, rowWidth Y 0 - 1 - u.2) := by
    intro u hu
    simp [partner, hu]
  have hpart1 : ∀ u ∈ S1, partner u = (u.1, rowWidth Y (2 * u.1) - 1 - u.2) := by
    intro u hu
    have hnot0 : u ∉ S0 := by
      intro h
      have h0 := (mem_row0Set.mp h).1
      have h1 := (mem_rowRestSet.mp hu).1
      omega
    simp [partner, hnot0, hu]
  have hmap0 : ∀ u ∈ S0, partner u ∈ S0 := by
    intro u hu
    have h := mem_row0Set.mp hu
    rw [hpart0 u hu, mem_row0Set]
    refine ⟨rfl, ?_, ?_⟩
    · omega
    · omega
  have hmap1 : ∀ u ∈ S1, partner u ∈ S1 := by
    intro u hu
    have h := mem_rowRestSet.mp hu
    rw [hpart1 u hu, mem_rowRestSet]
    refine ⟨h.1, h.2.1, ?_⟩
    change rowWidth Y (2 * u.1) - 1 - u.2 < rowWidth Y (2 * u.1)
    omega
  have hlampos : 0 < rowWidth Y 0 := by
    have hz : (0, 0) ∈ Y := hY.1
    have := (mem_row_iff Y hY 0 0).mp hz
    omega
  refine {
    S := S
    partner := partner
    hS := ?_
    hpartner := ?_
    hinvol := ?_
    hsum := ?_ }
  · intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hu0 | hu1
    · have h := mem_row0Set.mp hu0
      have hmem : (0, u.2) ∈ Y := (mem_row_iff Y hY 0 u.2).mpr (by omega)
      have hu_eq : u = (0, u.2) := Prod.ext h.1 rfl
      rw [hu_eq]
      exact hmem
    · have h := mem_rowRestSet.mp hu1
      have hmono : rowWidth Y (2 * u.1) ≤ rowWidth Y u.1 := by
        apply rowWidth_mono Y hY
        omega
      have hj : u.2 < rowWidth Y u.1 := lt_of_lt_of_le h.2.2 hmono
      have hmem : (u.1, u.2) ∈ Y := (mem_row_iff Y hY u.1 u.2).mpr hj
      simpa using hmem
  · intro u hu
    rw [Finset.mem_union] at hu
    rw [Finset.mem_union]
    rcases hu with hu0 | hu1
    · exact Or.inl (hmap0 u hu0)
    · exact Or.inr (hmap1 u hu1)
  · intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hu0 | hu1
    · have h := mem_row0Set.mp hu0
      have hp0 : partner u ∈ S0 := hmap0 u hu0
      have hpu : partner u = (0, rowWidth Y 0 - 1 - u.2) := hpart0 u hu0
      have hp0' : (0, rowWidth Y 0 - 1 - u.2) ∈ S0 := by rw [← hpu]; exact hp0
      rw [hpu, hpart0 _ hp0']
      apply Prod.ext
      · omega
      · simp only
        omega
    · have h := mem_rowRestSet.mp hu1
      have hp1 : partner u ∈ S1 := hmap1 u hu1
      have hpu : partner u = (u.1, rowWidth Y (2 * u.1) - 1 - u.2) := hpart1 u hu1
      have hp1' : (u.1, rowWidth Y (2 * u.1) - 1 - u.2) ∈ S1 := by
        rw [← hpu]; exact hp1
      rw [hpu, hpart1 _ hp1']
      apply Prod.ext
      · rfl
      · simp only
        omega
  · intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hu0 | hu1
    · have h := mem_row0Set.mp hu0
      have hsum_eq : u + partner u = (0, rowWidth Y 0 - 1) := by
        rw [hpart0 u hu0]
        apply Prod.ext
        · change u.1 + 0 = 0
          rw [h.1]
        · change u.2 + (rowWidth Y 0 - 1 - u.2) = rowWidth Y 0 - 1
          omega
      rw [hsum_eq]
      exact (mem_row_iff Y hY 0 (rowWidth Y 0 - 1)).mpr (by omega)
    · have h := mem_rowRestSet.mp hu1
      have hsum_eq : u + partner u = (2 * u.1, rowWidth Y (2 * u.1) - 1) := by
        rw [hpart1 u hu1]
        apply Prod.ext
        · change u.1 + u.1 = 2 * u.1
          omega
        · change u.2 + (rowWidth Y (2 * u.1) - 1 - u.2) =
            rowWidth Y (2 * u.1) - 1
          omega
      rw [hsum_eq]
      exact (mem_row_iff Y hY (2 * u.1) (rowWidth Y (2 * u.1) - 1)).mpr
        (by have := h.2.2; omega)

lemma rowMatching_S (Y : Finset P2) (hY : IsDown2 Y) :
    (rowMatching Y hY).S = row0Set Y ∪ rowRestSet Y := rfl

lemma rowMatching_isG (Y : Finset P2) (hY : IsDown2 Y) :
    (rowMatching Y hY).IsG := by
  intro u hu
  rw [rowMatching_S] at hu
  rw [Finset.mem_union] at hu
  rcases hu with hu0 | hu1
  · have h := mem_row0Set.mp hu0
    intro hz
    have h2 : u.2 = 0 := by rw [hz]; rfl
    omega
  · have h := mem_rowRestSet.mp hu1
    intro hz
    have h1 : u.1 = 0 := by rw [hz]; rfl
    omega

lemma row0Set_card (Y : Finset P2) (hY : IsDown2 Y) :
    (row0Set Y).card = rowWidth Y 0 - 2 := by
  have hlampos : 1 ≤ rowWidth Y 0 := by
    have hz : (0, 0) ∈ Y := hY.1
    have := (mem_row_iff Y hY 0 0).mp hz
    omega
  unfold row0Set
  rw [Finset.card_image_of_injOn]
  · exact card_Ico_one_sub_one hlampos
  · intro a _ b _ hab
    exact congrArg Prod.snd hab

lemma rowRestSet_card (Y : Finset P2) :
    (rowRestSet Y).card =
      ∑ i ∈ Finset.Ico 1 ((height Y + 1) / 2), rowWidth Y (2 * i) := by
  unfold rowRestSet
  have hpair : ((Finset.Ico 1 ((height Y + 1) / 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => rowPrefix i (rowWidth Y (2 * i))) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_rowPrefix] at hpi hpj
    exact hij (hpi.1.symm.trans hpj.1)
  rw [Finset.card_biUnion hpair]
  apply Finset.sum_congr rfl
  intro i hi
  exact card_rowPrefix i (rowWidth Y (2 * i))

lemma rowMatching_card (Y : Finset P2) (hY : IsDown2 Y)
    (hlam0 : 2 ≤ rowWidth Y 0) :
    (rowMatching Y hY).S.card = E2 Y - 2 := by
  rw [rowMatching_S]
  have hdisj : Disjoint (row0Set Y) (rowRestSet Y) := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    have h0 := mem_row0Set.mp hu0
    have h1 := mem_rowRestSet.mp hu1
    omega
  rw [Finset.card_union_of_disjoint hdisj, row0Set_card Y hY, rowRestSet_card Y]
  -- E2 = λ0 + sum over Ico 1 t
  have ht : 1 ≤ (height Y + 1) / 2 := by
    have hpos := height_pos Y hY
    omega
  unfold E2
  rw [sum_range_eq_zero_add_Ico (fun i => rowWidth Y (2 * i)) ht]
  simp only [Nat.mul_zero]
  omega

/-- The column matching `M_col` of the proof of `thm:2dmatching`. -/
def colMatching (Y : Finset P2) (hY : IsDown2 Y) : LoopyMatch Y :=
  (rowMatching (transpose Y) (isDown2_transpose hY)).unswapMatch

lemma colMatching_isG (Y : Finset P2) (hY : IsDown2 Y) :
    (colMatching Y hY).IsG :=
  LoopyMatch.isG_unswapMatch (rowMatching_isG (transpose Y) (isDown2_transpose hY))

lemma colMatching_card (Y : Finset P2) (hY : IsDown2 Y)
    (hcol0 : 2 ≤ rowWidth (transpose Y) 0) :
    (colMatching Y hY).S.card = E2 (transpose Y) - 2 := by
  unfold colMatching
  rw [LoopyMatch.card_unswapMatch,
      rowMatching_card (transpose Y) (isDown2_transpose hY) hcol0]

end

end NumericalSemigroup.Paper33

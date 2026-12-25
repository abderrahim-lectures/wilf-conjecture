import NumericalSemigroup.Paper33FiniteClaims2

/-!
# Paper 33, Wave-2 workstream `cylinders`: the 2D sum graph `B(Y)`

This module proves Theorem `thm:sumgraphmatching` of Paper 33 v4:
for every nonempty finite 2D downset `Y ⊆ ℕ²` of size `n`, the bipartite
sum graph `B(Y)` (two copies `Y_L`, `Y_R`, with an edge `y_L z_R` iff
`y + z ∈ Y`) has matching number `β(Y) ≥ ⌊n/2⌋ + 1`.

It also proves the boundary corollary: restricting the left copy to
`Y \ {0}` and the right copy to `Y \ Corners(Y)` (the graph `B'(Y)`)
lowers the matching number by at most one, so `ν(B'(Y)) ≥ β(Y) - 1`.

The proof follows the paper: Hall's theorem in defect form, row thresholds
`α_i`, `β_i` for two cross-independent sets, the threshold inequality
`α_i + β_j ≥ λ_{i+j}`, the diagonal sum estimate and the equality case
contradiction at `(k-1,k)` and `(k,k-1)`.

All arithmetic is exact natural/integer arithmetic; there are no axioms
beyond the standard Lean/Mathlib ones.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

namespace Cyl

open FiniteClaims2

/-- Local name for the exponent pairs in `ℕ²` (definitionally `FiniteClaims2.FCP2`). -/
abbrev P2 := ℕ × ℕ

/-! ## Row geometry of a finite 2D downset -/

/-- The origin `(0,0)` in `ℕ²`. -/
def z2 : P2 := (0, 0)

/-- The `i`-th row of `Y`: points of `Y` with first coordinate `i`. -/
def rowF (Y : Finset P2) (i : ℕ) : Finset P2 :=
  Y.filter (fun p => p.1 = i)

/-- The row width `λ_i`, the number of points in row `i`. -/
noncomputable def rowW (Y : Finset P2) (i : ℕ) : ℕ :=
  (rowF Y i).card

/-- The height `r`: the number of nonempty rows, i.e. one more than the
largest first coordinate occurring in `Y`. -/
def height2 (Y : Finset P2) : ℕ :=
  Y.sup (fun p => p.1) + 1

lemma mem_rowF {Y : Finset P2} {i : ℕ} {p : P2} :
    p ∈ rowF Y i ↔ p ∈ Y ∧ p.1 = i := by
  simp [rowF]

/-- The set of second coordinates in row `i`. -/
def rowVals (Y : Finset P2) (i : ℕ) : Finset ℕ :=
  (rowF Y i).image (fun p => p.2)

lemma rowVals_card (Y : Finset P2) (i : ℕ) : (rowVals Y i).card = rowW Y i := by
  unfold rowVals rowW
  rw [Finset.card_image_of_injOn]
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_rowF] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) hpq

/-- For a 2D downset, row `i` consists exactly of the prefixes of length `λ_i`. -/
lemma mem_row_iff_width {Y : Finset P2} (hY : IsDivset2 Y) {p : P2} :
    p ∈ rowF Y p.1 ↔ p.2 < rowW Y p.1 := by
  constructor
  · intro hp
    have hmem : p ∈ Y := (mem_rowF.mp hp).1
    -- every `k ≤ p.2` belongs to `rowVals Y p.1`
    have hsub : Finset.range (p.2 + 1) ⊆ rowVals Y p.1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk' : k ≤ p.2 := by omega
      have hmem2 : (p.1, k) ∈ Y := hY.2 p hmem (p.1, k) le_rfl hk'
      exact Finset.mem_image.mpr ⟨(p.1, k), (mem_rowF.mpr ⟨hmem2, rfl⟩), rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, rowVals_card] at hcard
    omega
  · intro hlt
    by_contra hpnot
    have hsub : rowVals Y p.1 ⊆ Finset.range p.2 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      rw [mem_rowF] at hr
      rw [Finset.mem_range]
      by_contra hnotlt
      have hqle : p.2 ≤ r.2 := by omega
      have hmem : p ∈ Y := hY.2 r hr.1 p (by omega) hqle
      exact hpnot (mem_rowF.mpr ⟨hmem, rfl⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, rowVals_card] at hcard
    omega

/-- Membership in a 2D downset in terms of row width and second coordinate. -/
lemma mem_iff_lt_width {Y : Finset P2} (hY : IsDivset2 Y) (p : P2) :
    p ∈ Y ↔ p.2 < rowW Y p.1 := by
  constructor
  · intro hp
    exact (mem_row_iff_width hY (p := p)).mp (mem_rowF.mpr ⟨hp, rfl⟩)
  · intro hlt
    have hmem := (mem_row_iff_width hY (p := p)).mpr hlt
    exact (mem_rowF.mp hmem).1

/-- Points of `Y` have first coordinate below the height. -/
lemma lt_height_of_mem {Y : Finset P2} {p : P2} (hp : p ∈ Y) :
    p.1 < height2 Y := by
  have hle : p.1 ≤ Y.sup (fun q => q.1) := Finset.le_sup (f := fun q => q.1) hp
  unfold height2
  omega

/-- Positive row widths below the height. -/
lemma rowW_pos_of_lt_height {Y : Finset P2} (hY : IsDivset2 Y) {i : ℕ}
    (hi : i < height2 Y) : 0 < rowW Y i := by
  classical
  have hne : Y.Nonempty := ⟨z2, hY.1⟩
  obtain ⟨p, hpY, hsup⟩ := Finset.exists_mem_eq_sup Y hne (fun q => q.1)
  have hi_le : i ≤ p.1 := by
    unfold height2 at hi
    rw [hsup] at hi
    omega
  have hmem : (i, 0) ∈ Y := hY.2 p hpY (i, 0) hi_le (Nat.zero_le _)
  have hrow : (i, 0) ∈ rowF Y i := mem_rowF.mpr ⟨hmem, rfl⟩
  have hpos : 0 < (rowF Y i).card := Finset.card_pos.mpr ⟨(i, 0), hrow⟩
  exact hpos

/-- Row widths vanish at and above the height. -/
lemma rowW_eq_zero_of_height_le (Y : Finset P2) {i : ℕ} (hi : height2 Y ≤ i) :
    rowW Y i = 0 := by
  unfold rowW
  have hempty : rowF Y i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hpY, hp1⟩ := mem_rowF.mp hp
    have := lt_height_of_mem hpY
    omega
  simp [hempty]

/-- Row widths are nonincreasing in the row index. -/
lemma rowW_anti {Y : Finset P2} (hY : IsDivset2 Y) {i j : ℕ} (hij : i ≤ j) :
    rowW Y j ≤ rowW Y i := by
  have hsub : rowVals Y j ⊆ rowVals Y i := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    rw [mem_rowF] at hr
    have hmem : (i, r.2) ∈ Y := hY.2 r hr.1 (i, r.2) (by omega) le_rfl
    exact Finset.mem_image.mpr ⟨(i, r.2), mem_rowF.mpr ⟨hmem, rfl⟩, rfl⟩
  have hcard := Finset.card_le_card hsub
  rwa [rowVals_card, rowVals_card] at hcard

/-- The cardinality of `Y` is the sum of its row widths. -/
lemma card_eq_sum_rowW (Y : Finset P2) :
    Y.card = ∑ i ∈ Finset.range (height2 Y), rowW Y i := by
  classical
  have hmaps : Set.MapsTo (fun p : P2 => p.1) (Y : Set P2)
      ((Finset.range (height2 Y) : Finset ℕ) : Set ℕ) := by
    intro p hp
    exact Finset.mem_range.mpr (lt_height_of_mem hp)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

/-- Row-width sum formula for an arbitrary subset `S ⊆ Y`. -/
lemma card_eq_sum_rowF_inter {Y S : Finset P2} (hS : S ⊆ Y) :
    S.card = ∑ i ∈ Finset.range (height2 Y), (rowF Y i ∩ S).card := by
  classical
  have hmaps : Set.MapsTo (fun p : P2 => p.1) (S : Set P2)
      ((Finset.range (height2 Y) : Finset ℕ) : Set ℕ) := by
    intro p hp
    exact Finset.mem_range.mpr (lt_height_of_mem (hS hp))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, mem_rowF]
  tauto

/-! ## Row thresholds for cross-independent sets -/

/-- The row threshold `α_i` of a subset `S ⊆ Y`: the minimal second
coordinate of a point of `S` in row `i`, or the row length `λ_i` if row
`i` contains no point of `S`. -/
noncomputable def rowThresh (Y S : Finset P2) (i : ℕ) : ℕ :=
  if h : (rowF Y i ∩ S).Nonempty then
    (((rowF Y i ∩ S).image (fun p => p.2)).min' (h.image (fun p => p.2)))
  else rowW Y i

lemma rowThresh_eq_width {Y S : Finset P2} {i : ℕ}
    (h : ¬ (rowF Y i ∩ S).Nonempty) : rowThresh Y S i = rowW Y i := by
  unfold rowThresh
  rw [dif_neg h]

lemma rowThresh_le_width {Y : Finset P2} (hY : IsDivset2 Y) (S : Finset P2)
    (i : ℕ) : rowThresh Y S i ≤ rowW Y i := by
  classical
  unfold rowThresh
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have hprow : p ∈ rowF Y i := (Finset.mem_inter.mp hp).1
    have hpi : p.1 = i := (mem_rowF.mp hprow).2
    have hlt : p.2 < rowW Y i := by
      have h := (mem_row_iff_width hY (p := p)).mp (by rwa [hpi])
      rwa [hpi] at h
    have hmem : p.2 ∈ (rowF Y i ∩ S).image (fun q => q.2) :=
      Finset.mem_image.mpr ⟨p, hp, rfl⟩
    exact le_trans (Finset.min'_le _ _ hmem) (le_of_lt hlt)
  · exact le_rfl

lemma rowThresh_le_of_mem {Y S : Finset P2} (hSY : S ⊆ Y) {p : P2} {i : ℕ}
    (hpS : p ∈ S) (hp1 : p.1 = i) : rowThresh Y S i ≤ p.2 := by
  classical
  have hprow : p ∈ rowF Y i := mem_rowF.mpr ⟨hSY hpS, hp1⟩
  have hne : (rowF Y i ∩ S).Nonempty := ⟨p, Finset.mem_inter.mpr ⟨hprow, hpS⟩⟩
  unfold rowThresh
  rw [dif_pos hne]
  have hmem : p.2 ∈ (rowF Y i ∩ S).image (fun q => q.2) :=
    Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hprow, hpS⟩, rfl⟩
  exact Finset.min'_le _ _ hmem

/-- If the threshold is strictly below the row width, the point
`(i, α_i)` lies in `S`. -/
lemma rowThresh_lt_width_mem {Y S : Finset P2} (hSY : S ⊆ Y) {i : ℕ}
    (hlt : rowThresh Y S i < rowW Y i) : (i, rowThresh Y S i) ∈ S := by
  classical
  have hne : (rowF Y i ∩ S).Nonempty := by
    by_contra h
    have := rowThresh_eq_width (Y := Y) (S := S) h
    omega
  unfold rowThresh at hlt ⊢
  rw [dif_pos hne] at hlt ⊢
  set m := ((rowF Y i ∩ S).image (fun q => q.2)).min'
    (hne.image (fun p => p.2)) with hm
  have hmem : m ∈ (rowF Y i ∩ S).image (fun q => q.2) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hpm⟩
  have hprow : p ∈ rowF Y i := (Finset.mem_inter.mp hp).1
  have hpS : p ∈ S := (Finset.mem_inter.mp hp).2
  have hpi : p.1 = i := (mem_rowF.mp hprow).2
  have hpeq : p = (i, m) := Prod.ext (by omega) hpm
  rw [← hpeq]
  exact hpS

/-- Number of points of `S` in row `i` is at most `λ_i - α_i`. -/
lemma rowF_inter_card_le {Y : Finset P2} (hY : IsDivset2 Y) (S : Finset P2)
    (hSY : S ⊆ Y) (i : ℕ) :
    (rowF Y i ∩ S).card ≤ rowW Y i - rowThresh Y S i := by
  classical
  by_cases hne : (rowF Y i ∩ S).Nonempty
  · set A := rowF Y i ∩ S
    have hinj : Set.InjOn (fun p : P2 => p.2) (A : Set P2) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe] at hp hq
      have hpp := (mem_rowF.mp (Finset.mem_inter.mp hp).1).2
      have hqp := (mem_rowF.mp (Finset.mem_inter.mp hq).1).2
      exact Prod.ext (hpp.trans hqp.symm) hpq
    have hcard : (A.image (fun p => p.2)).card = A.card := Finset.card_image_of_injOn hinj
    have hmval : rowThresh Y S i =
        (A.image (fun p => p.2)).min' (hne.image (fun p => p.2)) := by
      unfold rowThresh
      rw [dif_pos hne]
    have hsub : A.image (fun p => p.2) ⊆ Finset.Ico (rowThresh Y S i) (rowW Y i) := by
      intro b hb
      rw [Finset.mem_Ico]
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      constructor
      · rw [hmval]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      · have hprow : p ∈ rowF Y i := (Finset.mem_inter.mp hp).1
        have hpi : p.1 = i := (mem_rowF.mp hprow).2
        have hlt := (mem_row_iff_width hY (p := p)).mp (by rwa [hpi])
        rwa [hpi] at hlt
    have hcle := Finset.card_le_card hsub
    rw [hcard] at hcle
    have hcardIco : (Finset.Ico (rowThresh Y S i) (rowW Y i)).card =
        rowW Y i - rowThresh Y S i := by simp
    rw [hcardIco] at hcle
    exact hcle
  · have hempty : rowF Y i ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    simp

/-- Threshold inequality: for cross-independent `S, T ⊆ Y` (no `u ∈ S`,
`v ∈ T` with `u+v ∈ Y`) and `i + j < h`, one has
`α_i + β_j ≥ λ_{i+j}`. -/
lemma rowThresh_add_ge {Y : Finset P2} (hY : IsDivset2 Y) {S T : Finset P2}
    (hS : S ⊆ Y) (hT : T ⊆ Y)
    (hno : ∀ u ∈ S, ∀ v ∈ T, (u.1 + v.1, u.2 + v.2) ∉ Y)
    {i j : ℕ} (hij : i + j < height2 Y) :
    rowW Y (i + j) ≤ rowThresh Y S i + rowThresh Y T j := by
  classical
  set a := rowThresh Y S i
  set b := rowThresh Y T j
  by_contra hlt
  have hlt' : a + b < rowW Y (i + j) := by omega
  have ha : a < rowW Y i := by
    by_contra hge
    have hle := rowThresh_le_width hY S i
    have haeq : a = rowW Y i := by omega
    have hmono := rowW_anti hY (le_add_right le_rfl : i ≤ i + j)
    omega
  have hb : b < rowW Y j := by
    by_contra hge
    have hle := rowThresh_le_width hY T j
    have hbeq : b = rowW Y j := by omega
    have hmono := rowW_anti hY (le_add_left le_rfl : j ≤ i + j)
    omega
  have huS : (i, a) ∈ S := rowThresh_lt_width_mem hS ha
  have hvT : (j, b) ∈ T := rowThresh_lt_width_mem hT hb
  have hmemY : ((i, a).1 + (j, b).1, (i, a).2 + (j, b).2) ∈ Y := by
    -- membership follows from the width bound in row `i+j`
    have h := (mem_iff_lt_width hY ((i + j, a + b) : P2)).mpr (by
      show a + b < rowW Y (i + j)
      exact hlt')
    simpa [Prod.mk.injEq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  exact hno (i, a) huS (j, b) hvT hmemY


/-! ## Parity sums and the threshold lower bound -/

section ParitySums

variable {α : Type*} [AddCommMonoid α]

/-- Sum over `0 .. 2k-1` split into even and odd indices. -/
lemma sum_range_even_odd (f : ℕ → α) : ∀ k : ℕ,
    (∑ i ∈ Finset.range (2 * k), f i) =
      (∑ i ∈ Finset.range k, f (2 * i)) +
        (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (∑ i ∈ Finset.range (2 * (k + 1)), f i)
            = ∑ i ∈ Finset.range ((2 * k + 1) + 1), f i := by
                rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          _ = (∑ i ∈ Finset.range (2 * k + 1), f i) + f (2 * k + 1) :=
                Finset.sum_range_succ f (2 * k + 1)
          _ = ((∑ i ∈ Finset.range (2 * k), f i) + f (2 * k)) + f (2 * k + 1) := by
                rw [Finset.sum_range_succ f (2 * k)]
          _ = ((∑ i ∈ Finset.range k, f (2 * i)) +
                (∑ i ∈ Finset.range k, f (2 * i + 1)) + f (2 * k)) + f (2 * k + 1) := by
                rw [ih]
          _ = (∑ i ∈ Finset.range (k + 1), f (2 * i)) +
                (∑ i ∈ Finset.range (k + 1), f (2 * i + 1)) := by
                rw [Finset.sum_range_succ (fun i => f (2 * i)) k,
                    Finset.sum_range_succ (fun i => f (2 * i + 1)) k]
                ac_rfl

/-- Sum over `0 .. 2k` split into even and odd indices. -/
lemma sum_range_even_odd_succ (f : ℕ → α) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 1), f i) =
      (∑ i ∈ Finset.range (k + 1), f (2 * i)) +
        (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
  rw [Finset.sum_range_succ f (2 * k), sum_range_even_odd f k,
      Finset.sum_range_succ (fun i => f (2 * i)) k]
  ac_rfl

end ParitySums

/-- Diagonal-sum lower bound for the row thresholds of a cross-independent
pair `(S, T)`:
\[
  \sum_{i < h} (\alpha_i + \beta_i) \ge \lfloor n/2 \rfloor + 1 .
\]
This packages the paper's threshold summation and its even equality case
contradiction at `(k-1,k)` and `(k,k-1)`. -/
lemma threshold_sum_ge {Y : Finset P2} (hY : IsDivset2 Y) {S T : Finset P2}
    (hS : S ⊆ Y) (hT : T ⊆ Y)
    (hno : ∀ u ∈ S, ∀ v ∈ T, (u.1 + v.1, u.2 + v.2) ∉ Y) :
    Y.card / 2 + 1 ≤
      ∑ i ∈ Finset.range (height2 Y),
        (rowThresh Y S i + rowThresh Y T i) := by
  classical
  set h := height2 Y with hh
  set lam : ℕ → ℕ := fun i => rowW Y i with hlamdef
  set al : ℕ → ℕ := fun i => rowThresh Y S i with haldef
  set be : ℕ → ℕ := fun i => rowThresh Y T i with hbedef
  set f : ℕ → ℕ := fun i => al i + be i with hfdef
  have hpos : 0 < h := by
    rw [hh]
    unfold height2
    omega
  -- diagonal threshold estimate: `lam (2i) ≤ f i` whenever `2i < h`
  have hdiag : ∀ i, 2 * i < h → lam (2 * i) ≤ f i := by
    intro i hi
    have h := rowThresh_add_ge hY hS hT hno (i := i) (j := i) (by omega : i + i < h)
    have h' : lam (i + i) ≤ f i := h
    simpa [show i + i = 2 * i by omega] using h'
  -- cardinality is the sum of row widths
  have hcard : Y.card = ∑ i ∈ Finset.range h, lam i := by
    rw [hh, hlamdef]; exact card_eq_sum_rowW Y
  -- split according to the parity of the height
  have hdecomp : 2 * (h / 2) + h % 2 = h := by
    simpa using Nat.div_add_mod h 2
  set k := h / 2 with hkdef
  rcases Nat.mod_two_eq_zero_or_one h with hmod | hmod
  · -- even height `h = 2k`
    have hk_eq : h = 2 * k := by omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      omega
    have hk_le : k ≤ h := by omega
    -- split the total width into even-row and odd-row sums
    set E := ∑ i ∈ Finset.range k, lam (2 * i) with hEdef
    set O := ∑ i ∈ Finset.range k, lam (2 * i + 1) with hOdef
    have hn_split : Y.card = E + O := by
      rw [hcard, hk_eq, sum_range_even_odd]
    have hO_le : O ≤ E := by
      apply Finset.sum_le_sum
      intro i hi
      exact rowW_anti hY (by omega : 2 * i ≤ 2 * i + 1)
    -- partial sum of `f` over `i < k` is at least `E`
    have hpart_ge : E ≤ ∑ i ∈ Finset.range k, f i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      exact hdiag i (by omega)
    have hpart_le : ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.range h, f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i hi hnot
        exact Nat.zero_le _
    -- decide strict inequality `n < 2E` or equality `n = 2E`
    by_cases hnlt : Y.card < 2 * E
    · -- strict case: `E ≥ n/2 + 1`
      have hEge : Y.card / 2 + 1 ≤ E := by
        have hlt : Y.card / 2 < E := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
          omega
        omega
      exact le_trans hEge (le_trans hpart_ge hpart_le)
    · -- equality case `n = 2E`
      have hnle : Y.card ≤ 2 * E := by omega
      have hn_eq : Y.card = 2 * E := by omega
      have hO_eq : O = E := by omega
      -- equality forces `λ_{2i+1} = λ_{2i}` termwise
      have hlam_eq : ∀ i < k, lam (2 * i + 1) = lam (2 * i) := by
        intro i hi
        have hle : ∀ j ∈ Finset.range k, lam (2 * j + 1) ≤ lam (2 * j) := by
          intro j hj
          exact rowW_anti hY (by omega : 2 * j ≤ 2 * j + 1)
        have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hO_eq
        exact heq i (Finset.mem_range.mpr hi)
      -- suppose the total sum were only `E`; derive a contradiction
      by_cases htot_le : ∑ i ∈ Finset.range h, f i ≤ E
      swap
      · -- this is the desired strict case
        have hn_half : Y.card / 2 = E := by omega
        rw [hn_half]
        exact Nat.succ_le_of_lt (Nat.lt_of_not_ge htot_le)
      have htot_eq : ∑ i ∈ Finset.range h, f i = E :=
        le_antisymm htot_le (le_trans hpart_ge hpart_le)
      have hpart_eq : ∑ i ∈ Finset.range k, f i = E :=
        le_antisymm (le_trans hpart_le htot_le) hpart_ge
      -- termwise equality on the diagonal `i < k`
      have hdiag_eq : ∀ i < k, f i = lam (2 * i) := by
        intro i hi
        have hle : ∀ j ∈ Finset.range k, lam (2 * j) ≤ f j := by
          intro j hj
          rw [Finset.mem_range] at hj
          exact hdiag j (by omega)
        have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by
          show ∑ j ∈ Finset.range k, lam (2 * j) = ∑ j ∈ Finset.range k, f j
          rw [← hEdef, hpart_eq])
        exact (heq i (Finset.mem_range.mpr hi)).symm
      -- rows at and above `k` contribute zero
      have hIco_zero : ∑ i ∈ Finset.Ico k h, f i = 0 := by
        have hsplit := Finset.sum_range_add_sum_Ico f hk_le
        rw [hpart_eq, htot_eq] at hsplit
        omega
      have hf_zero_above : ∀ i ∈ Finset.Ico k h, f i = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.Ico k h) ?_).mp hIco_zero
        intro i hi
        exact Nat.zero_le _
      have hk_mem : k ∈ Finset.Ico k h := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hfk : f k = 0 := hf_zero_above k hk_mem
      have hal_k : al k = 0 := by
        have : al k + be k = 0 := hfk
        omega
      have hbe_k : be k = 0 := by
        have : al k + be k = 0 := hfk
        omega
      -- threshold inequalities at `(k-1,k)` and `(k,k-1)`
      have hkm1_lt : k - 1 < k := by omega
      have hdiag_km1 : f (k - 1) = lam (2 * (k - 1)) := hdiag_eq (k - 1) hkm1_lt
      have hdiag_km1' : al (k - 1) + be (k - 1) = lam (2 * k - 2) := by
        have h2 : 2 * (k - 1) = 2 * k - 2 := by omega
        rw [← h2]
        exact hdiag_km1
      have hth1 : lam (2 * k - 1) ≤ al (k - 1) + be k := by
        have h := rowThresh_add_ge hY hS hT hno (i := k - 1) (j := k)
          (by omega : (k - 1) + k < h)
        have hidx : (k - 1) + k = 2 * k - 1 := by omega
        rwa [hidx] at h
      have hth2 : lam (2 * k - 1) ≤ al k + be (k - 1) := by
        have h := rowThresh_add_ge hY hS hT hno (i := k) (j := k - 1)
          (by omega : k + (k - 1) < h)
        have hidx : k + (k - 1) = 2 * k - 1 := by omega
        rwa [hidx] at h
      have hlam_pos : 0 < lam (2 * k - 1) := by
        apply rowW_pos_of_lt_height hY
        omega
      have hlam_eq_pair : lam (2 * k - 1) = lam (2 * k - 2) := by
        have := hlam_eq (k - 1) hkm1_lt
        have h2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        have h3 : 2 * (k - 1) = 2 * k - 2 := by omega
        rw [h2, h3] at this
        exact this
      -- combine: `β_{k-1} = 0` and then `λ_{2k-1} ≤ 0`
      have hbe_km1 : be (k - 1) = 0 := by
        -- `lam (2k-1) = lam (2k-2) = α_{k-1} + β_{k-1}`
        have hαle : al (k - 1) ≤ lam (2 * k - 2) := by omega
        omega
      omega
  · -- odd height `h = 2k+1`
    have hk_eq : h = 2 * k + 1 := by omega
    set E := ∑ i ∈ Finset.range (k + 1), lam (2 * i) with hEdef
    set E1 := ∑ i ∈ Finset.range k, lam (2 * i) with hE1def
    set O := ∑ i ∈ Finset.range k, lam (2 * i + 1) with hOdef
    have hE_split : E = E1 + lam (2 * k) := by
      rw [hEdef, hE1def, Finset.sum_range_succ]
    have hn_split : Y.card = E + O := by
      rw [hcard, hk_eq, sum_range_even_odd_succ]
    have hO_le : O ≤ E1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact rowW_anti hY (by omega : 2 * i ≤ 2 * i + 1)
    have hlam_pos : 0 < lam (2 * k) := by
      apply rowW_pos_of_lt_height hY
      omega
    have hnlt : Y.card < 2 * E := by omega
    have hEge : Y.card / 2 + 1 ≤ E := by
      have hlt : Y.card / 2 < E := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        omega
      omega
    -- partial sum over `i ≤ k` is at least `E`
    have hpart_ge : E ≤ ∑ i ∈ Finset.range h, f i := by
      have hsub : Finset.range (k + 1) ⊆ Finset.range h := by
        intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      have hle1 : ∑ i ∈ Finset.range (k + 1), f i ≤ ∑ i ∈ Finset.range h, f i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i hi hnot
        exact Nat.zero_le _
      have hle2 : E ≤ ∑ i ∈ Finset.range (k + 1), f i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        exact hdiag i (by omega)
      exact le_trans hle2 hle1
    exact le_trans hEge hpart_ge


/-! ## Matchings of the bipartite sum graph `B(Y)` -/

/-- A matching of the bipartite sum graph `B(Y)`: a finite set `E` of
ordered pairs `(u,v) ∈ Y × Y` with pairwise distinct left endpoints,
pairwise distinct right endpoints, and `u + v ∈ Y` for every pair. -/
structure BMatch (Y : Finset P2) where
  /-- The edge set, as ordered pairs `(left endpoint, right endpoint)`. -/
  E : Finset (P2 × P2)
  /-- Both endpoints of every edge lie in `Y`. -/
  hmem : ∀ e ∈ E, e.1 ∈ Y ∧ e.2 ∈ Y
  /-- The sum of the endpoints of every edge lies in `Y`. -/
  hsum : ∀ e ∈ E, (e.1.1 + e.2.1, e.1.2 + e.2.2) ∈ Y
  /-- Left endpoints are pairwise distinct. -/
  hL : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.1 = e2.1 → e1 = e2
  /-- Right endpoints are pairwise distinct. -/
  hR : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.2 = e2.2 → e1 = e2

/-- Every `B(Y)`-matching has at most `|Y|` edges. -/
lemma BMatch.card_le {Y : Finset P2} (M : BMatch Y) : M.E.card ≤ Y.card := by
  have hsub : M.E.image Prod.fst ⊆ Y := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    exact (M.hmem e he).1
  have hinj : Set.InjOn (fun e : P2 × P2 => e.1) (M.E : Set (P2 × P2)) := by
    intro e1 h1 e2 h2 h
    exact M.hL e1 h1 e2 h2 h
  have hc : (M.E.image Prod.fst).card = M.E.card := Finset.card_image_of_injOn hinj
  calc M.E.card = (M.E.image Prod.fst).card := hc.symm
    _ ≤ Y.card := Finset.card_le_card hsub

/-- The matching number `β(Y)` of the bipartite sum graph `B(Y)`. -/
noncomputable def beta (Y : Finset P2) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : BMatch Y, M.E.card = k) Y.card

/-- Every `B(Y)`-matching has at most `β(Y)` edges. -/
lemma le_beta {Y : Finset P2} (M : BMatch Y) : M.E.card ≤ beta Y := by
  classical
  unfold beta
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : BMatch Y, M.E.card = k) Y.card < M.E.card :=
    Nat.lt_of_not_ge hnot
  exact Nat.findGreatest_is_greatest hlt M.card_le ⟨M, rfl⟩

/-- `β(Y)` is attained by an explicit matching. -/
lemma exists_beta_matching (Y : Finset P2) :
    ∃ M : BMatch Y, M.E.card = beta Y := by
  classical
  unfold beta
  have hP0 : (fun k => ∃ M : BMatch Y, M.E.card = k) 0 :=
    ⟨⟨∅, by simp, by simp, by simp, by simp⟩, by simp⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : BMatch Y, M.E.card = k)
    (Nat.zero_le Y.card) hP0

/-! ## The boundary graph `B'(Y)` -/

/-- A matching of `B'(Y)`: a matching of `B(Y)` whose left endpoints are
nonzero and whose right endpoints are not corners of `Y`. -/
structure BMatchB (Y : Finset P2) where
  /-- The edge set. -/
  E : Finset (P2 × P2)
  /-- Left endpoints lie in `Y \ {0}`. -/
  hmemL : ∀ e ∈ E, e.1 ∈ Y ∧ e.1 ≠ z2
  /-- Right endpoints lie in `Y \ Corners(Y)`. -/
  hmemR : ∀ e ∈ E, e.2 ∈ Y ∧ e.2 ∉ corners2 Y
  /-- The sum of the endpoints lies in `Y`. -/
  hsum : ∀ e ∈ E, (e.1.1 + e.2.1, e.1.2 + e.2.2) ∈ Y
  /-- Left endpoints are pairwise distinct. -/
  hL : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.1 = e2.1 → e1 = e2
  /-- Right endpoints are pairwise distinct. -/
  hR : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.2 = e2.2 → e1 = e2

/-- The matching number `ν(B'(Y))`. -/
noncomputable def betaB (Y : Finset P2) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : BMatchB Y, M.E.card = k) Y.card

/-- Every `B'(Y)`-matching has at most `ν(B'(Y))` edges. -/
lemma le_betaB {Y : Finset P2} (M : BMatchB Y) : M.E.card ≤ betaB Y := by
  classical
  unfold betaB
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : BMatchB Y, M.E.card = k) Y.card < M.E.card :=
    Nat.lt_of_not_ge hnot
  have hcl : M.E.card ≤ Y.card := by
    have hsub : M.E.image Prod.fst ⊆ Y := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      exact (M.hmemL e he).1
    have hinj : Set.InjOn (fun e : P2 × P2 => e.1) (M.E : Set (P2 × P2)) :=
      fun e1 h1 e2 h2 h => M.hL e1 h1 e2 h2 h
    have hc : (M.E.image Prod.fst).card = M.E.card := Finset.card_image_of_injOn hinj
    calc M.E.card = (M.E.image Prod.fst).card := hc.symm
      _ ≤ Y.card := Finset.card_le_card hsub
  exact Nat.findGreatest_is_greatest hlt hcl ⟨M, rfl⟩

/-- A corner of a 2D downset is maximal in the coordinate order. -/
lemma corner2_max {Y : Finset P2} (hY : IsDivset2 Y) {c v : P2}
    (hc : c ∈ corners2 Y) (hv : v ∈ Y)
    (hle : c.1 ≤ v.1 ∧ c.2 ≤ v.2) : v = c := by
  rw [corners2, Finset.mem_filter] at hc
  obtain ⟨hcY, hc1, hc2⟩ := hc
  by_contra hne
  have hlt : c.1 < v.1 ∨ c.2 < v.2 := by
    by_contra h
    push_neg at h
    exact hne (Prod.ext (le_antisymm hle.1 h.1) (le_antisymm hle.2 h.2)).symm
  rcases hlt with h1 | h2
  · have hv1 : c.1 + 1 ≤ v.1 := by omega
    have hmem : (c.1 + 1, c.2) ∈ Y := hY.2 v hv (c.1 + 1, c.2) hv1 hle.2
    exact hc1 hmem
  · have hv2 : c.2 + 1 ≤ v.2 := by omega
    have hmem : (c.1, c.2 + 1) ∈ Y := hY.2 v hv (c.1, c.2 + 1) hle.1 hv2
    exact hc2 hmem

/-- A corner `c` can only be added to `0`: if `c + v ∈ Y` then `v = 0`. -/
lemma corner2_add_eq_z2 {Y : Finset P2} (hY : IsDivset2 Y) {c v : P2}
    (hc : c ∈ corners2 Y)
    (hsum : (c.1 + v.1, c.2 + v.2) ∈ Y) : v = z2 := by
  have hmax := corner2_max hY hc hsum ⟨by omega, by omega⟩
  have h1 : v.1 = 0 := by
    have := congrArg Prod.fst hmax
    simp only at this
    omega
  have h2 : v.2 = 0 := by
    have := congrArg Prod.snd hmax
    simp only at this
    omega
  exact Prod.ext h1 h2

/-- Boundary corollary: deleting the left vertex `0` and the right corners
lowers the matching number of `B(Y)` by at most one,
`ν(B'(Y)) ≥ β(Y) - 1`. -/
lemma beta_le_betaB_add_one (Y : Finset P2) (hY : IsDivset2 Y) :
    beta Y ≤ betaB Y + 1 := by
  classical
  obtain ⟨M, hM⟩ := exists_beta_matching Y
  let E' : Finset (P2 × P2) :=
    M.E.filter (fun e => e.1 ≠ z2 ∧ e.2 ∉ corners2 Y)
  let M' : BMatchB Y :=
    { E := E'
      hmemL := by
        intro e he
        rw [Finset.mem_filter] at he
        exact ⟨(M.hmem e he.1).1, he.2.1⟩
      hmemR := by
        intro e he
        rw [Finset.mem_filter] at he
        exact ⟨(M.hmem e he.1).2, he.2.2⟩
      hsum := by
        intro e he
        rw [Finset.mem_filter] at he
        exact M.hsum e he.1
      hL := by
        intro e1 h1 e2 h2 h
        rw [Finset.mem_filter] at h1 h2
        exact M.hL e1 h1.1 e2 h2.1 h
      hR := by
        intro e1 h1 e2 h2 h
        rw [Finset.mem_filter] at h1 h2
        exact M.hR e1 h1.1 e2 h2.1 h }
  -- the edges removed by the restriction all have left endpoint `0`
  let Bad : Finset (P2 × P2) := M.E.filter (fun e => e.1 = z2)
  have hdiff_sub : M.E \ E' ⊆ Bad := by
    intro e he
    rw [Finset.mem_sdiff] at he
    obtain ⟨heM, heNot⟩ := he
    rw [Finset.mem_filter]
    refine ⟨heM, ?_⟩
    by_cases h1 : e.1 = z2
    · -- `e.1 = z2`
      exact h1
    · -- `e.2` is a corner, so `e.1 + e.2 ∈ Y` forces `e.1 = 0`
      have hpairnot : ¬ (e.1 ≠ z2 ∧ e.2 ∉ corners2 Y) := by
        intro hp
        exact heNot (Finset.mem_filter.mpr ⟨heM, hp⟩)
      have h2 : e.2 ∈ corners2 Y := by
        by_contra h2c
        exact hpairnot ⟨h1, h2c⟩
      have hsum' : (e.2.1 + e.1.1, e.2.2 + e.1.2) ∈ Y := by
        have h := M.hsum e heM
        simpa [add_comm] using h
      exact corner2_add_eq_z2 hY h2 hsum' 
  have hBad_le : Bad.card ≤ 1 := by
    have hsub : Bad.image Prod.fst ⊆ {(z2 : P2)} := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      rw [Finset.mem_filter] at he
      simp [he.2]
    have hinj : Set.InjOn (fun e : P2 × P2 => e.1) (Bad : Set (P2 × P2)) := by
      intro e1 h1 e2 h2 h
      exact M.hL e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1 h
    have hc : (Bad.image Prod.fst).card = Bad.card := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsub
    rw [hc, Finset.card_singleton] at hle
    exact hle
  have hdiff_le : (M.E \ E').card ≤ 1 := le_trans (Finset.card_le_card hdiff_sub) hBad_le
  have hEsub : E' ⊆ M.E := Finset.filter_subset _ _
  have hsplit := Finset.card_sdiff_add_card_eq_card hEsub
  have hE'ge : M.E.card ≤ E'.card + 1 := by omega
  have hbetaB : E'.card ≤ betaB Y := by
    exact le_betaB M'
  calc beta Y = M.E.card := hM.symm
    _ ≤ E'.card + 1 := hE'ge
    _ ≤ betaB Y + 1 := Nat.add_le_add_right hbetaB 1

end Cyl
end NumericalSemigroup.Paper33

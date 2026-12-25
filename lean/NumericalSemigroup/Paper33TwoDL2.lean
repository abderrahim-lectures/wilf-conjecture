import NumericalSemigroup.Paper33TwoDBase
import NumericalSemigroup.Paper33TwoDArith

/-!
# Lemma `lem:L2row` of Paper 33

For a nonempty finite 2D downset `Y` of size `n` with row widths
`λ_0 ≥ ⋯ ≥ λ_{r-1} ≥ 1`, define `E(Y) = ∑_{2i<r} λ_{2i}`. We prove

  `γ(Y) ≥ E(Y) ≥ n/2`.

The matching part uses, for every `i` with `2i < r`, the reflection
`(i,j) ↦ (i, λ_{2i} - 1 - j)` on the first `λ_{2i}` points of row `i`;
its sum is `(2i, λ_{2i}-1) ∈ Y`. The numerical part is the termwise
comparison `λ_{2i+1} ≤ λ_{2i}`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-- The row-reflection sum `E(Y) = ∑_{2i < r} λ_{2i}`, written using
`i < (r+1)/2` (equivalent to `2i < r`). -/
def E2 (Y : Finset P2) : ℕ :=
  ∑ i ∈ Finset.range ((height Y + 1) / 2), rowWidth Y (2 * i)

lemma range_div2_eq_filter (r : ℕ) :
    Finset.range ((r + 1) / 2) =
      (Finset.range r).filter (fun i => 2 * i < r) := by
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  constructor
  · intro h
    have h2 : 2 * i < r := (lt_div2_add_one_iff).mp h
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact (lt_div2_add_one_iff).mpr h2

/-- `E2` in the paper's filter form `∑_{2i<r} λ_{2i}`. -/
lemma E2_eq_filter_sum (Y : Finset P2) :
    E2 Y = ∑ i ∈ (Finset.range (height Y)).filter (fun i => 2 * i < height Y),
      rowWidth Y (2 * i) := by
  unfold E2
  rw [range_div2_eq_filter]

lemma E2_eq_even_sum_of_height (Y : Finset P2) {k : ℕ} (hk : height Y = 2 * k) :
    E2 Y = ∑ i ∈ Finset.range k, rowWidth Y (2 * i) := by
  unfold E2
  rw [hk]
  have hdiv : (2 * k + 1) / 2 = k := div2_two_mul_add_one k
  rw [hdiv]

lemma E2_eq_even_sum_of_height_odd (Y : Finset P2) {k : ℕ}
    (hk : height Y = 2 * k + 1) :
    E2 Y = ∑ i ∈ Finset.range (k + 1), rowWidth Y (2 * i) := by
  unfold E2
  rw [hk]
  have heq : (2 * k + 1 + 1) / 2 = k + 1 := by
    have h2 := div2_two_mul (k + 1)
    have harg : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [← harg]
    exact h2
  rw [heq]

/-- The row-reflection matching of `lem:L2row` covers exactly `E2 Y` vertices
of `G₂(Y)`. -/
lemma L2_matching_exists (Y : Finset P2) (hY : IsDown2 Y) :
    ∃ M : LoopyMatch Y, M.S.card = E2 Y := by
  classical
  let t : ℕ := (height Y + 1) / 2
  let m : ℕ → ℕ := fun i => rowWidth Y (2 * i)
  let S : Finset P2 := (Finset.range t).biUnion (fun i => rowPrefix i (m i))
  have hmem : ∀ u : P2, u ∈ S ↔ u.1 < t ∧ u.2 < m u.1 := by
    intro u
    exact mem_rowPrefix_biUnion (t := t) (m := m) (u := u)
  let partner : P2 → P2 := fun u =>
    if hu : u ∈ S then (u.1, rowWidth Y (2 * u.1) - 1 - u.2) else z2
  have hval : ∀ u, u ∈ S → partner u = (u.1, rowWidth Y (2 * u.1) - 1 - u.2) := by
    intro u huS
    simp [partner, huS]
  have hpartner_mem : ∀ u ∈ S, partner u ∈ S := by
    intro u huS
    have hu := (hmem u).mp huS
    have hjW : u.2 < rowWidth Y (2 * u.1) := by simpa [m] using hu.2
    rw [hval u huS, hmem]
    refine ⟨hu.1, ?_⟩
    simp only [m]
    omega
  refine ⟨{
    S := S
    partner := partner
    hS := ?_
    hpartner := hpartner_mem
    hinvol := ?_
    hsum := ?_ }, ?_⟩
  · intro u huS
    have hu := (hmem u).mp huS
    have ht2 : 2 * u.1 < height Y := (lt_div2_add_one_iff).mp hu.1
    have hmono : rowWidth Y (2 * u.1) ≤ rowWidth Y u.1 := by
      apply rowWidth_mono Y hY
      omega
    have hj : u.2 < rowWidth Y u.1 :=
      lt_of_lt_of_le (by simpa [m] using hu.2) hmono
    simpa using (mem_row_iff Y hY u.1 u.2).mpr hj
  · intro u huS
    have hpm := hpartner_mem u huS
    have hu := (hmem u).mp huS
    have hjW : u.2 < rowWidth Y (2 * u.1) := by simpa [m] using hu.2
    have hval2 : partner (partner u) =
        ((partner u).1, rowWidth Y (2 * (partner u).1) - 1 - (partner u).2) :=
      hval (partner u) hpm
    rw [hval2, hval u huS]
    apply Prod.ext
    · rfl
    · simp only
      omega
  · intro u huS
    have hu := (hmem u).mp huS
    have hjW : u.2 < rowWidth Y (2 * u.1) := by simpa [m] using hu.2
    have hWpos : 0 < rowWidth Y (2 * u.1) := Nat.zero_lt_of_lt hjW
    have hsum_eq : u + partner u = (2 * u.1, rowWidth Y (2 * u.1) - 1) := by
      rw [hval u huS]
      apply Prod.ext
      · change u.1 + u.1 = 2 * u.1
        omega
      · change u.2 + (rowWidth Y (2 * u.1) - 1 - u.2) = rowWidth Y (2 * u.1) - 1
        omega
    rw [hsum_eq]
    exact (mem_row_iff Y hY (2 * u.1) (rowWidth Y (2 * u.1) - 1)).mpr (by omega)
  · have hpair : ((Finset.range t : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i => rowPrefix i (m i)) := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      rw [mem_rowPrefix] at hpi hpj
      exact hij (hpi.1.symm.trans hpj.1)
    have hc := Finset.card_biUnion hpair
    change ((Finset.range t).biUnion (fun i => rowPrefix i (m i))).card = E2 Y
    rw [hc]
    calc ∑ i ∈ Finset.range t, (rowPrefix i (m i)).card
        = ∑ i ∈ Finset.range t, m i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact card_rowPrefix i (m i)
      _ = E2 Y := rfl

/-- Numerical part: `2 E(Y) ≥ n`, using `λ_{2i+1} ≤ λ_{2i}`. -/
lemma two_mul_E2_ge_card (Y : Finset P2) (hY : IsDown2 Y) :
    2 * E2 Y ≥ Y.card := by
  have hpos : 0 < height Y := height_pos Y hY
  have hcard := card_eq_sum_rowWidth Y hY
  have hmono : ∀ i : ℕ, rowWidth Y (2 * i + 1) ≤ rowWidth Y (2 * i) := by
    intro i
    apply rowWidth_mono Y hY
    omega
  rcases Nat.even_or_odd (height Y) with ⟨k, hkEven⟩ | ⟨k, hkOdd⟩
  · have hk : height Y = 2 * k := by omega
    have hE : E2 Y = ∑ i ∈ Finset.range k, rowWidth Y (2 * i) :=
      E2_eq_even_sum_of_height Y hk
    have hsplit : Y.card =
        (∑ i ∈ Finset.range k, rowWidth Y (2 * i)) +
          (∑ i ∈ Finset.range k, rowWidth Y (2 * i + 1)) := by
      rw [hcard, hk]
      exact sum_range_even_odd (fun i => rowWidth Y i) k
    have hOle : (∑ i ∈ Finset.range k, rowWidth Y (2 * i + 1)) ≤
        (∑ i ∈ Finset.range k, rowWidth Y (2 * i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hmono i
    omega
  · have hk : height Y = 2 * k + 1 := by omega
    have hE : E2 Y = ∑ i ∈ Finset.range (k + 1), rowWidth Y (2 * i) :=
      E2_eq_even_sum_of_height_odd Y hk
    have hsplit : Y.card =
        (∑ i ∈ Finset.range (k + 1), rowWidth Y (2 * i)) +
          (∑ i ∈ Finset.range k, rowWidth Y (2 * i + 1)) := by
      rw [hcard, hk]
      exact sum_range_even_odd_succ (fun i => rowWidth Y i) k
    have hOle1 : (∑ i ∈ Finset.range k, rowWidth Y (2 * i + 1)) ≤
        (∑ i ∈ Finset.range k, rowWidth Y (2 * i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hmono i
    have hOle2 : (∑ i ∈ Finset.range k, rowWidth Y (2 * i)) ≤
        (∑ i ∈ Finset.range (k + 1), rowWidth Y (2 * i)) := by
      rw [Finset.sum_range_succ (fun i => rowWidth Y (2 * i)) k]
      exact Nat.le_add_right _ _
    omega

/-- Paper 33, Lemma `lem:L2row`: for every nonempty finite 2D downset `Y`,
with row-reflection sum `E(Y) = ∑_{2i<r} λ_{2i}`,
`γ(Y) ≥ E(Y) ≥ n/2`. -/
theorem lem_L2row (Y : Finset P2) (hY : IsDown2 Y) (_hne : Y.Nonempty) :
    γ Y ≥ E2 Y ∧ 2 * E2 Y ≥ Y.card := by
  constructor
  · obtain ⟨M, hM⟩ := L2_matching_exists Y hY
    have hle := le_γ M
    omega
  · exact two_mul_E2_ge_card Y hY

/-- Corollary in `ℕ`-division form: `E(Y) ≥ n / 2`. -/
lemma lem_L2row_div (Y : Finset P2) (hY : IsDown2 Y) (hne : Y.Nonempty) :
    E2 Y ≥ Y.card / 2 := by
  have h := lem_L2row Y hY hne
  have hdm := Nat.div_add_mod Y.card 2
  have hmod := Nat.mod_lt Y.card (by norm_num : 0 < 2)
  omega

end

end NumericalSemigroup.Paper33

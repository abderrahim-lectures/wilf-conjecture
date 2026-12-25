import NumericalSemigroup.TypeIndex

/-!
# The semigroup primal vector `lpX`

`lpX S i` is the LP vector attached to a semigroup `S` (with `q = 6`,
`p_5 = 0`) and cell index `i`: on a valid column `(t,j)` it is the
cardinality of the type fiber `cellFiber S i t j`, and it is `0` on invalid
columns.  We prove that it agrees with the fiber cardinality on every
column (invalid fibers are empty).
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

instance instDecidableValid (p : List Nat) (c : Cell) (col : Col p c) :
    Decidable (valid p c col) := by
  unfold valid
  infer_instance

/-- The semigroup-side LP primal vector. -/
noncomputable def lpX (S : NS) (i : Nat) : Col (prof S) (cellAt i) → ℚ :=
  fun col =>
    if valid (prof S) (cellAt i) col
    then ((cellFiber S i col.1 col.2.val).card : ℚ)
    else 0

lemma richType_info_r_ge_two {S : NS} {i : Nat}
    (t : Fin (Tnum (prof S) (cellAt i))) :
    2 ≤ (RInfo (prof S) (cellAt i) t).r ∧
      (RInfo (prof S) (cellAt i) t).r ≤ 6 := by
  have hrt := get_richTypes_mem (p := prof S) (c := cellAt i) t
  have hrg := richType_r_ge_two hrt
  have hrc := richType_info_r_cap hrt
  constructor
  · rw [show RInfo (prof S) (cellAt i) t =
        ((richTypes (prof S) (cellAt i)).get t).info from rfl, hrc.1]
    exact hrg.1
  · rw [show RInfo (prof S) (cellAt i) t =
        ((richTypes (prof S) (cellAt i)).get t).info from rfl, hrc.1]
    exact hrg.2

lemma card_cellFiber_eq_zero_of_not_valid {S : NS} (hq : S.q = 6)
    (hp5 : S.p 5 = 0) {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (t : Fin (Tnum (prof S) (cellAt i))) (j : Fin 7)
    (hv : ¬ valid (prof S) (cellAt i) (t, j)) :
    (cellFiber S i t j.val).card = 0 := by
  by_cases hj2 : 2 ≤ j.val
  · by_contra hcard
    have hpos : 0 < (cellFiber S i t j.val).card := Nat.pos_of_ne_zero hcard
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    exact hv (cellFiber_subset_valid hq hp5 hi hj2 (by omega) hcell x hx)
  · have hr := richType_info_r_ge_two (S := S) (i := i) t
    have hzero : cellFiber S i t j.val = ∅ :=
      cellFiber_empty_of_j_lt_two t rfl (by omega) hr.1
    simp [hzero]

lemma lpX_eq_card {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (col : Col (prof S) (cellAt i)) :
    lpX S i col = ((cellFiber S i col.1 col.2.val).card : ℚ) := by
  unfold lpX
  by_cases hv : valid (prof S) (cellAt i) col
  · simp [hv]
  · simp only [hv, ite_false]
    have hz := card_cellFiber_eq_zero_of_not_valid hq hp5 hi hcell col.1 col.2 hv
    rw [hz]
    norm_num

lemma lpX_nonneg (S : NS) (i : Nat) (col : Col (prof S) (cellAt i)) :
    0 ≤ lpX S i col := by
  unfold lpX
  split_ifs <;> positivity

end
end Q6LP

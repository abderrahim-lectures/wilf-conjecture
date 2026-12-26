import NumericalSemigroup.Paper6Q8BigM2

/-!
# Paper 6: feasibility of the concrete point and semantic reduction
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

namespace Paper6Q8

noncomputable section

/-- The concrete semigroup point `(xNat, zNat)` is feasible for `Q8Feasible`. -/
lemma q8Feasible_xNat {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hn3 : 3 ≤ S.Pleft.card) (hn8 : S.Pleft.card ≤ 8) :
    Q8Feasible (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ))
      (zNat (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ))) := by
  classical
  have hp1 : 1 ≤ pOf S 0 := GeneralProfileBands.p_one_pos (S := S)
  have hp : IsQ8Profile (pOf S) := isQ8Profile_pOf hq hp7 hn3 hn8
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ j hnot
    exact xNat_eq_zero_of_not hnot
  · intro τ htype
    exact xNat_cap hq hp7 hcQ hcontQ hα τ htype
  · intro r hr
    exact xNat_rsum hq hp7 hcQ hcontQ hα hr
  · intro r hr w hw
    exact xNat_macaulay hq hp7 hcQ hcontQ hα hr hw
  · intro r hr u hu k hk hbig
    exact xNat_scaling hq hp7 hcQ hcontQ hα hr hu hk hbig
  · intro r j
    unfold zNat
    by_cases h : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r = 0
    · simp [h]
    · simp [h]
  · intro r hr j hj
    have hdeg := xNat_rsum (S := S) hq hp7 hcQ hcontQ hα hr
    have hmem : j ∈ Finset.range 9 := by
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    have hsingle : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r ≤
        ∑ j' ∈ Finset.range 9, beta (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) j' r :=
      Finset.single_le_sum (f := fun j' => beta (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) j' r) (fun _ _ => Nat.zero_le _) hmem
    have hle : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r ≤
        Nat.choose (profileSum (pOf S) + r - 2) r := le_trans hsingle hdeg
    unfold zNat
    by_cases hb : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r = 0
    · simp [hb]
    · rw [if_neg hb]
      simpa using hle
  · intro a ha b hb
    rcases a with ⟨u, r⟩
    rcases b with ⟨v, s⟩
    dsimp only
    exact bigM_row_core (S := S) hq hp7 hcQ hcontQ hα hp1
      (u := u) (r := r) (v := v) (s := s) rfl rfl rfl rfl ha hb

/-- **Semantic reduction for Lemma `lem:q8lp`**: every depth-eight
semigroup with `p_7 = 0` and `3 ≤ n ≤ 8` yields a feasible point of the
finite profile-cell relaxation with objective at most `W_0 - Φ_8(n)`. -/
theorem q8SemanticReduction : Q8SemanticReduction := by
  intro S hq hp7 hn3 hn8
  have hα0 : 0 ≤ Q8LP.alphaQ S := Q8LP.alphaQ_nonneg S
  have hα1 : Q8LP.alphaQ S < 1 := Q8LP.alphaQ_lt_one S
  obtain ⟨cQ, hcQ, hcontQ⟩ := Q8LP.exists_cell_cells36 hα0 hα1
  refine ⟨pOf S, ofQ8Cell cQ, xNat S (pOf S) (ofQ8Cell cQ),
    zNat (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)),
    isQ8Profile_pOf hq hp7 hn3 hn8, ofQ8Cell_mem_cells hcQ, ?_, ?_⟩
  · exact q8Feasible_xNat hq hp7 hcQ hcontQ rfl hn3 hn8
  · rw [lin_eq_linConst_add_primalObj hq hp7 hcQ hcontQ rfl]
    exact Q8LP.lp_objective_bound hq hp7 hcQ hcontQ rfl

end

end Paper6Q8

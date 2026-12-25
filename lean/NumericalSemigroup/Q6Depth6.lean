import NumericalSemigroup.Q6BridgeMain
import NumericalSemigroup.Q6Rounding
import NumericalSemigroup.Paper5Assembly
import NumericalSemigroup.GeneralProfileBands

/-!
# Depth-six bound from the verified `q = 6` LP certificates

This module combines the checker-to-semantics bridge `certifies_of_certFor`
with the semigroup-to-LP primal feasibility (`Q6LP.primal_feasible`) and
objective bound (`Q6LP.lpX_objective_le`) to prove `lem:d6lp`, and then
instantiates `Paper5Assembly.thm_depth6_of_lp` to obtain `thm:depth6`.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6Bridge

noncomputable section

open Q6LP GeneralProfilesQ6

/-- `lem:d6lp`: the `q = 6`, `p_5 = 0`, `3 ≤ n ≤ 6` bound for every
numerical semigroup, from the verified LP dual certificates. -/
theorem lem_d6lp :
    ∀ S : NS, S.q = 6 → S.p 5 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 6 →
      FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 := by
  intro S hq hp5 hn3 hn6
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  have hcard : S.p 1 + S.p 2 + S.p 3 + S.p 4 = S.Pleft.card := by
    rw [Q6.Pleft_card_eq_profile (S := S) hq hp5]
  have hsumlo : 2 ≤ S.p 1 + S.p 2 + S.p 3 + S.p 4 := by omega
  have hsumhi : S.p 1 + S.p 2 + S.p 3 + S.p 4 ≤ 6 := by omega
  have hα0 : (0 : ℚ) ≤ (S.rho : ℚ) / (S.mult : ℚ) := by
    exact div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (le_of_lt S.mult_pos))
  have hmq : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hα1 : (S.rho : ℚ) / (S.mult : ℚ) < 1 := by
    rw [div_lt_iff₀ hmq]
    have hcast : (S.rho : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.rho_lt_mult
    simpa using hcast
  obtain ⟨ic, hcell⟩ := exists_cell ((S.rho : ℚ) / (S.mult : ℚ)) hα0 hα1
  have hi : ic.val < 20 := ic.isLt
  obtain ⟨r, hr⟩ := certFor_exists_of_valid (S.p 1) (S.p 2) (S.p 3) (S.p 4)
    ic.val hp1 hsumlo hsumhi hi
  have hcertLP : Certifies (prof S) (cellAt ic.val) := by
    have h := certifies_of_certFor
      (p := [S.p 1, S.p 2, S.p 3, S.p 4]) (cell := ic.val) (r := r) hr
    simpa [prof] using h
  have hn_eq : nOf (prof S) = S.Pleft.card := nOf_prof_eq_Pleft (S := S) hq hp5
  have hn2 : 2 ≤ nOf (prof S) := by omega
  have hn6' : nOf (prof S) ≤ 6 := by omega
  have hfeas := primal_feasible (S := S) hq hp5 hi hcell
  have hobj := lpX_objective_le (S := S) hq hp5 hi hcell hn2 hn6'
  have hz := cert_sound hcertLP hfeas hobj
  rw [hn_eq] at hz
  omega

/-- `thm:depth6`: the all-profile depth-six Wilf bound, obtained from
`lem:d6lp` and `Paper5Assembly.thm_depth6_of_lp`. -/
theorem thm_depth6 :
    ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.thm_depth6_of_lp lem_d6lp

end
end Q6Bridge

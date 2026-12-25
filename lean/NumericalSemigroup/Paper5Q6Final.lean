import NumericalSemigroup.Q6BridgeMain
import NumericalSemigroup.Q6Rounding
import NumericalSemigroup.Paper5Assembly
import NumericalSemigroup.Q6Verify

/-!
# Paper 5: `lem:d6lp` from the verified `q = 6` dual certificate table

This coordinator wrapper combines:
* `Q6Verify.certFor_exists_of_valid` (every valid profile with `2 ≤ n ≤ 6`
  has a kernel-checked certificate record for each of the 20 cells),
* `Q6Bridge.certifies_of_checkRecWithRaw` (a passing record yields the
  semantic `Q6LP.Certifies` predicate),
* `Q6LP.primal_feasible` and `Q6LP.lpX_objective_le` (the semigroup gives a
  primal feasible point whose LP objective plus rounding is at most
  `W_0(S) - Φ_6(n)`), and `Q6LP.cert_sound` (weak duality for the scaled
  rational certificate),
to obtain `lem:d6lp`: `Φ_6(n) ≤ W_0(S)` for `q = 6`, `p_5 = 0`, `2 ≤ n ≤ 6`.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Paper5Q6Final

open Q6LP
open GeneralProfilesQ6
open Q6Bridge

/-- Membership in `certRecords` from a successful `certFor` lookup. -/
lemma mem_certRecords_of_certFor {p : List Nat} {cell : Nat} {r : Rec}
    (h : certFor p cell = some r) : r ∈ certRecords := by
  unfold certFor at h
  cases hb : blockFor p with
  | none =>
    rw [hb] at h
    simp at h
  | some b =>
    rw [hb] at h
    have hbmem : b ∈ allBlocks := (blockFor_spec hb).1
    have hrmem : r ∈ b.recs := find?_mem_of_eq_some' h
    simpa [certRecords] using List.mem_flatMap.mpr ⟨b, hbmem, hrmem⟩

/-- A `certFor` record yields the semantic dual certificate. -/
theorem certifies_of_certFor {p : List Nat} {cell : Nat} {r : Rec}
    (h : certFor p cell = some r) : Certifies p (cellAt cell) := by
  have hspec := certFor_spec h
  have hmem := mem_certRecords_of_certFor h
  have hWgood := hWGood_of_mem_certRecords hmem
  have hchk := certifies_of_checkRecWithRaw (p := p) (raw := rawStates p)
    (r := r) rfl hWgood hspec.2.2
  rwa [hspec.2.1] at hchk

/-- **Lemma `lem:d6lp`**: for `q = 6`, `p_5 = 0` and `2 ≤ n ≤ 6`,
`W_0(S) ≥ Φ_6(n)`. -/
theorem lem_d6lp_core (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0)
    (hn2 : 2 ≤ S.Pleft.card) (hn6 : S.Pleft.card ≤ 6) :
    FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 := by
  have hpeq : nOf (prof S) = S.Pleft.card := nOf_prof_eq_Pleft hq hp5
  have hn2' : 2 ≤ nOf (prof S) := by omega
  have hn6' : nOf (prof S) ≤ 6 := by omega
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 = S.Pleft.card := by
    have h := nOf_prof (S := S)
    rw [nOf_prof_eq_Pleft hq hp5] at h
    exact h.symm
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos
  have hlo : 2 ≤ S.p 1 + S.p 2 + S.p 3 + S.p 4 := by omega
  have hhi : S.p 1 + S.p 2 + S.p 3 + S.p 4 ≤ 6 := by omega
  have halpha0 : (0 : ℚ) ≤ (S.rho : ℚ) / (S.mult : ℚ) := by positivity
  have halpha1 : (S.rho : ℚ) / (S.mult : ℚ) < 1 := by
    have hm : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
    rw [div_lt_one hm]
    exact_mod_cast S.rho_lt_mult
  obtain ⟨i, hi⟩ := exists_cell ((S.rho : ℚ) / (S.mult : ℚ)) halpha0 halpha1
  obtain ⟨r, hr⟩ := certFor_exists_of_valid (S.p 1) (S.p 2) (S.p 3) (S.p 4)
    i.val hp1 hlo hhi i.isLt
  have hr' : certFor (prof S) i.val = some r := by
    simpa [prof] using hr
  have hcert : Certifies (prof S) (cellAt i.val) := certifies_of_certFor hr'
  have hprim := primal_feasible (S := S) hq hp5 i.isLt hi
  have hobj := lpX_objective_le (S := S) hq hp5 i.isLt hi hn2' hn6'
  have hsound := cert_sound (p := prof S) (c := cellAt i.val) hcert
    (x := lpX S i.val) (z := S.W0 - FinalConditional.Phi 6 (nOf (prof S)))
    hprim hobj
  have hnonneg : 0 ≤ S.W0 - FinalConditional.Phi 6 (nOf (prof S)) := by
    exact_mod_cast hsound
  rw [hpeq] at hnonneg
  omega

/-- Paper-facing form of `lem:d6lp`. -/
theorem lem_d6lp (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0)
    (hn2 : 2 ≤ S.Pleft.card) (hn6 : S.Pleft.card ≤ 6) :
    FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 :=
  lem_d6lp_core S hq hp5 hn2 hn6

/-- Unconditional `thm:depth6` from the verified certificate table. -/
theorem thm_depth6 :
    ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.thm_depth6_of_lp
    (fun S hq hp5 hn3 hn6 => lem_d6lp_core S hq hp5 (by omega) hn6)

end Paper5Q6Final

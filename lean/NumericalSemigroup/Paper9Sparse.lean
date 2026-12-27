import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper7Core
import NumericalSemigroup.Paper31Core

/-!
# Paper 9, Section 6: the sparse Wilf range

Candidate module for `papers/wilf-topheavy-sparse.tex` (v2, 2026-12-21),
Section `sec:sparse`: `lem:deficit`, `lem:B3`, `thm:sparse`,
`cor:sparseconsequence`, plus the explicit finite predicate
`SparseFiniteCheck` checked by `m5_verify_sparse9.py`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-! ## Kunz/Apéry table and deficit coordinates -/

/-- The Apéry table entry in residue `r mod m`:
for `r < m = S.mult` this is the least element of `S` congruent to `r`,
extended by `0` outside `[0,m)`. -/
noncomputable def aperyW (S : NS) (r : ℕ) : ℕ :=
  if h : r < S.mult then S.aperyRep ⟨r, h⟩ else 0

lemma aperyW_of_lt {S : NS} {r : ℕ} (hr : r < S.mult) :
    aperyW S r = S.aperyRep ⟨r, hr⟩ := by
  unfold aperyW
  exact dif_pos hr

lemma aperyW_mod {S : NS} {r : ℕ} (hr : r < S.mult) :
    aperyW S r % S.mult = r := by
  rw [aperyW_of_lt hr]
  exact S.aperyRep_mod ⟨r, hr⟩

lemma aperyW_mem {S : NS} {r : ℕ} (hr : r < S.mult) : aperyW S r ∈ S := by
  rw [aperyW_of_lt hr]
  exact (S.aperyRep_spec ⟨r, hr⟩).1

lemma aperyW_apery {S : NS} {r : ℕ} (hr : r < S.mult) : aperyW S r ∈ S.apery := by
  rw [aperyW_of_lt hr]
  exact (S.mem_apery).2 (S.aperyRep_apery ⟨r, hr⟩)

lemma aperyW_zero (S : NS) : aperyW S 0 = 0 := by
  have h := S.mult_pos
  unfold aperyW
  rw [dif_pos h]
  exact S.aperyRep_zero

/-- Kunz coordinate `k_r = (w_r - r)/m = w_r/m` for `r < m`. -/
noncomputable def kunzK (S : NS) (r : ℕ) : ℕ :=
  if h : r < S.mult then S.kunzCoord ⟨r, h⟩ else 0

lemma aperyW_eq_residue_add_mul_kunzK {S : NS} {r : ℕ} (hr : r < S.mult) :
    aperyW S r = r + S.mult * kunzK S r := by
  rw [aperyW_of_lt hr]
  unfold kunzK
  rw [dif_pos hr]
  exact S.aperyRep_eq_residue_add_mul_kunz ⟨r, hr⟩

lemma kunzK_zero (S : NS) : kunzK S 0 = 0 := by
  have h := S.mult_pos
  unfold kunzK
  rw [dif_pos h]
  exact S.kunzCoord_zero

lemma kunzK_pos_of_pos {S : NS} {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    1 ≤ kunzK S r := by
  unfold kunzK
  rw [dif_pos hrm]
  exact S.kunzCoord_pos_of_pos_residue ⟨r, hrm⟩ (by exact lt_of_lt_of_le Nat.zero_lt_one hr1)

/-- The residue threshold `r* = m - 1 - ρ`. -/
noncomputable def rstar (S : NS) : ℕ := S.mult - 1 - S.rho

/-- The upper Kunz bound `b_r = q` for `r ≤ r*`, and `q-1` otherwise. -/
noncomputable def bcoef (S : NS) (r : ℕ) : ℕ :=
  if r ≤ rstar S then S.q else S.q - 1

/-- The order bit `δ_r = 0` for `r ≤ r*`, and `1` otherwise. -/
noncomputable def deltaBit (S : NS) (r : ℕ) : ℕ :=
  if r ≤ rstar S then 0 else 1

/-- The deficit `d_r = b_r - k_r`. -/
noncomputable def deficit (S : NS) (r : ℕ) : ℕ := bcoef S r - kunzK S r

/-- The sparse deficit `Δ = |L| - q` of Section 6. -/
noncomputable def sparseDelta (S : NS) : ℕ := S.L.card - S.q

lemma q_mul_eq_pred_add (S : NS) (hq : 1 ≤ S.q) :
    S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
  calc S.q * S.mult = ((S.q - 1) + 1) * S.mult := by
        rw [Nat.sub_add_cancel hq]
    _ = (S.q - 1) * S.mult + 1 * S.mult := by rw [Nat.add_mul]
    _ = (S.q - 1) * S.mult + S.mult := by rw [Nat.one_mul]

lemma conductor_add_mult_eq (S : NS) :
    S.conductor + S.mult = S.q * S.mult + (S.mult - S.rho) := by
  have h := S.conductor_add_rho
  have hlt := S.rho_lt_mult
  omega

lemma conductor_add_mult_sub_one_eq (S : NS) :
    S.conductor + S.mult - 1 = S.q * S.mult + (S.mult - 1 - S.rho) := by
  have h := S.conductor_add_rho
  have hlt := S.rho_lt_mult
  have hm := S.mult_ge_two
  omega

lemma rho_le_mult_sub_two (S : NS) : S.rho ≤ S.mult - 2 := by
  have hlt := S.rho_lt_mult
  have hm2 := S.mult_ge_two
  by_contra hnot
  have hge : S.mult - 1 ≤ S.rho := by omega
  have hle : S.rho ≤ S.mult - 1 := by omega
  have hrho : S.rho = S.mult - 1 := le_antisymm hle hge
  have hq1 : 1 ≤ S.q := S.q_pos
  have hm1 : 1 ≤ S.mult := by omega
  have hc_add : S.conductor + (S.mult - 1) = S.q * S.mult := by
    simpa [hrho] using S.conductor_add_rho
  have hqm := q_mul_eq_pred_add S hq1
  have hc_eq : S.conductor = (S.q - 1) * S.mult + 1 := by
    have htmp : S.conductor + (S.mult - 1) =
        ((S.q - 1) * S.mult + 1) + (S.mult - 1) := by
      calc S.conductor + (S.mult - 1) = S.q * S.mult := hc_add
        _ = (S.q - 1) * S.mult + S.mult := hqm
        _ = (S.q - 1) * S.mult + ((S.mult - 1) + 1) := by
              rw [Nat.sub_add_cancel hm1]
        _ = ((S.q - 1) * S.mult + 1) + (S.mult - 1) := by omega
    exact Nat.add_right_cancel htmp
  have hfrob : S.frob = (S.q - 1) * S.mult := by
    have hc : S.frob + 1 = (S.q - 1) * S.mult + 1 := by
      simpa [NS.conductor] using hc_eq
    exact Nat.add_right_cancel hc
  exact S.frob_not_mem (by rw [hfrob]; exact S.mul_mult_mem (S.q - 1))

lemma rstar_pos (S : NS) : 1 ≤ rstar S := by
  have h := rho_le_mult_sub_two S
  have hm := S.mult_ge_two
  unfold rstar
  omega

lemma rstar_lt_mult (S : NS) : rstar S < S.mult := by
  unfold rstar
  have := S.rho_lt_mult
  omega

lemma rstar_mem_Icc (S : NS) : rstar S ∈ Finset.Icc 1 (S.mult - 1) := by
  rw [Finset.mem_Icc]
  exact ⟨rstar_pos S, by have := rstar_lt_mult S; omega⟩

lemma le_rstar_iff {S : NS} {r : ℕ} (hrm : r < S.mult) :
    r ≤ rstar S ↔ r + S.rho ≤ S.mult - 1 := by
  have hrho := S.rho_lt_mult
  unfold rstar
  omega

lemma rstar_lt_iff {S : NS} {r : ℕ} (hrm : r < S.mult) :
    rstar S < r ↔ S.mult - S.rho ≤ r := by
  have hrho := S.rho_lt_mult
  unfold rstar
  omega

lemma bcoef_le_q (S : NS) (r : ℕ) : bcoef S r ≤ S.q := by
  unfold bcoef
  split_ifs <;> omega

lemma deltaBit_le_one (S : NS) (r : ℕ) : deltaBit S r ≤ 1 := by
  unfold deltaBit
  split_ifs <;> omega

lemma bcoef_eq_q_sub_deltaBit (S : NS) (r : ℕ) :
    bcoef S r = S.q - deltaBit S r := by
  unfold bcoef deltaBit
  split_ifs <;> omega

lemma aperyW_le_frob_add_mult {S : NS} {r : ℕ} (hr : r < S.mult) :
    aperyW S r ≤ S.frob + S.mult :=
  S.apery_le_frob_add_mult (aperyW_apery hr)

lemma aperyW_lt_succ_mul (S : NS) {r : ℕ} (hrm : r < S.mult) :
    aperyW S r < (S.q + 1) * S.mult := by
  have hwlt : aperyW S r < S.conductor + S.mult :=
    S.apery_lt_conductor_add_mult ((S.mem_apery).1 (aperyW_apery hrm))
  have hcm := conductor_add_mult_eq S
  have hle : S.mult - S.rho ≤ S.mult := Nat.sub_le _ _
  calc aperyW S r < S.conductor + S.mult := hwlt
    _ = S.q * S.mult + (S.mult - S.rho) := hcm
    _ ≤ S.q * S.mult + S.mult := Nat.add_le_add_left hle _
    _ = (S.q + 1) * S.mult := by rw [Nat.succ_mul]

lemma kunzK_le_q (S : NS) {r : ℕ} (hrm : r < S.mult) : kunzK S r ≤ S.q := by
  have hw := aperyW_eq_residue_add_mul_kunzK hrm
  have hlt := aperyW_lt_succ_mul S hrm
  rw [hw] at hlt
  have hlt2 : S.mult * kunzK S r < S.mult * (S.q + 1) := by
    rw [Nat.mul_comm (S.q + 1) S.mult] at hlt
    omega
  have hlt3 : kunzK S r < S.q + 1 := Nat.lt_of_mul_lt_mul_left hlt2
  omega

lemma kunzK_le_pred_of_gt_rstar (S : NS) {r : ℕ} (hrg : rstar S < r)
    (hrm : r < S.mult) : kunzK S r ≤ S.q - 1 := by
  have hw := aperyW_eq_residue_add_mul_kunzK hrm
  have hlt : aperyW S r < S.conductor + S.mult :=
    S.apery_lt_conductor_add_mult ((S.mem_apery).1 (aperyW_apery hrm))
  have hcm := conductor_add_mult_eq S
  have hrho_le : S.mult - S.rho ≤ r := (rstar_lt_iff hrm).1 hrg
  by_contra hnot
  have hkq : S.q ≤ kunzK S r := by omega
  have hmul : S.q * S.mult ≤ S.mult * kunzK S r := by
    rw [Nat.mul_comm S.q S.mult]
    exact Nat.mul_le_mul_left S.mult hkq
  have hwr : S.conductor + S.mult ≤ aperyW S r := by
    rw [hw, hcm]
    omega
  omega

lemma kunzK_le_bcoef {S : NS} {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    kunzK S r ≤ bcoef S r := by
  by_cases hcase : r ≤ rstar S
  · have hb : bcoef S r = S.q := by simp [bcoef, hcase]
    rw [hb]; exact kunzK_le_q S hrm
  · have hgt : rstar S < r := Nat.lt_of_not_ge hcase
    have hb : bcoef S r = S.q - 1 := by
      unfold bcoef
      simp [hcase]
    rw [hb]; exact kunzK_le_pred_of_gt_rstar S hgt hrm

lemma deficit_le_pred {S : NS} {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hq : 2 ≤ S.q) : deficit S r ≤ S.q - 1 := by
  have hk1 := kunzK_pos_of_pos hr1 hrm
  have hk := kunzK_le_bcoef hr1 hrm
  have hb := bcoef_le_q S r
  unfold deficit
  omega

lemma deltaBit_eq_zero_of_deficit_top {S : NS} {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < S.mult) (hq : 2 ≤ S.q)
    (hd : deficit S r = S.q - 1) : deltaBit S r = 0 := by
  have hk1 := kunzK_pos_of_pos hr1 hrm
  by_contra h
  have hb1 : deltaBit S r = 1 := by have := deltaBit_le_one S r; omega
  have hgt : rstar S < r := by
    by_contra hle
    have hle' : r ≤ rstar S := le_of_not_gt hle
    have : deltaBit S r = 0 := by simp [deltaBit, hle']
    omega
  have hbcoef : bcoef S r = S.q - 1 := by
    unfold bcoef
    have hnot : ¬ r ≤ rstar S := by omega
    simp [hnot]
  unfold deficit at hd
  rw [hbcoef] at hd
  omega

lemma deltaBit_zero_of_le_rstar {S : NS} {r : ℕ} (h : r ≤ rstar S) :
    deltaBit S r = 0 := by
  unfold deltaBit
  simp [h]

lemma deltaBit_one_of_gt_rstar {S : NS} {r : ℕ} (h : rstar S < r) :
    deltaBit S r = 1 := by
  unfold deltaBit
  have hnot : ¬ r ≤ rstar S := by omega
  simp [hnot]

lemma frob_eq_pred_q_mul_add_rstar (S : NS) :
    S.frob = (S.q - 1) * S.mult + rstar S := by
  have hq1 : 1 ≤ S.q := S.q_pos
  have hm2 := S.mult_ge_two
  have hrho := rho_le_mult_sub_two S
  have hsum := S.conductor_add_rho
  have hqm := q_mul_eq_pred_add S hq1
  unfold rstar
  unfold NS.conductor at hsum
  rw [hqm] at hsum
  omega

lemma aperyW_rstar (S : NS) : aperyW S (rstar S) = S.frob + S.mult := by
  have hr : rstar S < S.mult := rstar_lt_mult S
  have hFm_ap : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
  have hFeq := frob_eq_pred_q_mul_add_rstar S
  have hFmod : S.frob % S.mult = rstar S := by
    rw [hFeq, Nat.add_comm, ← Nat.mul_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr]
  have hmodFm : (S.frob + S.mult) % S.mult = rstar S := by
    rw [Nat.add_mod, hFmod, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hr]
  have h := S.eq_aperyRep_of_mem_apery hFm_ap
  have he12 : (⟨(S.frob + S.mult) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
      ⟨rstar S, hr⟩ := Fin.ext hmodFm
  rw [he12] at h
  rw [aperyW_of_lt hr]
  exact h.symm

lemma kunzK_rstar (S : NS) : kunzK S (rstar S) = S.q := by
  have hr : rstar S < S.mult := rstar_lt_mult S
  have hw := aperyW_eq_residue_add_mul_kunzK hr
  have hF := frob_eq_pred_q_mul_add_rstar S
  have hwr := aperyW_rstar S
  rw [hwr, hF] at hw
  have hqm' : (S.q - 1) * S.mult + S.mult = S.mult * S.q := by
    rw [← q_mul_eq_pred_add S S.q_pos, Nat.mul_comm]
  have hw' : rstar S + S.mult * S.q =
      rstar S + S.mult * kunzK S (rstar S) := by
    calc rstar S + S.mult * S.q
        = (S.q - 1) * S.mult + rstar S + S.mult := by
            rw [show S.mult * S.q = (S.q - 1) * S.mult + S.mult by
              rw [← hqm']]
            omega
      _ = rstar S + S.mult * kunzK S (rstar S) := hw
  have hcancel : S.mult * S.q = S.mult * kunzK S (rstar S) :=
    Nat.add_left_cancel hw'
  exact (Nat.eq_of_mul_eq_mul_left S.mult_pos hcancel).symm

lemma deficit_rstar (S : NS) : deficit S (rstar S) = 0 := by
  unfold deficit
  have hb : bcoef S (rstar S) = S.q := by simp [bcoef]
  rw [hb, kunzK_rstar S, Nat.sub_self]

/-! ## The cardinality identity `|L| = q + ∑ d_r` -/

lemma div_eq_of_eq_mul_add {A m s num : ℕ} (hm : 0 < m) (hs : s < m)
    (h : num = A * m + s) : num / m = A := by
  rw [h, Nat.mul_comm A m, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, Nat.add_zero]

/-- Local copy of the Apéry table membership criterion (from Basic/Paper28Foundation). -/
lemma mem_iff_aperyW_le {S : NS} {r : ℕ} (hr : r < S.mult) {x : ℕ}
    (hmod : x % S.mult = r) : x ∈ S ↔ aperyW S r ≤ x := by
  have h := S.aperyRep_le_iff_mem ⟨r, hr⟩ hmod
  rw [aperyW_of_lt hr]
  exact h

/-- Local copy of the Apéry-summand lemma (Paper 9 `lem:apersum`). -/
lemma sparse_isApery_of_add_left {S : NS} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hAp : S.IsApery (a + b)) : S.IsApery a := by
  refine ⟨ha, ?_⟩
  by_cases hlt : a < S.mult
  · exact Or.inl hlt
  · refine Or.inr ?_
    intro hsub
    rcases hAp.2 with hsumlt | hnot
    · omega
    · apply hnot
      have heq : a + b - S.mult = (a - S.mult) + b := by omega
      rw [heq]
      exact S.add_mem hsub hb

lemma sparse_apersum_exists {S : NS} {x : ℕ}
    (hx : x ∈ S.apery) (hxD : x ∈ Paper7.Dset S) :
    ∃ a b : ℕ, a ∈ S.apery ∧ b ∈ S.apery ∧ 0 < a ∧ 0 < b ∧ x = a + b := by
  rcases hxD with ⟨a, b, ha, hb, ha0, hb0, rfl⟩
  have hAp : S.IsApery (a + b) := (S.mem_apery).1 hx
  have hleft := sparse_isApery_of_add_left ha hb hAp
  have hright : S.IsApery b := by
    have hcomm : S.IsApery (b + a) := by rwa [Nat.add_comm]
    exact sparse_isApery_of_add_left hb ha hcomm
  exact ⟨a, b, (S.mem_apery).2 hleft, (S.mem_apery).2 hright, ha0, hb0, rfl⟩

/-- Count of `L`-elements in one residue class, via the Apéry table `w`. -/
lemma L_count_residue_aperyW (S : NS) {r : ℕ} (hr : r < S.mult) :
    (S.L.filter (fun x => x % S.mult = r)).card =
      (S.conductor + S.mult - 1 - aperyW S r) / S.mult := by
  classical
  let w := fun x => aperyW S x
  let K := (S.conductor + S.mult - 1 - w r) / S.mult
  have hbij : (Finset.range K).card = (S.L.filter (fun x => x % S.mult = r)).card := by
    refine Finset.card_bij (fun k _ => w r + k * S.mult) ?_ ?_ ?_
    · intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hwr_le : w r ≤ S.conductor + S.mult - 1 := by
        have hmax := aperyW_le_frob_add_mult (S := S) (r := r) hr
        have hc : S.conductor + S.mult - 1 = S.frob + S.mult :=
          S.conductor_add_mult_sub_one
        rw [hc]
        exact hmax
      have hKm : (k + 1) * S.mult ≤ S.conductor + S.mult - 1 - w r := by
        have hk1 : k + 1 ≤ K := by omega
        have h := Nat.mul_le_mul_right S.mult hk1
        have hdiv := Nat.div_add_mod (S.conductor + S.mult - 1 - w r) S.mult
        have hKmul : S.mult * K ≤ S.conductor + S.mult - 1 - w r := by
          rw [← hdiv]
          exact Nat.le_add_right _ _
        exact le_trans h (by simpa [Nat.mul_comm] using hKmul)
      have hlt : w r + k * S.mult < S.conductor := by
        have h1 : w r + (k + 1) * S.mult ≤ S.conductor + S.mult - 1 := by
          have := Nat.add_le_add_left hKm (w r)
          omega
        have h2 : w r + (k + 1) * S.mult = w r + k * S.mult + S.mult := by
          rw [Nat.succ_mul, Nat.add_assoc]
        omega
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [S.mem_L]
        refine ⟨?_, hlt⟩
        exact S.add_mem (aperyW_mem hr) (S.mul_mult_mem k)
      · have hmodwr : w r % S.mult = r := aperyW_mod hr
        calc (w r + k * S.mult) % S.mult
            = (w r % S.mult + (k * S.mult) % S.mult) % S.mult := Nat.add_mod _ _ _
          _ = (r + 0) % S.mult := by rw [Nat.mul_mod_left, hmodwr]
          _ = r % S.mult := by rw [Nat.add_zero]
          _ = r := Nat.mod_eq_of_lt hr
    · intro a ha b hb hab
      have hmul : a * S.mult = b * S.mult := by omega
      exact Nat.eq_of_mul_eq_mul_right S.mult_pos hmul
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hxr⟩
      have hxS : x ∈ S := (S.mem_L).1 hxL |>.1
      have hxc : x < S.conductor := (S.mem_L).1 hxL |>.2
      have hmod : x % S.mult = r := hxr
      have hwr_le : w r ≤ x := by
        have h := (mem_iff_aperyW_le hr hmod).1 hxS
        exact h
      have hdvd : S.mult ∣ x - w r := by
        have hmodEq : w r ≡ x [MOD S.mult] := by
          unfold Nat.ModEq
          rw [aperyW_mod hr, hmod]
        exact (Nat.modEq_iff_dvd' hwr_le).1 hmodEq
      set k := (x - w r) / S.mult
      have hk_eq : w r + k * S.mult = x := by
        have hsub : x - w r = k * S.mult := by
          dsimp [k]
          exact (Nat.div_mul_cancel hdvd).symm
        omega
      have hkK : k < K := by
        have hlt2 : w r + k * S.mult + S.mult ≤ S.conductor + S.mult - 1 := by
          omega
        have hwrm : w r + (k + 1) * S.mult ≤ S.conductor + S.mult - 1 := by
          simpa [Nat.succ_mul, Nat.add_assoc] using hlt2
        have hwrm' : (k + 1) * S.mult ≤ S.conductor + S.mult - 1 - w r := by
          exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hwrm)
        have hk1 : k + 1 ≤ K := (Nat.le_div_iff_mul_le S.mult_pos).2 hwrm'
        omega
      refine ⟨k, Finset.mem_range.mpr hkK, ?_⟩
      exact hk_eq
  simpa [K, w] using hbij.symm

lemma L_count_residue_eq_deficit {S : NS} {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    (S.L.filter (fun x => x % S.mult = r)).card = deficit S r := by
  rw [L_count_residue_aperyW S hrm]
  have hm := S.mult_pos
  have hcm := conductor_add_mult_sub_one_eq S
  have hw := aperyW_eq_residue_add_mul_kunzK hrm
  have hleW : aperyW S r ≤ S.conductor + S.mult - 1 := by
    have := S.apery_le_frob_add_mult (aperyW_apery hrm)
    have hc : S.conductor + S.mult - 1 = S.frob + S.mult :=
      S.conductor_add_mult_sub_one
    omega
  have hk_le := kunzK_le_bcoef hr1 hrm
  by_cases hcase : r ≤ rstar S
  · have hb : bcoef S r = S.q := by simp [bcoef, hcase]
    have hle_r : r + S.rho ≤ S.mult - 1 := (le_rstar_iff hrm).1 hcase
    set s := S.mult - 1 - S.rho - r with hsdef
    have hslt : s < S.mult := by omega
    have hs_eq : S.mult - 1 - S.rho = r + s := by omega
    have hkq : kunzK S r ≤ S.q := by rw [← hb]; exact hk_le
    have hnum : S.conductor + S.mult - 1 - aperyW S r =
        (S.q - kunzK S r) * S.mult + s := by
      have hsubm : (S.q - kunzK S r) * S.mult =
          S.q * S.mult - kunzK S r * S.mult := Nat.sub_mul _ _ _
      have hmul_le : kunzK S r * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult hkq
      rw [hw, hcm, hs_eq, hsubm, Nat.mul_comm S.mult (kunzK S r)]
      omega
    have hdiv := div_eq_of_eq_mul_add hm hslt hnum
    rw [hdiv]
    unfold deficit
    rw [hb]
  · have hgt : rstar S < r := Nat.lt_of_not_ge hcase
    have hb : bcoef S r = S.q - 1 := by
      unfold bcoef
      simp [hcase]
    have hge_r : S.mult - S.rho ≤ r := (rstar_lt_iff hrm).1 hgt
    have hle_r' : r + S.rho ≤ 2 * S.mult - 1 := by
      have hrho := rho_le_mult_sub_two S
      have hltm := hrm
      omega
    have hkq : kunzK S r ≤ S.q - 1 := by rw [← hb]; exact hk_le
    set s := 2 * S.mult - 1 - S.rho - r with hsdef
    have hslt : s < S.mult := by
      rw [hsdef]
      omega
    have hrs : r + s = 2 * S.mult - 1 - S.rho := by
      rw [hsdef]
      omega
    have hnum : S.conductor + S.mult - 1 - aperyW S r =
        (S.q - 1 - kunzK S r) * S.mult + s := by
      have hq1 : 1 ≤ S.q := S.q_pos
      have hw' : aperyW S r = r + kunzK S r * S.mult := by
        rw [hw, Nat.mul_comm S.mult]
      have h1 : (S.q - 1 - kunzK S r) * S.mult + kunzK S r * S.mult =
          (S.q - 1) * S.mult := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkq]
      have h2 : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
        conv_rhs => rw [← Nat.sub_add_cancel hq1]
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : S.mult + (S.mult - 1 - S.rho) = 2 * S.mult - 1 - S.rho := by
        have hrho := S.rho_lt_mult
        omega
      have hR : S.q * S.mult + (S.mult - 1 - S.rho) =
          (S.q - 1) * S.mult + (r + s) := by
        rw [← h2, Nat.add_assoc, h3, ← hrs]
      have hmain : aperyW S r + ((S.q - 1 - kunzK S r) * S.mult + s) =
          S.conductor + S.mult - 1 := by
        rw [hw', hcm, hR]
        calc r + kunzK S r * S.mult + ((S.q - 1 - kunzK S r) * S.mult + s)
            = (r + s) + ((S.q - 1 - kunzK S r) * S.mult + kunzK S r * S.mult) := by
                ac_rfl
          _ = (r + s) + (S.q - 1) * S.mult := by rw [h1]
          _ = (S.q - 1) * S.mult + (r + s) := by rw [Nat.add_comm]
      rw [← hmain]
      omega
    have hdiv := div_eq_of_eq_mul_add hm hslt hnum
    rw [hdiv]
    unfold deficit
    rw [hb]

lemma L_card_eq_sum_residue_filters (S : NS) :
    S.L.card = ∑ r ∈ Finset.range S.mult,
      (S.L.filter (fun x => x % S.mult = r)).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := S.L) (t := Finset.range S.mult) (f := fun x => x % S.mult)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x S.mult_pos))
  simpa using h

lemma L_card_eq_q_add_sum_deficit (S : NS) :
    S.L.card = S.q + ∑ r ∈ Finset.Icc 1 (S.mult - 1), deficit S r := by
  rw [L_card_eq_sum_residue_filters S]
  have hsplit : Finset.range S.mult = insert 0 (Finset.Icc 1 (S.mult - 1)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have hm := S.mult_pos
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (S.mult - 1) := by simp
  rw [hsplit, Finset.sum_insert h0not]
  have hterm0 : (S.L.filter (fun x => x % S.mult = 0)).card = S.q := by
    rw [show (S.L.filter (fun x => x % S.mult = 0)).card =
        (S.L.filter (fun x => x % S.mult = 0)).card from rfl,
      L_count_residue_aperyW S S.mult_pos]
    have hw0 := aperyW_zero S
    rw [hw0, Nat.sub_zero, conductor_add_mult_sub_one_eq S]
    have hm := S.mult_pos
    have hrho := rho_le_mult_sub_two S
    have hlt : S.mult - 1 - S.rho < S.mult := by omega
    rw [Nat.mul_comm S.q S.mult, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [hterm0]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  have hrm : r < S.mult := by omega
  exact L_count_residue_eq_deficit hr.1 hrm

lemma sparseDelta_eq_sum_deficit (S : NS) :
    sparseDelta S = ∑ r ∈ Finset.Icc 1 (S.mult - 1), deficit S r := by
  unfold sparseDelta
  have hL := L_card_eq_q_add_sum_deficit S
  omega

lemma q_le_L_card (S : NS) : S.q ≤ S.L.card := by
  have hL := L_card_eq_q_add_sum_deficit S
  omega

end Paper9
end NumericalSemigroup

import NumericalSemigroup.Paper13Core
import NumericalSemigroup.Paper11Restriction
import NumericalSemigroup.Paper7Truncation

/-!
# Paper 20 (`wilf-completion-frontier`, v11): core notation and Section 3

This module sets up the notation of
`papers/wilf-completion-frontier.tex` (v11) on the project `NS` API and proves
the Section 3 deficit identity, the admissibility simplification
(`lem:feasible`), and the sharper positive-target bound (`lem:sharper`).

The deficit coordinates `aperyW`, `kunzK`, `rstar`, `bcoef`, `deltaBit`,
`deficit`, `sparseDelta` and `semigroupDeficitPartition` are the Paper 9 API;
their Paper 20 aliases are introduced below.  No new axioms or `sorry` occur.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## Notation aliases of Section 2--3 -/

/-- The Apéry table entry `w_r` in residue `r mod m`. -/
abbrev aperyW (S : NS) (r : ℕ) : ℕ := Paper9.aperyW S r

/-- The Kunz coordinate `k_r = (w_r-r)/m`. -/
abbrev kunzK (S : NS) (r : ℕ) : ℕ := Paper9.kunzK S r

/-- The residue threshold `r* = m-1-ρ`. -/
abbrev rstar (S : NS) : ℕ := Paper9.rstar S

/-- The upper Kunz bound `b_r = q` for `r ≤ r*`, `q-1` otherwise. -/
abbrev bcoef (S : NS) (r : ℕ) : ℕ := Paper9.bcoef S r

/-- The order bit `δ_r`. -/
abbrev deltaBit (S : NS) (r : ℕ) : ℕ := Paper9.deltaBit S r

/-- The deficit `d_r = b_r - k_r` of Section 3. -/
abbrev deficit (S : NS) (r : ℕ) : ℕ := Paper9.deficit S r

/-- `Δ = |L| - q`. -/
abbrev Delta (S : NS) : ℕ := Paper9.sparseDelta S

/-- The positive-deficit residue count `h = |{r : d_r > 0}|`. -/
def h (S : NS) : ℕ := (Paper9.positiveDeficitResidues S).card

/-- `z = m - 1 - h = p_q + α_q`. -/
def z (S : NS) : ℕ := S.mult - 1 - h S

/-- `n = |P ∩ L|`, the number of left primitives. -/
abbrev n (S : NS) : ℕ := S.Pleft.card

/-- `e = |P|`, the embedding dimension. -/
abbrev e (S : NS) : ℕ := S.embeddingDim

/-- `H = ∑_{i=0}^{q-1} α_i`. -/
abbrev H (S : NS) : ℕ := Paper7.H S

/-- `D = m - e = s`, the number of decomposable nonzero Apéry elements. -/
abbrev D (S : NS) : ℕ := Paper9.sparseDecomposableCard S

/-- The deficit partition `λ = (d_r : d_r > 0)`. -/
abbrev lam (S : NS) : List ℕ := Paper9.semigroupDeficitPartition S

/-- `P_pos(λ)`, the number of source-pair occurrences admissible to a positive
target part of `λ`. -/
abbrev Ppos (q : ℕ) (l : List ℕ) : ℕ := Paper9.Ppos q l

/-- `P_any(λ)`, the number of source-pair occurrences admissible to a positive
target part or to the zero target. -/
abbrev Pany (q : ℕ) (l : List ℕ) : ℕ := Paper9.Pany q l

/-- `B_3(q, Δ, m)`, the least uniform upper bound for
`min(P_any, P_pos + m - 1 - h)`. -/
abbrev B3 (q Δ m : ℕ) : ℕ := Paper13.B3Value q Δ m

/-- The value-level admissibility predicate of Section 3: there are bits
`δ_a,δ_b,δ_c,ε ∈ {0,1}` satisfying `(defeq)` and the order constraints.  It is
the Paper 9 predicate with the occurrence flag set to a non-diagonal pair; the
diagonal flag is irrelevant at the value level. -/
def Admissible (q a b c : ℕ) : Prop :=
  Paper9.SparseAdmissible q a b c false

/-! ## Section 3 identities -/

/-- `Δ` is the sum of all nonzero residue deficits. -/
theorem Delta_eq_sum_deficit (S : NS) :
    Delta S = ∑ r ∈ Finset.Icc 1 (S.mult - 1), deficit S r :=
  Paper9.sparseDelta_eq_sum_deficit S

/-- The list `λ` has sum `Δ`. -/
theorem lam_sum (S : NS) (hq : 2 ≤ S.q) : (lam S).sum = Delta S :=
  (Paper9.semigroupDeficitPartition_isDeficitPartition S hq).1

/-- The list `λ` has length `h` and all its parts lie in `[1, q-1]`. -/
theorem lam_length (S : NS) : (lam S).length = h S := by
  unfold lam h Paper9.semigroupDeficitPartition
  rw [List.length_map, Paper9.positiveDeficitList_length]

/-- Every part of `λ` is positive and at most `q-1`. -/
theorem lam_parts (S : NS) (hq : 2 ≤ S.q) :
    ∀ a ∈ lam S, 0 < a ∧ a ≤ S.q - 1 :=
  (Paper9.semigroupDeficitPartition_isDeficitPartition S hq).2

/-- `H = h + 1`. -/
theorem H_eq_h_add_one (S : NS) : H S = h S + 1 :=
  Paper11.H_eq_one_add_positiveDeficitResidues_card S

/-- `h = m-1-p_q-α_q` and `z = p_q+α_q`. -/
theorem h_eq_and_z_eq (S : NS) (hq : 2 ≤ S.q) :
    h S = S.mult - 1 - S.p S.q - S.alpha S.q ∧
      z S = S.p S.q + S.alpha S.q := by
  have hh := Paper11.restriction_h_identities S hq
  dsimp only at hh
  have hh1 : h S = S.mult - 1 - S.p S.q - S.alpha S.q := hh.1
  have hm := (Paper7.lem_rewrite S hq).1
  have hH := H_eq_h_add_one S
  have hle : S.p S.q + S.alpha S.q ≤ S.mult - 1 := by omega
  refine ⟨hh1, ?_⟩
  unfold z
  rw [hh1]
  omega

/-- The Paper 7 rewriting identities in Paper 20 notation:
`m = H + α_q + p_q` and `e = n + p_q`. -/
theorem mult_and_embedding_rewrite (S : NS) (hq : 2 ≤ S.q) :
    S.mult = H S + S.alpha S.q + S.p S.q ∧
      S.embeddingDim = n S + S.p S.q := by
  have h := Paper7.lem_rewrite S hq
  exact ⟨h.1, h.2.2.2⟩

/-- `D = m - e` (as natural numbers). -/
theorem D_eq_mult_sub_e (S : NS) : D S = S.mult - S.embeddingDim := by
  have h := Paper9.mult_eq_embeddingDim_add_sparseDecomposableCard S
  unfold D
  omega

/-- `p_q + n + D = m`. -/
theorem p_q_add_n_add_D (S : NS) : S.p S.q + n S + D S = S.mult := by
  have he : S.embeddingDim = n S + S.p S.q := S.embeddingDim_eq_Pleft_add_pq
  have hm := Paper9.mult_eq_embeddingDim_add_sparseDecomposableCard S
  calc
    S.p S.q + n S + D S = (n S + S.p S.q) + D S := by omega
    _ = S.embeddingDim + Paper9.sparseDecomposableCard S := by
      rw [← he]
    _ = S.mult := hm.symm

/-- The deficit form `(eq:deficitW)` of the Wilf number. -/
theorem W_eq_deficit_formula (S : NS) :
    S.W = (S.mult : ℤ) * (Delta S : ℤ) + (S.rho : ℤ) -
      (D S : ℤ) * ((S.q : ℤ) + (Delta S : ℤ)) :=
  Paper9.W_eq_sparse_deficit S

/-- The completion identity `q W = |L| W_0 - (|L|-q)(n|L|-c)`. -/
theorem q_mul_W_eq (S : NS) :
    (S.q : ℤ) * S.W = (S.L.card : ℤ) * S.W0 -
      ((S.L.card : ℤ) - (S.q : ℤ)) *
        ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) :=
  (Paper7.lem_rewriteW S).2.2

/-- `D ≤ P_any(λ)`. -/
theorem D_le_Pany (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ Pany S.q (lam S) :=
  Paper9.sparseDecomposableCard_le_Pany S hq

/-- `D ≤ P_pos(λ) + z`. -/
theorem D_le_Ppos_add_z (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ Ppos S.q (lam S) + z S := by
  have hmin := Paper9.lem_B3_semigroup S hq
  have hlen : (lam S).length = h S := lam_length S
  have hz : z S = S.mult - 1 - (lam S).length := by
    unfold z
    rw [hlen]
  have hle : D S ≤ Ppos S.q (lam S) +
      (S.mult - 1 - (Paper9.semigroupDeficitPartition S).length) :=
    le_trans hmin (min_le_right _ _)
  simpa [lam, hz] using hle

/-- `D ≤ B_3(q, Δ, m)` and the resulting Wilf lower estimate. -/
theorem D_le_B3_and_W_lower (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ B3 S.q (Delta S) S.mult ∧
      S.W ≥ (S.mult : ℤ) * (Delta S : ℤ) -
        (B3 S.q (Delta S) S.mult : ℤ) * ((S.q : ℤ) + (Delta S : ℤ)) :=
  Paper9.lem_B3 S hq (Paper13.B3Le_B3Value S.q (Delta S) S.mult)

/-- `p_q ≥ m - n - B_3(q,Δ,m)` (paper `eq:pqbound`). -/
theorem p_q_ge_m_sub_n_sub_B3 (S : NS) (hq : 2 ≤ S.q) :
    S.mult - n S - B3 S.q (Delta S) S.mult ≤ S.p S.q := by
  have hD := (D_le_B3_and_W_lower S hq).1
  have hsum := p_q_add_n_add_D S
  omega

/-! ## Lemma `lem:feasible`: simplifying admissibility -/

/-- Boolean bit of `Paper9.bit` is `0` or `1`. -/
private lemma bit_zero_or_one (x : Bool) : Paper9.bit x = 0 ∨ Paper9.bit x = 1 := by
  cases x <;> simp [Paper9.bit]

/-- `x = true` iff its bit is `1`. -/
private lemma eq_true_iff_bit (x : Bool) : x = true ↔ Paper9.bit x = 1 := by
  cases x <;> simp [Paper9.bit]

/-- **Lemma `lem:feasible`.**  For `a,b,c ∈ [0,q-1]` (with `c = 0` denoting a
zero-deficit target), admissibility is equivalent to
`c ∈ {s_0-1, s_0, s_0+1}` with `s_0 = a+b-q`; moreover `c = s_0+1` forces
`a,b ≤ q-2`. -/
theorem lem_feasible {q a b c : ℕ} (hq : 2 ≤ q) (ha : a ≤ q - 1) (hb : b ≤ q - 1)
    (hc : c ≤ q - 1) :
    Admissible q a b c ↔
      ((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) - 1 ∨
        (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) ∨
        (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) ∧
      (((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) →
        a ≤ q - 2 ∧ b ≤ q - 2) := by
  unfold Admissible Paper9.SparseAdmissible
  constructor
  · rintro ⟨da, db, dc, eps, hEq, hAq, hBq, hCq, hI1, hI2, _⟩
    -- Bits are `0` or `1`, and the order constraints act on them.
    have hda := bit_zero_or_one da
    have hdb := bit_zero_or_one db
    have hdc := bit_zero_or_one dc
    have heps := bit_zero_or_one eps
    have hI1' : Paper9.bit eps = 0 → 1 ≤ Paper9.bit da + Paper9.bit db →
        Paper9.bit dc = 1 := hI1
    have hI2' : Paper9.bit eps = 1 →
        ¬ (Paper9.bit da = 1 ∧ Paper9.bit db = 1) → Paper9.bit dc = 0 := by
      intro he hnot
      exact hI2 he (by
        intro hboth
        exact hnot ⟨(eq_true_iff_bit da).mp hboth.1,
          (eq_true_iff_bit db).mp hboth.2⟩)
    -- The finite arithmetic lemma on the four bits.
    have hcases : ∀ (x y z w : ℕ), x ≤ 1 → y ≤ 1 → z ≤ 1 → w ≤ 1 →
        (w = 0 → 1 ≤ x + y → z = 1) →
        (w = 1 → ¬ (x = 1 ∧ y = 1) → z = 0) →
        (a : ℤ) + (b : ℤ) - (c : ℤ) = (q : ℤ) + w + z - x - y →
        ((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) - 1 ∨
          (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) ∨
          (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) ∧
        (((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) →
          x = 1 ∧ y = 1) := by
      intro x y z w hx hy hz hw hi1 hi2 heq
      have hx' : x = 0 ∨ x = 1 := by omega
      have hy' : y = 0 ∨ y = 1 := by omega
      have hz' : z = 0 ∨ z = 1 := by omega
      have hw' : w = 0 ∨ w = 1 := by omega
      have hmain : ((a : ℤ) + (b : ℤ) - (c : ℤ) =
          (q : ℤ) + w + z - x - y) →
          ((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) - 1 ∨
            (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) ∨
            (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) := by
        intro heq'
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
          rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl
        all_goals try norm_num at hi1
        all_goals try norm_num at hi2
        all_goals try norm_num at heq'
        all_goals norm_num
        all_goals omega
      have himp : (((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) →
          x = 1 ∧ y = 1) := by
        intro hcEq
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
          rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl
        all_goals try norm_num at hi1
        all_goals try norm_num at hi2
        all_goals try norm_num at heq
        all_goals try norm_num at hcEq
        all_goals norm_num
        all_goals omega
      exact ⟨hmain heq, himp⟩
    have hxle : Paper9.bit da ≤ 1 := by omega
    have hyle : Paper9.bit db ≤ 1 := by omega
    have hzle : Paper9.bit dc ≤ 1 := by omega
    have hwle : Paper9.bit eps ≤ 1 := by omega
    obtain ⟨hmain, himp⟩ := hcases (Paper9.bit da) (Paper9.bit db)
      (Paper9.bit dc) (Paper9.bit eps) hxle hyle hzle hwle
      hI1' hI2' (by exact_mod_cast hEq)
    refine ⟨hmain, ?_⟩
    intro hcEq
    obtain ⟨hx1, hy1⟩ := himp hcEq
    have hane : a ≠ q - 1 := by
      intro h
      have hd0 : Paper9.bit da = 0 := by
        rw [hAq h]
        simp [Paper9.bit]
      omega
    have hbne : b ≠ q - 1 := by
      intro h
      have hd0 : Paper9.bit db = 0 := by
        rw [hBq h]
        simp [Paper9.bit]
      omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨hcset, himp⟩
    rcases hcset with h1 | h0 | hp1
    · -- `c = s0 - 1`: `da=db=dc=false`, `eps=true`.
      refine ⟨false, false, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [Paper9.bit]
      all_goals first | omega | (intro h; omega)
    · -- `c = s0`: all bits false.
      refine ⟨false, false, false, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [Paper9.bit]
      all_goals first | omega | (intro h; omega)
    · -- `c = s0 + 1`: if `a,b ≤ q-2`, take `da=db=dc=true`, `eps=false`.
      obtain ⟨ha2, hb2⟩ := himp hp1
      refine ⟨true, true, true, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [Paper9.bit]
      all_goals first | omega | (intro h; omega)


/-! ## Lemma `lem:sharper`: the positive-target bound -/

/-- A zero-deficit Apéry element lies strictly below `c + m`. -/
lemma aperyW_lt_conductor_add_mult_of_deficit_zero {S : NS} {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < S.mult) (hd : Paper9.deficit S r = 0) :
    Paper9.aperyW S r < S.conductor + S.mult := by
  -- `deficit = 0` forces `k_r = b_r`.
  have hk_le : Paper9.kunzK S r ≤ Paper9.bcoef S r :=
    Paper9.kunzK_le_bcoef hr1 hrm
  have hd' : Paper9.bcoef S r - Paper9.kunzK S r = 0 := by
    simpa [Paper9.deficit] using hd
  have hkb : Paper9.kunzK S r = Paper9.bcoef S r :=
    le_antisymm hk_le (Nat.le_of_sub_eq_zero hd')
  have hw := Paper9.aperyW_eq_residue_add_mul_kunzK hrm
  have hwZ : (Paper9.aperyW S r : ℤ) =
      (r : ℤ) + (S.mult : ℤ) * (Paper9.kunzK S r : ℤ) := by
    exact_mod_cast hw
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  have hkbZ : (Paper9.kunzK S r : ℤ) = (Paper9.bcoef S r : ℤ) := by
    exact_mod_cast hkb
  have hρZ : (S.rho : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.rho_lt_mult
  have hmZ : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  have hq1 : 1 ≤ S.q := S.q_pos
  have goalZ : (Paper9.aperyW S r : ℤ) <
      (S.conductor : ℤ) + (S.mult : ℤ) := by
    by_cases hle : r ≤ Paper9.rstar S
    · have hb : Paper9.bcoef S r = S.q := by
        unfold Paper9.bcoef
        rw [if_pos hle]
      have hbz : (Paper9.bcoef S r : ℤ) = (S.q : ℤ) := by exact_mod_cast hb
      have hle' : r + S.rho ≤ S.mult - 1 :=
        (Paper9.le_rstar_iff hrm).mp hle
      have hleZ : (r : ℤ) + (S.rho : ℤ) ≤ (S.mult : ℤ) - 1 := by
        have hcast : ((r + S.rho : ℕ) : ℤ) ≤ ((S.mult - 1 : ℕ) : ℤ) := by
          exact_mod_cast hle'
        have hm1 : ((S.mult - 1 : ℕ) : ℤ) = (S.mult : ℤ) - 1 := by
          have hm1n : 1 ≤ S.mult := by omega
          rw [Nat.cast_sub hm1n, Nat.cast_one]
        push_cast at hcast
        omega
      nlinarith [hwZ, hcZ, hkbZ, hbz, hleZ, hρZ, hmZ]
    · have hgt : Paper9.rstar S < r := Nat.lt_of_not_ge hle
      have hb : Paper9.bcoef S r = S.q - 1 := by
        unfold Paper9.bcoef
        rw [if_neg hle]
      have hbz : (Paper9.bcoef S r : ℤ) = (S.q : ℤ) - 1 := by
        rw [hb]
        rw [Nat.cast_sub hq1, Nat.cast_one]
      have hrZ : (r : ℤ) ≤ (S.mult : ℤ) - 1 := by
        have hcast : (r : ℤ) ≤ ((S.mult - 1 : ℕ) : ℤ) := by
          exact_mod_cast (show r ≤ S.mult - 1 by omega)
        have hm1 : ((S.mult - 1 : ℕ) : ℤ) = (S.mult : ℤ) - 1 := by
          have hm1n : 1 ≤ S.mult := by omega
          rw [Nat.cast_sub hm1n, Nat.cast_one]
        omega
      have hρleZ : (S.rho : ℤ) ≤ (S.mult : ℤ) - 1 := by
        have hcast : (S.rho : ℤ) < (S.mult : ℤ) := hρZ
        omega
      nlinarith [hwZ, hcZ, hkbZ, hbz, hrZ, hρZ, hρleZ, hmZ]
  exact_mod_cast goalZ

/-- Zero-deficit decomposable residues inject into `X_q \ P`; hence their
number is at most `α_q`. -/
lemma zero_deficit_decomposable_card_le_alpha_q (S : NS) (hq : 2 ≤ S.q) :
    ((Paper9.decomposableResidues S).filter (fun r => deficit S r = 0)).card ≤
      S.alpha S.q := by
  classical
  rw [Paper7.alpha_q_eq_XqMinusP_card S]
  apply Finset.card_le_card_of_injOn (fun r => aperyW S r)
  · intro r hr
    obtain ⟨hrdec, hd0⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrm, hDset⟩ := Paper9.mem_decomposableResidues.mp hrdec
    have hap : aperyW S r ∈ S.apery := Paper9.aperyW_apery hrm
    have hge : S.conductor ≤ aperyW S r :=
      Paper9.aperyW_ge_conductor_of_deficit_zero hr1 hrm hd0
    have hlt : aperyW S r < S.conductor + S.mult :=
      aperyW_lt_conductor_add_mult_of_deficit_zero hr1 hrm hd0
    have hlev : S.inLevel S.q (aperyW S r) :=
      (S.inLevel_q_iff).2 ⟨hge, hlt⟩
    have hX : aperyW S r ∈ S.Xlevel S.q :=
      (S.mem_Xlevel).2 ⟨hap, hlev⟩
    exact (Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset).2 ⟨hX, hDset⟩
  · intro r hr t ht heq
    obtain ⟨hrdec, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨htdec, _⟩ := Finset.mem_filter.mp ht
    have hrm : r < S.mult := (Paper9.mem_decomposableResidues.mp hrdec).2.1
    have htm : t < S.mult := (Paper9.mem_decomposableResidues.mp htdec).2.1
    have hmod := congrArg (fun x => x % S.mult) heq
    rw [Paper9.aperyW_mod hrm, Paper9.aperyW_mod htm] at hmod
    exact hmod

/-- **Lemma `lem:sharper`**: `D ≤ P_pos + α_q`. -/
theorem D_le_Ppos_add_alpha_q (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ Ppos S.q (lam S) + S.alpha S.q := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Paper9.decomposableResidues S) (p := fun r => 0 < deficit S r)
  have hnot : (Paper9.decomposableResidues S).filter
      (fun r => ¬ 0 < deficit S r) =
      (Paper9.decomposableResidues S).filter (fun r => deficit S r = 0) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hz⟩
      exact ⟨hr, by omega⟩
    · rintro ⟨hr, hz⟩
      exact ⟨hr, by omega⟩
  rw [hnot] at hsplit
  have hpos : ((Paper9.decomposableResidues S).filter
      (fun r => 0 < deficit S r)).card ≤ Ppos S.q (lam S) :=
    Paper9.positive_decomposable_card_le_Ppos S hq
  have hzero : ((Paper9.decomposableResidues S).filter
      (fun r => deficit S r = 0)).card ≤ S.alpha S.q :=
    zero_deficit_decomposable_card_le_alpha_q S hq
  unfold D Paper9.sparseDecomposableCard
  rw [← hsplit]
  omega

/-- Equivalent form of `lem:sharper`: `P_pos ≥ h - n + 1`. -/
theorem Ppos_ge_h_sub_n_add_one (S : NS) (hq : 2 ≤ S.q) :
    h S + 1 - n S ≤ Ppos S.q (lam S) := by
  have hD := D_le_Ppos_add_alpha_q S hq
  have hpadd := p_q_add_n_add_D S
  have hm := (Paper7.lem_rewrite S hq).1
  have he := (Paper7.lem_rewrite S hq).2.2.2
  have hH := H_eq_h_add_one S
  have hnle : n S ≤ h S + 1 := by
    calc n S ≤ H S := Paper7.H_ge_n S hq
      _ = h S + 1 := H_eq_h_add_one S
  have hn1 : 1 ≤ n S := Paper7.one_le_Pleft_card S hq
  have hDeq : D S = (h S + 1 - n S) + S.alpha S.q := by
    -- `p_q + n + D = m = H + α_q + p_q` and `H = h+1`.
    have hp1 : S.p S.q + (n S + D S) = S.mult := by
      omega
    have hm2 : S.mult = S.p S.q + (h S + 1 + S.alpha S.q) := by
      have h1 : S.mult = H S + S.alpha S.q + S.p S.q := hm
      have h2 : H S = h S + 1 := hH
      omega
    have hsum : n S + D S = h S + 1 + S.alpha S.q :=
      Nat.add_left_cancel (hp1.trans hm2)
    have hnadd : n S + (h S + 1 - n S) = h S + 1 := by omega
    have hcancel : n S + ((h S + 1 - n S) + S.alpha S.q) = n S + D S := by
      calc
        n S + ((h S + 1 - n S) + S.alpha S.q)
            = (n S + (h S + 1 - n S)) + S.alpha S.q := by rw [Nat.add_assoc]
        _ = (h S + 1) + S.alpha S.q := by rw [hnadd]
        _ = n S + D S := hsum.symm
    exact (Nat.add_left_cancel hcancel).symm
  have hD' : (h S + 1 - n S) + S.alpha S.q ≤
      Ppos S.q (lam S) + S.alpha S.q := by
    have htmp := hD
    rw [hDeq] at htmp
    exact htmp
  exact Nat.le_of_add_le_add_right hD'


/-- Per-partition `B_3(q, λ, m) = min(P_any, P_pos + m - 1 - h)`. -/
def B3lam (q : ℕ) (l : List ℕ) (m : ℕ) : ℕ :=
  min (Pany q l) (Ppos q l + (m - 1 - l.length))

/-- `D ≤ B_3(q, λ, m)` for the actual deficit partition `λ` of `S`. -/
theorem D_le_B3lam (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ B3lam S.q (lam S) S.mult := by
  have h := Paper9.lem_B3_semigroup S hq
  simpa [B3lam, D, lam] using h

/-- The resulting Wilf lower estimate with the per-partition `B_3`. -/
theorem W_lower_of_B3lam (S : NS) (hq : 2 ≤ S.q) :
    S.W ≥ (S.mult : ℤ) * (Delta S : ℤ) -
      (B3lam S.q (lam S) S.mult : ℤ) * ((S.q : ℤ) + (Delta S : ℤ)) := by
  have h := Paper9.W_lower_of_sparseDecomposableCard_le S (D_le_B3lam S hq)
  simpa [D, Delta, lam] using h

/-- `p_q ≥ m - n - B_3(q,λ,m)` in the per-partition form. -/
theorem p_q_ge_m_sub_n_sub_B3lam (S : NS) (hq : 2 ≤ S.q) :
    S.mult - n S - B3lam S.q (lam S) S.mult ≤ S.p S.q := by
  have hD := D_le_B3lam S hq
  have hsum := p_q_add_n_add_D S
  omega

end

end Paper20
end NumericalSemigroup

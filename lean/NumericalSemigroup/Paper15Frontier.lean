import NumericalSemigroup.Paper15Recalled
import NumericalSemigroup.Paper30KunzInvariants

/-!
# Paper 15: finite frontier and cell bridges

The computational inputs are stated on Kunz codes.  A code is a list of
natural numbers satisfying `IsKunzList`; no universal quantifier over
numerical semigroups occurs in a finite-check predicate.  The semantic
lemmas below identify codes with numerical semigroups in both directions.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

open Paper30Census

noncomputable section

/-- Two numerical semigroups with the same elements are equal. -/
lemma NS_ext_of_mem {S T : NS} (h : ∀ n, n ∈ S ↔ n ∈ T) : S = T := by
  cases S with
  | mk Sc Sz Sa Sf Sg =>
    cases T with
    | mk Tc Tz Ta Tf Tg =>
      have hc : Sc = Tc := by
        ext n
        exact h n
      cases hc
      rfl

/-- The Kunz code of every numerical semigroup satisfies the Kunz
inequalities.  Unlike `codeK_valid`, this has no genus bound. -/
lemma codeK_isKunzList (S : NS) : IsKunzList S.mult (codeK S) := by
  have hlen := codeK_length S
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  refine ⟨hm2, hlen, ?_, ?_, ?_⟩
  · intro i hi
    have hki : S.kunzCoord ⟨i + 1, by omega⟩ ≠ 0 := by
      have hpos : 0 < i + 1 := by omega
      exact Nat.ne_of_gt (S.kunzCoord_pos_of_pos_residue ⟨i + 1, by omega⟩ hpos)
    rw [codeK_nth S i (by omega)]
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hki)
  · intro i j hi hj hij
    have ha : i + 1 < S.mult := by omega
    have hb : j + 1 < S.mult := by omega
    have hab : i + 1 + (j + 1) < S.mult := hij
    have h := S.kunz_ineq_add_lt ha hb hab
    rw [codeK_nth S i (by omega), codeK_nth S j (by omega),
      codeK_nth S (i + j + 1) (by omega)]
    have hfin1 : (⟨i + 1 + (j + 1), hab⟩ : Fin S.mult) =
        ⟨(i + j + 1) + 1, by omega⟩ := Fin.ext (by ring)
    have hfin2 : (⟨i + 1, ha⟩ : Fin S.mult) = ⟨i + 1, by omega⟩ := Fin.ext rfl
    have hfin3 : (⟨j + 1, hb⟩ : Fin S.mult) = ⟨j + 1, by omega⟩ := Fin.ext rfl
    rw [hfin1, hfin2, hfin3] at h
    exact h
  · intro i j hi hj hij
    have ha : i + 1 < S.mult := by omega
    have hb : j + 1 < S.mult := by omega
    have hgt : S.mult < i + 1 + (j + 1) := hij
    have h := S.kunz_ineq_add_gt ha hb hgt
    dsimp only at h
    rw [codeK_nth S i (by omega), codeK_nth S j (by omega),
      codeK_nth S (i + j + 1 - S.mult) (by omega)]
    have hfin1 : (⟨i + 1 + (j + 1) - S.mult, by omega⟩ : Fin S.mult) =
        ⟨i + j + 1 - S.mult + 1, by omega⟩ := by
      apply Fin.ext
      change i + 1 + (j + 1) - S.mult = i + j + 1 - S.mult + 1
      have heq : i + 1 + (j + 1) = (i + j + 1) + 1 := by ring
      rw [heq]
      omega
    have hfin2 : (⟨i + 1, ha⟩ : Fin S.mult) = ⟨i + 1, by omega⟩ := Fin.ext rfl
    have hfin3 : (⟨j + 1, hb⟩ : Fin S.mult) = ⟨j + 1, by omega⟩ := Fin.ext rfl
    rw [hfin1, hfin2, hfin3] at h
    exact h

/-- Reconstructing a numerical semigroup from its Kunz code returns the
original semigroup. -/
lemma nsOfCode_codeK_eq (S : NS) :
    nsOfCode S.mult (codeK S) (codeK_isKunzList S) = S := by
  apply NS_ext_of_mem
  intro n
  rw [mem_nsOfCode]
  rw [Xget_eq_aperyRep S (n % S.mult) (Nat.mod_lt n S.mult_pos)]
  exact (S.mem_iff_aperyRep_le (n := n)).symm

/-- The exact arithmetic cell-exclusion claim on Kunz codes.  The Kunz
conditions, fixed depth and fixed left-part cardinality bound the finite
search; `N1toN5` is evaluated only on the canonical semigroup of the code. -/
def CodeCellFiniteCheck (Admissible : NS → Prop) (q L0 : ℕ) : Prop :=
  ∀ (m : ℕ) (k : List ℕ) (hk : IsKunzList m k),
    let S := nsOfCode m k hk
    S.q = q → S.L.card = L0 → Admissible S → False

/-- A Kunz-code cell check excludes every numerical semigroup in that cell. -/
theorem no_semigroup_of_codeCellFiniteCheck {Admissible : NS → Prop} {q L0 : ℕ}
    (hcheck : CodeCellFiniteCheck Admissible q L0) (S : NS)
    (hq : S.q = q) (hL : S.L.card = L0) (hN : Admissible S) : False := by
  have h := hcheck S.mult (codeK S) (codeK_isKunzList S)
  rw [nsOfCode_codeK_eq] at h
  exact h hq hL hN

/-- The exclusion form used by the frontier theorems. -/
def CellExcluded (Admissible : NS → Prop) (q L0 : ℕ) (S : NS) : Prop :=
  S.q = q → S.L.card = L0 → ¬ Admissible S

/-- Package the code bridge in the paper's negated form. -/
theorem cellExcluded_of_codeCellFiniteCheck {Admissible : NS → Prop} {q L0 : ℕ}
    (hcheck : CodeCellFiniteCheck Admissible q L0) (S : NS) :
    CellExcluded Admissible q L0 S := by
  intro hq hL hN
  exact no_semigroup_of_codeCellFiniteCheck hcheck S hq hL hN

/-- The depth bound available for the conductor truncation.  At `q = 4`
the truncation has depth three and the recalled bound is `0 ≤ W₀`; at
`q = 5,6,7` it is the displayed closed form `Φ_(q-1)`. -/
def truncationLowerBound (S : NS) : ℤ :=
  if S.q = 4 then 0 else Phi (S.q - 1) (nTrunc S)

/-- The search form of (N1)--(N5), with the depth-three truncation bound
used at `q = 4`.  Away from depth four this is definitionally the core
predicate after simplifying `truncationLowerBound`. -/
def SearchN1toN5At (S : NS) (hq : 4 ≤ S.q) : Prop :=
  let T := GeneralTruncation.truncNS S hq
  5 ≤ nLeft S ∧ 20 ≤ S.mult ∧ 3 * emb S < S.mult ∧ S.rho ≤ S.mult - 2 ∧
  1 ≤ S.alpha S.q ∧ 2 ≤ nTrunc S ∧
  Phi S.q (nLeft S) ≤ S.W0 ∧
  truncationLowerBound S ≤ T.W0 ∧
  Paper9.pMin S hq ≤ (S.p S.q : ℤ) ∧ (S.p S.q : ℤ) ≤ Paper9.pMax S hq ∧
  (0 : ℤ) ≤ (S.rho : ℤ) ∧
  Paper9.Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ) ∧
  (S.rho : ℤ) ≤ Paper9.Aparam S hq (S.p S.q : ℤ) - 1 ∧
  (S.rho : ℤ) ≤ (S.mult : ℤ) - 2 ∧
  (∀ s, 2 ≤ s → s ≤ S.q - 1 → S.alpha s - S.p s ≤ capNS S s) ∧
  S.alpha S.q ≤ capNS S S.q

/-- Search admissibility at some proof of depth at least four. -/
def SearchN1toN5 (S : NS) : Prop := ∃ hq : 4 ≤ S.q, SearchN1toN5At S hq

/-- Away from depth four the search predicate is exactly the core one. -/
lemma searchN1toN5At_eq_core_of_ne_four (S : NS) (hq : 4 ≤ S.q)
    (hq4 : S.q ≠ 4) : SearchN1toN5At S hq ↔ N1toN5At S hq := by
  unfold SearchN1toN5At N1toN5At truncationLowerBound
  simp only [hq4, ↓reduceIte]

/-- Finite range of Kunz-code cell checks. -/
def RangeCodeFiniteCheck (q lo hi : ℕ) : Prop :=
  ∀ L, lo ≤ L → L ≤ hi → CodeCellFiniteCheck SearchN1toN5 q L

/-- No admissible semigroup has left-part cardinality in the given closed
interval at the given depth. -/
def RangeExcluded (q lo hi : ℕ) : Prop :=
  ∀ S : NS, S.q = q → lo ≤ S.L.card → S.L.card ≤ hi → ¬ SearchN1toN5 S

/-- The semantic bridge for a range of cells. -/
theorem rangeExcluded_of_rangeCodeFiniteCheck {q lo hi : ℕ}
    (hcheck : RangeCodeFiniteCheck q lo hi) : RangeExcluded q lo hi := by
  intro S hq hlo hhi hN
  exact no_semigroup_of_codeCellFiniteCheck (hcheck S.L.card hlo hhi)
    S hq rfl hN

/-- One-cell code check in range form. -/
def CellCodeFiniteCheck (q L0 : ℕ) : Prop := RangeCodeFiniteCheck q L0 L0

/-- One-cell exclusion in range form. -/
def SingleCellExcluded (q L0 : ℕ) : Prop := RangeExcluded q L0 L0

/-- Semantic bridge for one cell. -/
theorem singleCellExcluded_of_cellCodeFiniteCheck {q L0 : ℕ}
    (hcheck : CellCodeFiniteCheck q L0) : SingleCellExcluded q L0 := by
  exact rangeExcluded_of_rangeCodeFiniteCheck hcheck

/-- Minimal-depth lower-bound statement used in the paper's corollaries. -/
def MinimalDepthLBound (q B : ℕ) : Prop :=
  ∀ S : NS, IsMinimalCounterexample S → S.q = q → B ≤ S.L.card

/-- The recalled sparse theorem supplies the initial interval below `3q`. -/
theorem minimalDepthLBound_sparse (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) {q : ℕ} (hq4 : 4 ≤ q) (hq25 : q ≤ 25) :
    MinimalDepthLBound q (3 * q) := by
  intro S hmin hq
  by_contra hlt
  have hL : S.L.card ≤ 3 * S.q - 1 := by omega
  have hW := thm_recsparse hcert hK S (by omega) (by omega) hL
  exact (not_lt_of_ge hW) hmin.1

/-- Exclude one closed interval after an established lower bound. -/
theorem minimalDepthLBound_step {q lo hi : ℕ}
    (hAdm : ∀ S : NS, IsMinimalCounterexample S → SearchN1toN5 S)
    (hbase : MinimalDepthLBound q lo) (hexcluded : RangeExcluded q lo hi) :
    MinimalDepthLBound q (hi + 1) := by
  intro S hmin hq
  by_contra hlt
  have hlo : lo ≤ S.L.card := hbase S hmin hq
  have hhi : S.L.card ≤ hi := by omega
  exact hexcluded S hq hlo hhi (hAdm S hmin)

/-- The same interval step, with admissibility required only at depth `q`. -/
theorem minimalDepthLBound_step_at {q lo hi : ℕ}
    (hAdm : ∀ S : NS, IsMinimalCounterexample S → S.q = q → SearchN1toN5 S)
    (hbase : MinimalDepthLBound q lo) (hexcluded : RangeExcluded q lo hi) :
    MinimalDepthLBound q (hi + 1) := by
  intro S hmin hq
  by_contra hlt
  have hlo : lo ≤ S.L.card := hbase S hmin hq
  have hhi : S.L.card ≤ hi := by omega
  exact hexcluded S hq hlo hhi (hAdm S hmin hq)

/-! ## Exact finite inputs for the frontier labels

Each predicate below quantifies only over Kunz codes and bounded cell
indices.  The companion report records the saved enumerators, exact rational
certificate checkers and level-freezing search verifiers for each one. -/

/-- The fifteen initial cells used from `thm:empty` in subsequent proofs. -/
def EarlyCellsFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 20 ∧ RangeCodeFiniteCheck 6 18 26

/-- Finite input for `thm:extfrontier`. -/
def ExtfrontierFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 21 26 ∧ RangeCodeFiniteCheck 6 27 30

/-- Finite input for `thm:lpfrontier`. -/
def LpfrontierFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 25 30 ∧ RangeCodeFiniteCheck 6 29 32

/-- Finite input for `thm:nextcells`. -/
def NextcellsFiniteCheck : Prop :=
  CellCodeFiniteCheck 5 31 ∧ RangeCodeFiniteCheck 6 33 34

/-- Finite input for `thm:cell635`. -/
def Cell635FiniteCheck : Prop := CellCodeFiniteCheck 6 35

/-- Finite input for `thm:frontiers36`. -/
def Frontiers36FiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 32 35 ∧ RangeCodeFiniteCheck 6 36 37

/-- Finite input for the three new cells of `thm:frontier56v13`. -/
def Frontier56v13FiniteCheck : Prop :=
  CellCodeFiniteCheck 5 36 ∧ RangeCodeFiniteCheck 6 38 39

/-- Finite input for `thm:frontierfront`. -/
def FrontierfrontFiniteCheck : Prop :=
  CellCodeFiniteCheck 4 31 ∧ CellCodeFiniteCheck 5 37 ∧
    CellCodeFiniteCheck 6 40 ∧ CellCodeFiniteCheck 7 41

/-- Finite input for `thm:frontier432`. -/
def Frontier432FiniteCheck : Prop := CellCodeFiniteCheck 4 32

/-- Finite input for `thm:frontierfront16`. -/
def Frontierfront16FiniteCheck : Prop :=
  CellCodeFiniteCheck 4 33 ∧ CellCodeFiniteCheck 6 41 ∧ CellCodeFiniteCheck 7 42

/-- Finite input for `thm:cell538`. -/
def Cell538FiniteCheck : Prop := CellCodeFiniteCheck 5 38

/-- Finite input for `thm:cell642`. -/
def Cell642FiniteCheck : Prop := CellCodeFiniteCheck 6 42

/-- The initial and new cells needed by `thm:q4frontier`. -/
def Q4frontierFiniteCheck : Prop := RangeCodeFiniteCheck 4 12 30

/-- The six new cells in the proof of `thm:q4L40`. -/
def Q4L40CellsFiniteCheck : Prop := RangeCodeFiniteCheck 4 34 39

/-- Finite input for `thm:cell440`. -/
def Cell440FiniteCheck : Prop := CellCodeFiniteCheck 4 40

/-- Finite input for `thm:cell539`. -/
def Cell539FiniteCheck : Prop := CellCodeFiniteCheck 5 39

/-- All computed cells entering `thm:boundary`; the smaller sparse ranges
are proved separately from the recalled sparse theorem.  The two direct
range predicates are the union of the checks in the preceding labels. -/
def BoundaryFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 39 ∧ RangeCodeFiniteCheck 6 18 42

/-- Restrict a cumulative finite range check to a subinterval. -/
theorem rangeCodeFiniteCheck_mono {q lo hi lo' hi' : ℕ}
    (hcheck : RangeCodeFiniteCheck q lo hi)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : RangeCodeFiniteCheck q lo' hi' := by
  intro L hlo' hhi'
  exact hcheck L (le_trans hlo hlo') (le_trans hhi' hhi)

/-! Cumulative finite inputs include precisely the earlier cells used in
each theorem's frontier deduction, in addition to its newly computed cells. -/

def ExtfrontierFullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 26 ∧ RangeCodeFiniteCheck 6 18 30

def LpfrontierFullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 30 ∧ RangeCodeFiniteCheck 6 18 32

def NextcellsFullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 31 ∧ RangeCodeFiniteCheck 6 18 34

def Cell635FullFiniteCheck : Prop := RangeCodeFiniteCheck 6 18 35

def Frontiers36FullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 35 ∧ RangeCodeFiniteCheck 6 18 37

def Frontier56v13FullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 5 15 36 ∧ RangeCodeFiniteCheck 6 18 39

def FrontierfrontFullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 4 12 31 ∧ RangeCodeFiniteCheck 5 15 37 ∧
    RangeCodeFiniteCheck 6 18 40 ∧ RangeCodeFiniteCheck 7 21 41

def Frontier432FullFiniteCheck : Prop := RangeCodeFiniteCheck 4 12 32

def Frontierfront16FullFiniteCheck : Prop :=
  RangeCodeFiniteCheck 4 12 33 ∧ RangeCodeFiniteCheck 6 18 41 ∧
    RangeCodeFiniteCheck 7 21 42

def Cell538FullFiniteCheck : Prop := RangeCodeFiniteCheck 5 15 38

def Cell642FullFiniteCheck : Prop := RangeCodeFiniteCheck 6 18 42

def Q4L40FiniteCheck : Prop := RangeCodeFiniteCheck 4 12 39

def Cell440FullFiniteCheck : Prop := RangeCodeFiniteCheck 4 12 40

def Cell539FullFiniteCheck : Prop := RangeCodeFiniteCheck 5 15 39

/-- Cell-exclusion part of `thm:extfrontier`. -/
theorem thm_extfrontier_cellExclusions (hcheck : ExtfrontierFiniteCheck) :
    RangeExcluded 5 21 26 ∧ RangeExcluded 6 27 30 :=
  ⟨rangeExcluded_of_rangeCodeFiniteCheck hcheck.1,
   rangeExcluded_of_rangeCodeFiniteCheck hcheck.2⟩

/-- Cell-exclusion part of `thm:lpfrontier`. -/
theorem thm_lpfrontier_cellExclusions (hcheck : LpfrontierFiniteCheck) :
    RangeExcluded 5 25 30 ∧ RangeExcluded 6 29 32 :=
  ⟨rangeExcluded_of_rangeCodeFiniteCheck hcheck.1,
   rangeExcluded_of_rangeCodeFiniteCheck hcheck.2⟩

/-- Cell-exclusion part of `thm:nextcells`. -/
theorem thm_nextcells_cellExclusions (hcheck : NextcellsFiniteCheck) :
    SingleCellExcluded 5 31 ∧ RangeExcluded 6 33 34 :=
  ⟨singleCellExcluded_of_cellCodeFiniteCheck hcheck.1,
   rangeExcluded_of_rangeCodeFiniteCheck hcheck.2⟩

/-- Cell-exclusion part of `thm:cell635`. -/
theorem thm_cell635_cellExclusion (hcheck : Cell635FiniteCheck) :
    SingleCellExcluded 6 35 :=
  singleCellExcluded_of_cellCodeFiniteCheck hcheck

/-- Cell-exclusion part of `thm:frontiers36`. -/
theorem thm_frontiers36_cellExclusions (hcheck : Frontiers36FiniteCheck) :
    RangeExcluded 5 32 35 ∧ RangeExcluded 6 36 37 :=
  ⟨rangeExcluded_of_rangeCodeFiniteCheck hcheck.1,
   rangeExcluded_of_rangeCodeFiniteCheck hcheck.2⟩

/-- The three computed cells entering `thm:frontier56v13`. -/
theorem thm_frontier56v13_cellExclusions (hcheck : Frontier56v13FiniteCheck) :
    SingleCellExcluded 5 36 ∧ RangeExcluded 6 38 39 :=
  ⟨singleCellExcluded_of_cellCodeFiniteCheck hcheck.1,
   rangeExcluded_of_rangeCodeFiniteCheck hcheck.2⟩

/-- Cell-exclusion part of `thm:frontierfront`. -/
theorem thm_frontierfront_cellExclusions (hcheck : FrontierfrontFiniteCheck) :
    SingleCellExcluded 4 31 ∧ SingleCellExcluded 5 37 ∧
      SingleCellExcluded 6 40 ∧ SingleCellExcluded 7 41 :=
  ⟨singleCellExcluded_of_cellCodeFiniteCheck hcheck.1,
   singleCellExcluded_of_cellCodeFiniteCheck hcheck.2.1,
   singleCellExcluded_of_cellCodeFiniteCheck hcheck.2.2.1,
   singleCellExcluded_of_cellCodeFiniteCheck hcheck.2.2.2⟩

/-- Cell-exclusion part of `thm:frontier432`. -/
theorem thm_frontier432_cellExclusion (hcheck : Frontier432FiniteCheck) :
    SingleCellExcluded 4 32 :=
  singleCellExcluded_of_cellCodeFiniteCheck hcheck

/-- Cell-exclusion part of `thm:frontierfront16`. -/
theorem thm_frontierfront16_cellExclusions (hcheck : Frontierfront16FiniteCheck) :
    SingleCellExcluded 4 33 ∧ SingleCellExcluded 6 41 ∧ SingleCellExcluded 7 42 :=
  ⟨singleCellExcluded_of_cellCodeFiniteCheck hcheck.1,
   singleCellExcluded_of_cellCodeFiniteCheck hcheck.2.1,
   singleCellExcluded_of_cellCodeFiniteCheck hcheck.2.2⟩

/-- Cell-exclusion part of `thm:cell538`. -/
theorem thm_cell538_cellExclusion (hcheck : Cell538FiniteCheck) :
    SingleCellExcluded 5 38 :=
  singleCellExcluded_of_cellCodeFiniteCheck hcheck

/-- Cell-exclusion part of `thm:cell642`. -/
theorem thm_cell642_cellExclusion (hcheck : Cell642FiniteCheck) :
    SingleCellExcluded 6 42 :=
  singleCellExcluded_of_cellCodeFiniteCheck hcheck

/-- Cell-exclusion part of `thm:q4frontier`. -/
theorem thm_q4frontier_cellExclusions (hcheck : Q4frontierFiniteCheck) :
    RangeExcluded 4 12 30 :=
  rangeExcluded_of_rangeCodeFiniteCheck hcheck

/-- The six new cell exclusions entering `thm:q4L40`. -/
theorem thm_q4L40_cellExclusions (hcheck : Q4L40CellsFiniteCheck) :
    RangeExcluded 4 34 39 :=
  rangeExcluded_of_rangeCodeFiniteCheck hcheck

/-- Cell-exclusion part of `thm:cell440`. -/
theorem thm_cell440_cellExclusion (hcheck : Cell440FiniteCheck) :
    SingleCellExcluded 4 40 :=
  singleCellExcluded_of_cellCodeFiniteCheck hcheck

/-- Cell-exclusion part of `thm:cell539`. -/
theorem thm_cell539_cellExclusion (hcheck : Cell539FiniteCheck) :
    SingleCellExcluded 5 39 :=
  singleCellExcluded_of_cellCodeFiniteCheck hcheck

end

end Paper15
end NumericalSemigroup

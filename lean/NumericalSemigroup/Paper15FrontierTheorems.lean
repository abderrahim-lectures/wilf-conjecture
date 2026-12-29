import NumericalSemigroup.Paper15Admissibility
/-!
# Paper 15: frontier and cell theorems

Each theorem has an explicit cumulative finite Kunz-code check.  The sparse
base range, the necessary conditions, and all interval induction steps are
proved; no earlier frontier statement is assumed as a hypothesis.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Sparse base followed by exclusion of the whole remaining interval. -/
theorem minimalDepthLBound_of_cumulative
    (hcert : Paper9.SparseFiniteCheck) (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) (hSvoray : Paper31.RecSvoray)
    (h3 : Paper7.RecQ3W0Nonneg) {q hi : ℕ}
    (hq4 : 4 ≤ q) (hq25 : q ≤ 25)
    (hq47 : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7)
    (hcheck : RangeCodeFiniteCheck q (3 * q) hi) :
    MinimalDepthLBound q (hi + 1) := by
  have hAdm : ∀ S : NS, IsMinimalCounterexample S → S.q = q →
      SearchN1toN5 S := by
    intro S hmin hqS
    apply Frontier.minimalDepth_searchN1toN5 hK hE hSvoray h3 S hmin
    rwa [hqS]
  exact minimalDepthLBound_step_at hAdm
    (minimalDepthLBound_sparse hcert hK hq4 hq25)
    (rangeExcluded_of_rangeCodeFiniteCheck hcheck)

/-- Any depth-four counterexample is local minimal-depth: its truncation has
depth three, where the recalled `W₀ ≥ 0` bound applies. -/
lemma localMinimalDepth_q4 (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hq : S.q = 4) (hW : S.W < 0) : IsMinimalCounterexample S := by
  have hq4 : 4 ≤ S.q := by omega
  refine ⟨hW, hq4, ?_⟩
  let T := GeneralTruncation.truncNS S hq4
  have hTq : T.q = 3 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q]
    omega
  exact FinalConditional.W_nonneg_of_W0_nonneg T (h3 T hTq)

/-- **Theorem `thm:extfrontier`.** -/
theorem thm_extfrontier (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : ExtfrontierFullFiniteCheck) :
    RangeExcluded 5 21 26 ∧ RangeExcluded 6 27 30 ∧
      MinimalDepthLBound 5 27 ∧ MinimalDepthLBound 6 31 := by
  have h5 : RangeExcluded 5 21 26 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.1 (by norm_num) (by norm_num))
  have h6 : RangeExcluded 6 27 30 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2 (by norm_num) (by norm_num))
  have hb5 : MinimalDepthLBound 5 27 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  have hb6 : MinimalDepthLBound 6 31 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2
  exact ⟨h5, h6, hb5, hb6⟩

/-- **Theorem `thm:lpfrontier`.** -/
theorem thm_lpfrontier (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : LpfrontierFullFiniteCheck) :
    RangeExcluded 5 25 30 ∧ RangeExcluded 6 29 32 ∧
      MinimalDepthLBound 5 31 ∧ MinimalDepthLBound 6 33 := by
  have h5 : RangeExcluded 5 25 30 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.1 (by norm_num) (by norm_num))
  have h6 : RangeExcluded 6 29 32 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2 (by norm_num) (by norm_num))
  have hb5 : MinimalDepthLBound 5 31 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  have hb6 : MinimalDepthLBound 6 33 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2
  exact ⟨h5, h6, hb5, hb6⟩

/-- **Theorem `thm:nextcells`.** -/
theorem thm_nextcells (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : NextcellsFullFiniteCheck) :
    SingleCellExcluded 5 31 ∧ RangeExcluded 6 33 34 ∧
      MinimalDepthLBound 5 32 ∧ MinimalDepthLBound 6 35 := by
  have h5 : SingleCellExcluded 5 31 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.1 (by norm_num) (by norm_num))
  have h6 : RangeExcluded 6 33 34 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2 (by norm_num) (by norm_num))
  have hb5 : MinimalDepthLBound 5 32 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  have hb6 : MinimalDepthLBound 6 35 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2
  exact ⟨h5, h6, hb5, hb6⟩

/-- **Theorem `thm:cell635`.** -/
theorem thm_cell635 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Cell635FullFiniteCheck) :
    SingleCellExcluded 6 35 ∧ MinimalDepthLBound 6 36 := by
  have hcell : SingleCellExcluded 6 35 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck (by norm_num) (by norm_num))
  have hb : MinimalDepthLBound 6 36 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  exact ⟨hcell, hb⟩

/-- **Theorem `thm:frontiers36`.** -/
theorem thm_frontiers36 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Frontiers36FullFiniteCheck) :
    RangeExcluded 5 32 35 ∧ RangeExcluded 6 36 37 ∧
      MinimalDepthLBound 5 36 ∧ MinimalDepthLBound 6 38 := by
  have h5 : RangeExcluded 5 32 35 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.1 (by norm_num) (by norm_num))
  have h6 : RangeExcluded 6 36 37 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2 (by norm_num) (by norm_num))
  have hb5 : MinimalDepthLBound 5 36 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  have hb6 : MinimalDepthLBound 6 38 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2
  exact ⟨h5, h6, hb5, hb6⟩

/-- **Theorem `thm:frontier56v13`.** -/
theorem thm_frontier56v13 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Frontier56v13FullFiniteCheck) :
    MinimalDepthLBound 5 37 ∧ MinimalDepthLBound 6 40 := by
  constructor
  · simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  · simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2

/-- **Theorem `thm:frontierfront`.** -/
theorem thm_frontierfront (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : FrontierfrontFullFiniteCheck) :
    SingleCellExcluded 4 31 ∧ SingleCellExcluded 5 37 ∧
      SingleCellExcluded 6 40 ∧ SingleCellExcluded 7 41 ∧
      MinimalDepthLBound 4 32 ∧ MinimalDepthLBound 5 38 ∧
      MinimalDepthLBound 6 41 ∧ MinimalDepthLBound 7 42 := by
  have h4 : SingleCellExcluded 4 31 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.1 (by norm_num) (by norm_num))
  have h5 : SingleCellExcluded 5 37 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2.1 (by norm_num) (by norm_num))
  have h6 : SingleCellExcluded 6 40 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2.2.1 (by norm_num) (by norm_num))
  have h7 : SingleCellExcluded 7 41 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2.2.2 (by norm_num) (by norm_num))
  have hb4 : MinimalDepthLBound 4 32 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  have hb5 : MinimalDepthLBound 5 38 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2.1
  have hb6 : MinimalDepthLBound 6 41 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2.2.1
  have hb7 : MinimalDepthLBound 7 42 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2.2.2
  exact ⟨h4, h5, h6, h7, hb4, hb5, hb6, hb7⟩

/-- **Theorem `thm:frontier432`.** -/
theorem thm_frontier432 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Frontier432FullFiniteCheck) :
    SingleCellExcluded 4 32 ∧ MinimalDepthLBound 4 33 := by
  have hcell : SingleCellExcluded 4 32 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck (by norm_num) (by norm_num))
  have hb : MinimalDepthLBound 4 33 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  exact ⟨hcell, hb⟩

/-- **Theorem `thm:frontierfront16`.**  The final sentence of the paper's
statement is a forward reference to `thm:q4L40`, proved independently below. -/
theorem thm_frontierfront16 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Frontierfront16FullFiniteCheck) :
    SingleCellExcluded 4 33 ∧ SingleCellExcluded 6 41 ∧ SingleCellExcluded 7 42 ∧
      MinimalDepthLBound 4 34 ∧ MinimalDepthLBound 6 42 ∧ MinimalDepthLBound 7 43 := by
  have h4 : SingleCellExcluded 4 33 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.1 (by norm_num) (by norm_num))
  have h6 : SingleCellExcluded 6 41 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2.1 (by norm_num) (by norm_num))
  have h7 : SingleCellExcluded 7 42 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck.2.2 (by norm_num) (by norm_num))
  have hb4 : MinimalDepthLBound 4 34 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  have hb6 : MinimalDepthLBound 6 42 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2.1
  have hb7 : MinimalDepthLBound 7 43 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2.2
  exact ⟨h4, h6, h7, hb4, hb6, hb7⟩

/-- **Theorem `thm:cell538`.** -/
theorem thm_cell538 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Cell538FullFiniteCheck) :
    SingleCellExcluded 5 38 ∧ MinimalDepthLBound 5 39 := by
  have hcell : SingleCellExcluded 5 38 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck (by norm_num) (by norm_num))
  have hb : MinimalDepthLBound 5 39 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  exact ⟨hcell, hb⟩

/-- **Theorem `thm:cell642`.** -/
theorem thm_cell642 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Cell642FullFiniteCheck) :
    SingleCellExcluded 6 42 ∧ MinimalDepthLBound 6 43 := by
  have hcell : SingleCellExcluded 6 42 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck (by norm_num) (by norm_num))
  have hb : MinimalDepthLBound 6 43 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  exact ⟨hcell, hb⟩

/-- **Theorem `thm:q4frontier`.** -/
theorem thm_q4frontier (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Q4frontierFiniteCheck) : MinimalDepthLBound 4 31 := by
  simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
    (by norm_num) (by norm_num) (by norm_num) hcheck

/-- **Theorem `thm:q4L40`.** -/
theorem thm_q4L40 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Q4L40FiniteCheck) :
    (∀ S : NS, S.q = 4 → S.L.card ≤ 39 → 0 ≤ S.W) ∧ MinimalDepthLBound 4 40 := by
  have hb : MinimalDepthLBound 4 40 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  refine ⟨?_, hb⟩
  intro S hq hL
  by_contra hnonneg
  have hW : S.W < 0 := lt_of_not_ge hnonneg
  have hmin : IsMinimalCounterexample S := localMinimalDepth_q4 h3 S hq hW
  have h40 : 40 ≤ S.L.card := hb S hmin hq
  omega

/-- **Theorem `thm:cell440`.** -/
theorem thm_cell440 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Cell440FullFiniteCheck) :
    SingleCellExcluded 4 40 ∧ MinimalDepthLBound 4 41 := by
  have hcell : SingleCellExcluded 4 40 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck (by norm_num) (by norm_num))
  have hb : MinimalDepthLBound 4 41 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  exact ⟨hcell, hb⟩

/-- **Theorem `thm:cell539`.** -/
theorem thm_cell539 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : Cell539FullFiniteCheck) :
    SingleCellExcluded 5 39 ∧ MinimalDepthLBound 5 40 := by
  have hcell : SingleCellExcluded 5 39 := rangeExcluded_of_rangeCodeFiniteCheck
    (rangeCodeFiniteCheck_mono hcheck (by norm_num) (by norm_num))
  have hb : MinimalDepthLBound 5 40 := by
    simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck
  exact ⟨hcell, hb⟩

/-- **Theorem `thm:boundary`.** -/
theorem thm_boundary (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (hcheck : BoundaryFiniteCheck) :
    MinimalDepthLBound 5 40 ∧ MinimalDepthLBound 6 43 := by
  constructor
  · simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.1
  · simpa using minimalDepthLBound_of_cumulative hcert hK hE hSvoray h3
      (by norm_num) (by norm_num) (by norm_num) hcheck.2

end

end Paper15
end NumericalSemigroup

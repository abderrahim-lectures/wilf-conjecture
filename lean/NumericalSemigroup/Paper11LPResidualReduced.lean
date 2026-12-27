import NumericalSemigroup.Paper11LP
import NumericalSemigroup.Paper11LPSemantic
import NumericalSemigroup.Paper11TopLayer
import NumericalSemigroup.Paper11Concentrated

/-!
# Paper 11: reduced LP residual inputs for `thm:strictq1112`

`Paper11LP.lean` replaces the semigroup-level cell-free bounds by finite
arithmetic LP predicates over `Tau = Fin 10 → Fin 13` and explicit semantic
feasibility reductions.  This module discharges the two fields of the LP
residual certificate that are already proved unconditionally in
`Paper11TopLayer` (`lem:toplayermargin`) and `Paper11Concentrated`
(`cor:concentratedstrict`), exposing the finite-LP form of `thm:strictq1112`.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup.Paper11.LP

/-- The LP copy of `TopLayerMarginBound` is the statement of
`lem:toplayermargin`, with its two vertex definitions unfolded. -/
theorem topLayerMarginBound_proved : TopLayerMarginBound := by
  intro S hq hs
  unfold topLB2 topLBLast
  have hq' : S.q = 10 ∨ S.q = 11 ∨ S.q = 12 := by rcases hq with h | h <;> omega
  have h := Paper11.lem_toplayermargin S hq' hs
  unfold Paper11.topLayerLB2 Paper11.topLayerLBlast at h
  exact h

/-- The LP copy of `ConcentratedStrictBound` is `cor:concentratedstrict`. -/
theorem concentratedStrictBound_proved : ConcentratedStrictBound := by
  intro S hq hn hconc
  exact Paper11.cor_concentratedstrict S hq hconc hn

/-- The cell-free semantic feasibility reduction `FreeSemanticReduction` is
proved unconditionally from the profile strata and the level window by
`Paper11LPSemantic.lean`. -/
theorem freeSemanticReduction_proved : FreeSemanticReduction := by
  intro S hq hp _hn7 _hn11
  obtain ⟨x, hfeas, hid⟩ := semantic_feasible_strong S S.q hq rfl hp
  have hsum : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hp
  refine ⟨x, hfeas.1, hsum, hfeas, ?_⟩
  rw [hid, hsum]

/-- **Paper 11 `thm:strictq1112` in finite-LP form.**  After discharging the
two already-proved fields, the theorem depends only on explicit semantic
feasibility reductions, the finite cell-free/cell-`[0,0]` LP bounds, and the
explicit depth-twelve Slack predicate. -/
theorem thm_strictq1112_LP_reduced
    (hfreeBounds : Q1112CellFreeBounds)
    (hq11Sem : Q11Cell00SemanticReduction) (hq11Bounds : Q1112Cell00Bounds)
    (hfree460Sem : Profile460FreeSemanticReduction) (hfree460Bounds : Profile460FreeLP)
    (hcell460Sem : Profile460Cell00SemanticReduction) (hcell460Bounds : Profile460Cell00LP)
    (hslack11 : Slack12ElevenCertificate)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12)
    (hn7 : 7 ≤ S.Pleft.card) (hn11 : S.Pleft.card ≤ 11) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  have hcert : StrictQ1112ResidualCertificates :=
    { top := topLayerMarginBound_proved,
      concentrated := concentratedStrictBound_proved,
      freeSemantic := freeSemanticReduction_proved,
      freeBounds := hfreeBounds,
      q11CellSemantic := hq11Sem,
      q11CellBounds := hq11Bounds,
      free460Semantic := hfree460Sem,
      free460Bounds := hfree460Bounds,
      cell460Semantic := hcell460Sem,
      cell460Bounds := hcell460Bounds,
      slack11 := hslack11 }
  exact thm_strictq1112 hcert S hq hn7 hn11

#print axioms NumericalSemigroup.Paper11.LP.freeSemanticReduction_proved
#print axioms NumericalSemigroup.Paper11.LP.topLayerMarginBound_proved
#print axioms NumericalSemigroup.Paper11.LP.concentratedStrictBound_proved
#print axioms NumericalSemigroup.Paper11.LP.thm_strictq1112_LP_reduced

end NumericalSemigroup.Paper11.LP

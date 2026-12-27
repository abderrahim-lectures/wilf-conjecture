import NumericalSemigroup.Paper11Residual
import NumericalSemigroup.Paper11TopLayer
import NumericalSemigroup.Paper11Concentrated

/-!
# Paper 11: reduced residual inputs for `thm:strictq1112`

The residual assembly `Paper11Residual.lean` isolates seven explicit
propositions in `StrictQ1112ResidualCertificates`.  Two of them are already
proved unconditionally in the Paper 11 modules: the top-layer margin
(`lem:toplayermargin`, `Paper11TopLayer`) and concentrated strictness
(`cor:concentratedstrict`, `Paper11Concentrated`).  This module discharges
those two fields and exposes `thm_strictq1112` with only the five remaining
explicit certificate predicates.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup.Paper11

/-- `TopLayerMarginBound` is exactly the statement of `lem:toplayermargin`
(restricted to depths eleven and twelve), with the two vertex definitions
unfolded. -/
theorem topLayerMarginBound_proved : TopLayerMarginBound := by
  intro S hq hs
  unfold topLB2 topLBLast
  have hq' : S.q = 10 ∨ S.q = 11 ∨ S.q = 12 := by rcases hq with h | h <;> omega
  have h := lem_toplayermargin S hq' hs
  unfold topLayerLB2 topLayerLBlast at h
  exact h

/-- `ConcentratedStrictBound` is exactly `cor:concentratedstrict`. -/
theorem concentratedStrictBound_proved : ConcentratedStrictBound := by
  intro S hq hn hconc
  exact cor_concentratedstrict S hq hconc hn

/-- **Paper 11 `thm:strictq1112`** with the two already-proved fields
discharged, leaving only the five explicit residual certificate predicates. -/
theorem thm_strictq1112_reduced
    (hfree : Profile460CellFreeCertificate) (hzero : Profile460ZeroShiftCertificate)
    (hq11 : Q11ResidualCertificate) (hslack : Slack12ElevenCertificate)
    (hsupp : Q12Support12Certificate)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12)
    (hn7 : 7 ≤ S.Pleft.card) (hn11 : S.Pleft.card ≤ 11) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  have hcert : StrictQ1112ResidualCertificates :=
    { top := topLayerMarginBound_proved,
      concentrated := concentratedStrictBound_proved,
      free460 := hfree,
      zero460 := hzero,
      q11 := hq11,
      slack11 := hslack,
      support12 := hsupp }
  exact thm_strictq1112 hcert S hq hn7 hn11

#print axioms NumericalSemigroup.Paper11.topLayerMarginBound_proved
#print axioms NumericalSemigroup.Paper11.concentratedStrictBound_proved
#print axioms NumericalSemigroup.Paper11.thm_strictq1112_reduced

end NumericalSemigroup.Paper11

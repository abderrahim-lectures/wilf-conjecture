import NumericalSemigroup.Paper30ColonMask
import NumericalSemigroup.Paper30ColonCertData
import NumericalSemigroup.Paper30ColonWitness

/-!
# Paper 30 `prop:colon-wall`

This module states the exact genus ≤ 9 colon-wall census and the two explicit
witnesses.  The finite census is kernel-checked through the bitmask engine and
compressed certificate in `Paper30ColonMask` / `Paper30ColonCertData`; the
explicit witnesses are checked against the direct monomial generator engine in
`Paper30ColonCore` by `Paper30ColonWitness`.

The certificate counts match the paper/audit specification:
`1412` cases, `681` equality failures, `403` containment failures, `791`
length inequalities holding (out of `1009` containment cases), `218` length
inequalities failing.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace NumericalSemigroup
namespace Paper30ColonWall

/-- The expected output record of the exact certificate check. -/
def expectedCheck : CheckOut :=
  ⟨true, 1412, 681, 403, 791, 218⟩

/-- A single Boolean encoding of the full expected output, used so the kernel
reduces the checker exactly once. -/
def scanGood (cert : List CodeCert) : Bool :=
  match scanCheck cert with
  | ⟨ok, total, eqFail, subFail, holds, ineqFail⟩ =>
      ok && (total == 1412) && (eqFail == 681) && (subFail == 403) &&
        (holds == 791) && (ineqFail == 218)

lemma checkOut_eq_expected_of_good (r : CheckOut)
    (h : (match r with
      | ⟨ok, total, eqFail, subFail, holds, ineqFail⟩ =>
          ok && (total == 1412) && (eqFail == 681) && (subFail == 403) &&
            (holds == 791) && (ineqFail == 218)) = true) :
    r = expectedCheck := by
  cases r with
  | mk ok total eqFail subFail holds ineqFail =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hok, htot⟩, heq⟩, hsub⟩, hholds⟩, hineq⟩
    subst hok htot heq hsub hholds hineq
    rfl

/-- The compressed certificate passes all exact checks and yields the stated
counts. -/
theorem scanCheck_eq_expected : scanCheck colonWallCert = expectedCheck := by
  have hgood : scanGood colonWallCert = true := by decide
  exact checkOut_eq_expected_of_good (scanCheck colonWallCert) hgood

/-- Tally extracted from the certificate check. -/
def colonWallScanTally (cert : List CodeCert) : Tally :=
  let r := scanCheck cert
  { total := r.total
    eqFail := r.eqFail
    subFail := r.subFail
    holds := r.holds
    ineqFail := r.ineqFail }

/-- Exact genus ≤ 9 scan tally of `prop:colon-wall`. -/
theorem colon_wall_scan_counts :
    colonWallScanTally colonWallCert =
      { total := 1412, eqFail := 681, subFail := 403, holds := 791,
        ineqFail := 218 } := by
  rw [colonWallScanTally, scanCheck_eq_expected]
  rfl

/-- The extracted count theorem in the paper's wording: `681` of `1412`
equality failures; `403` containment failures; among the `1009` cases where
containment holds, `218` length-inequality failures (and `791` holds). -/
theorem colon_wall_count_summary :
    (scanCheck colonWallCert).ok = true ∧
    (scanCheck colonWallCert).total = 1412 ∧
    (scanCheck colonWallCert).eqFail = 681 ∧
    (scanCheck colonWallCert).subFail = 403 ∧
    (scanCheck colonWallCert).holds = 791 ∧
    (scanCheck colonWallCert).ineqFail = 218 ∧
    (scanCheck colonWallCert).subFail + (scanCheck colonWallCert).holds +
      (scanCheck colonWallCert).ineqFail = 1412 := by
  rw [scanCheck_eq_expected]
  decide

/-- The two explicit witnesses in the semigroup rings at `m=4` and `m=5`
together with the exact scan counts: `prop:colon-wall`. -/
theorem prop_colon_wall :
    (scanCheck colonWallCert).ok = true ∧
    (scanCheck colonWallCert).total = 1412 ∧
    (scanCheck colonWallCert).eqFail = 681 ∧
    (scanCheck colonWallCert).subFail = 403 ∧
    (scanCheck colonWallCert).holds = 791 ∧
    (scanCheck colonWallCert).ineqFail = 218 ∧
    -- Witness 1 (`m=4`, gaps `{1,2,3,7}`, `w=1`, `y=t^5u`):
    w1Ig = [(1, 0), (1, 4), (2, 12)] ∧
    divByGens w1tmasks w1I2yb (2, 11) = true ∧
    divByGens w1tmasks w1ICol (2, 11) = false ∧
    divByGens w1tmasks w1Col2 (2, 11) = false ∧
    w1Lhs = 2 ∧
    -- Witness 2 (`m=5`, gaps `{1,2,3,4,9}`, `w=1`, `y=t^7u`):
    w2Col = [(1, 0), (1, 5), (1, 6), (1, 8)] ∧
    gensSubset w2tmasks w2I2yb w2Col2 = true ∧
    w2Lhs = 3 ∧ w2Rhs = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact colon_wall_count_summary.1
  · exact colon_wall_count_summary.2.1
  · exact colon_wall_count_summary.2.2.1
  · exact colon_wall_count_summary.2.2.2.1
  · exact colon_wall_count_summary.2.2.2.2.1
  · exact colon_wall_count_summary.2.2.2.2.2.1
  · exact witness_m4.1
  · exact witness_m4.2.1
  · exact witness_m4.2.2.1
  · exact witness_m4.2.2.2.1
  · exact witness_m4.2.2.2.2
  · exact witness_m5.1
  · exact witness_m5.2.1
  · exact witness_m5.2.2.1
  · exact witness_m5.2.2.2

end Paper30ColonWall
end NumericalSemigroup

import NumericalSemigroup.Paper32Audit

/-!
# Paper 32 audit: boundary and equality propositions

The two propositions `prop:audit-boundary` and `prop:audit-equality` are
deduced from the compact exact certificate checks in `Paper32Audit` together
with the explicit bridge predicates connecting the certificate rows to the
saved audit data (checked by `verify_audit32.py`).
-/

namespace NumericalSemigroup
namespace Paper32Audit

/-- Paper 32, Proposition `prop:audit-boundary`. -/
theorem prop_audit_boundary
    (hbridge : BoundaryBridge certBoundary) :
    boundaryTotalCount = 2909592 ∧
    (∀ r ∈ certBoundary, r.bad = 0 ∧ r.minMarg = 0) ∧
    (∀ r ∈ certBoundary, CellSummaryMatches r) := by
  obtain ⟨hspec, hmatch⟩ := hbridge
  have hsum : (boundaryCells.map (fun c => (cellSummary c.special c.q c.m).total)).sum
      = (certBoundary.map (fun r => r.total)).sum := by
    have h1 : boundaryCells.map (fun c => (cellSummary c.special c.q c.m).total)
        = certBoundary.map (fun r => r.total) := by
      rw [← hspec, List.map_map]
      apply List.map_congr_left
      intro r hr
      have h := hmatch r hr
      unfold CellSummaryMatches at h
      simpa [AuditCellRow.spec, AuditCellRow.summary] using
        congrArg (fun s : AuditCellSummary => s.total) h
    rw [h1]
  have htot : boundaryTotalCount = 2909592 := by
    unfold boundaryTotalCount
    rw [hsum, certBoundary_total_sum]
  refine ⟨htot, ?_, hmatch⟩
  intro r hr
  have hg := List.all_eq_true.mp certBoundary_all_rowGood r hr
  exact ⟨rowGood_bad_eq_zero hg, rowGood_minMarg_eq_zero hg⟩

/-- Paper 32, Proposition `prop:audit-equality`. -/
theorem prop_audit_equality
    (hboxes : AuditBoxesBridge certCells certBoxes)
    (htypes : AuditEqualityBridge certCells eqTypeTable) :
    tenBoxTotalCount = 12335636 ∧
    tenBoxEqCount = 2000853 ∧
    tenBoxD0Count = 1999985 ∧
    tenBoxNontrivialCount = 868 ∧
    eqTypeTable.length = 12 ∧
    (eqTypeTable.map (fun t => t.count)).sum = 868 ∧
    (∀ r ∈ certCells, r.minMarg = 0) := by
  have hgood := certCells_all_rowGood
  refine ⟨?_, ?_, ?_, ?_, eqTypeTable_length, eqTypeTable_count_sum, ?_⟩
  · -- total count from the certificate rows and the boxes bridge
    obtain ⟨hspec, _hlen, _hmatchAll, _hboxes⟩ := hboxes
    have hmatch : ∀ r ∈ certCells, CellSummaryMatches r :=
      fun r hr => (_hmatchAll r hr).1
    unfold tenBoxTotalCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.total)]
    exact certCells_total_sum
  · obtain ⟨hspec, _hlen, _hmatchAll, _hboxes⟩ := hboxes
    have hmatch : ∀ r ∈ certCells, CellSummaryMatches r :=
      fun r hr => (_hmatchAll r hr).1
    unfold tenBoxEqCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.eq)]
    exact certCells_eq_sum
  · obtain ⟨hspec, _hlen, _hmatchAll, _hboxes⟩ := hboxes
    have hmatch : ∀ r ∈ certCells, CellSummaryMatches r :=
      fun r hr => (_hmatchAll r hr).1
    unfold tenBoxD0Count
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.d0)]
    exact certCells_d0_sum
  · obtain ⟨hspec, _hlen, _hmatchAll, _hboxes⟩ := hboxes
    have hmatch : ∀ r ∈ certCells, CellSummaryMatches r :=
      fun r hr => (_hmatchAll r hr).1
    unfold tenBoxNontrivialCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.nontrivial)]
    exact certCells_nontrivial_sum
  · intro r hr
    exact rowGood_minMarg_eq_zero (List.all_eq_true.mp hgood r hr)

end Paper32Audit
end NumericalSemigroup

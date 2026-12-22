import FrontierFast

/-!
# Reflective exact counts at the top-heavy boundaries

The six theorems below evaluate the optimised exact enumerator
`FrontierFast.reportSharp` by `native_decide` (reflection through the
Lean compiler; the compiler reflection axiom is audited in
`AuditAxioms.lean`).  Each theorem states `(full N1--N5 rows, sharp
(2.4)' rows)` for one `(q, |L|)` boundary, matching the saved data files
in `research/topheavy-beyond/data/` and the counts of
`results/topheavy-beyond.md`.
-/

namespace FrontierFast

/-- `q = 5, |L| = 21`: 12,906 full rows, 6,204 sharp. -/
theorem report_q5_L21 : reportSharp 5 21 = (12906, 6204) := by native_decide

/-- `q = 5, |L| = 22`: 23,008 full rows, 11,031 sharp. -/
theorem report_q5_L22 : reportSharp 5 22 = (23008, 11031) := by native_decide

/-- `q = 5, |L| = 23`: 39,850 full rows, 19,344 sharp. -/
theorem report_q5_L23 : reportSharp 5 23 = (39850, 19344) := by native_decide

/-- `q = 5, |L| = 24`: 66,181 full rows, 33,232 sharp. -/
theorem report_q5_L24 : reportSharp 5 24 = (66181, 33232) := by native_decide

/-- `q = 6, |L| = 27`: 35,205 full rows, 14,791 sharp. -/
theorem report_q6_L27 : reportSharp 6 27 = (35205, 14791) := by native_decide

/-- `q = 6, |L| = 28`: 66,105 full rows, 27,451 sharp. -/
theorem report_q6_L28 : reportSharp 6 28 = (66105, 27451) := by native_decide

end FrontierFast

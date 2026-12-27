import NumericalSemigroup.Paper10Bridge

/-!
# Paper 10: explicit finite box predicates

The finite assertions of Paper 10 (no near-miss below the first multiplicity
in each fixed-`K` box) are recorded here as explicit `Prop` predicates over
valid concentrated data `(m, ρ, Δ)` and the model semigroup `cleanNS 2 m ρ Δ`.
Each predicate is checked by the standalone exact checker
`research/formalization-paper10/verify_boxes10.py`; no axiom is introduced.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

/-- The clean-region condition written on data `(m, ρ, Δ)`:
`2 α ≥ τ` and `3 β < m + τ`, where `τ = m - ρ`. -/
def DataClean (m rho : ℕ) (Δ : Finset ℕ) : Prop :=
  2 * minOf Δ ≥ m - rho ∧ 3 * maxOf Δ < m + (m - rho)

/-- The clean-region condition on a depth-four concentrated semigroup is
exactly `DataClean` on its data. -/
lemma cleanQ4_iff_dataClean {S : NS} (hconc : ConcentratedQ4 S) :
    CleanQ4 S ↔ DataClean S.mult S.rho (Delta S) := by
  unfold CleanQ4 DataClean alphaDelta betaDelta tau
  constructor
  · intro hh; exact hh.2
  · intro hh; exact ⟨hconc, hh⟩

/-- The model semigroup attached to valid data `(m, ρ, Δ)`. -/
noncomputable def cleanNSOfData (m rho : ℕ) (Δ : Finset ℕ)
    (hvalid : ValidConcentrated m rho Δ) : NS :=
  cleanNS 2 m rho Δ (by norm_num) hvalid.1 hvalid.2.1
    (fun d hd => (hvalid.2.2.1 d hd).1)

/-- The `K = 3` box `m ≤ 29`: no valid concentrated data with `|Δ| = 3`
has `W_0 < 0`.  The paper's exact check covers 65,805 valid semigroups. -/
def K3BoxCheck : Prop :=
  ∀ (m rho : ℕ) (Δ : Finset ℕ) (hvalid : ValidConcentrated m rho Δ),
    Δ.card = 3 → m ≤ 29 → 0 ≤ (cleanNSOfData m rho Δ hvalid).W0

/-- The `K = 4` box `m ≤ 36`: no valid concentrated data with `|Δ| = 4` has
`W_0 < 0` or `W < 0`.  The paper's exact check covers 862,452 semigroups. -/
def K4AllBoxCheck : Prop :=
  ∀ (m rho : ℕ) (Δ : Finset ℕ) (hvalid : ValidConcentrated m rho Δ),
    Δ.card = 4 → m ≤ 36 →
      0 ≤ (cleanNSOfData m rho Δ hvalid).W0 ∧
        0 ≤ (cleanNSOfData m rho Δ hvalid).W

/-- The clean `K = 4` box `m ≤ 54`: no clean valid concentrated data with
`|Δ| = 4` has `W_0 < 0`.  (All `ρ ≤ m - 2` are included; the paper's
historical box restricted `ρ` and counted 20,915 including one out-of-domain
tuple; the corrected in-domain count is 20,914.) -/
def K4CleanBoxCheck : Prop :=
  ∀ (m rho : ℕ) (Δ : Finset ℕ) (hvalid : ValidConcentrated m rho Δ),
    Δ.card = 4 → DataClean m rho Δ → m ≤ 54 →
      0 ≤ (cleanNSOfData m rho Δ hvalid).W0

/-- The clean `K = 5` box `m ≤ 56`: no clean valid concentrated data with
`|Δ| = 5` has `W_0 < 0`.  (All `ρ ≤ m - 2` are included; the paper's
historical box counted 99,663 including out-of-domain tuples; the corrected
in-domain count is 98,598 for the restricted near-miss `ρ` range.) -/
def K5CleanBoxCheck : Prop :=
  ∀ (m rho : ℕ) (Δ : Finset ℕ) (hvalid : ValidConcentrated m rho Δ),
    Δ.card = 5 → DataClean m rho Δ → m ≤ 56 →
      0 ≤ (cleanNSOfData m rho Δ hvalid).W0

/-- Combined finite box predicate used by the `K = 4` and `K = 5` arguments. -/
def AllBoxesCheck : Prop :=
  K3BoxCheck ∧ K4AllBoxCheck ∧ K4CleanBoxCheck ∧ K5CleanBoxCheck

end Paper10
end NumericalSemigroup

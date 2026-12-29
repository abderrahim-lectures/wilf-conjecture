import NumericalSemigroup.Paper15LPFeasible
/-! # Exact finite-certificate bridges for Paper 15's sharp and width LPs -/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper15.LP

open NumericalSemigroup
open NumericalSemigroup.Paper12.TypeWindow

noncomputable section

/-- `def:type`: the exact formulas for a type, its capacity, and its coarse
window.  Active levels are indexed by `u+1`; admissibility forces the padded
level-`q` coordinate to vanish because its supply is zero. -/
theorem def_type_spec {q : ℕ} (p : Profile q) (τ : TypeVec q) :
    tauR τ = ∑ u : Fin q, (τ u : ℕ) ∧
    tauS τ = ∑ u : Fin q, (u.1 + 1) * (τ u : ℕ) ∧
    tauC1 τ = (tauN1 τ : ℤ) + 1 - (tauR τ : ℤ) ∧
    cap p τ = ∏ u : Fin q, (if (τ u : ℕ) = 0 then 1 else
      Nat.choose (Paper12.TypeWindow.bOf p u + (τ u : ℕ) - 1) (τ u : ℕ)) ∧
    lo τ = max (max (tauR τ : ℤ) ((tauS τ : ℤ) + min 0 (tauC1 τ))) 2 ∧
    hi τ = min (q : ℤ) ((tauS τ : ℤ) + (tauR τ : ℤ) - 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A row-indexed exact rational Farkas certificate. -/
structure FarkasCertificate where
  numVars : ℕ
  numRows : ℕ
  row : ℕ
  model : Paper31LP.RowModel numVars numRows
  y : Fin model.meq → ℚ
  z : Fin numRows → ℚ

/-- Validity is precisely the sign, coefficient, and negative-constant
condition of `thm:lpobstruction`. -/
def ValidCertificate (c : FarkasCertificate) : Prop :=
  Paper31LP.FarkasCert c.model c.y c.z

/-- Every valid certificate makes its row model infeasible. -/
theorem infeasible_of_validCertificate (c : FarkasCertificate)
    (h : ValidCertificate c) : ¬ Paper31LP.Feasible c.model :=
  Paper31LP.farkas_sound c.model c.y c.z h

/-- Rows named by a list of certificates, in certificate order. -/
def certificateRows (cs : List FarkasCertificate) : List ℕ :=
  cs.map FarkasCertificate.row

/-- Exact finite claim of `prop:sharpLP`: 39,841 coarse-surviving rows,
18,569 valid sharp Farkas certificates, and the exact complementary list of
21,272 residual rows.  No Boolean decision procedure or external fact is
hidden in this predicate. -/
def SharpLPFiniteCheck (rows residual : List ℕ)
    (cs : List FarkasCertificate) : Prop :=
  rows.length = 39841 ∧
  cs.length = 18569 ∧
  (∀ c ∈ cs, ValidCertificate c) ∧
  residual = rows.filter (fun r => decide (r ∉ certificateRows cs)) ∧
  residual.length = 21272

/-- The finite sharp check gives all published counts and actual
infeasibility of every certified row model. -/
theorem sharpLP_finite_consequences {rows residual : List ℕ}
    {cs : List FarkasCertificate} (h : SharpLPFiniteCheck rows residual cs) :
    rows.length = 39841 ∧ cs.length = 18569 ∧ residual.length = 21272 ∧
    (∀ c ∈ cs, ¬ Paper31LP.Feasible c.model) := by
  obtain ⟨hrows, hcs, hvalid, -, hres⟩ := h
  exact ⟨hrows, hcs, hres, fun c hc => infeasible_of_validCertificate c (hvalid c hc)⟩

/-- `prop:sharpLP`: unconditional semantic soundness together with the
finite sharp-certificate outcome, conditional only on the explicit exact
finite predicate. -/
theorem prop_sharpLP (S : NS) {rows residual : List ℕ}
    {cs : List FarkasCertificate} (hcheck : SharpLPFiniteCheck rows residual cs) :
    LPFeasible S.q (semProfile S) S.Pleft.card (semanticDecomp S)
      (sharpLevelOK S) (xOf S) ∧
    rows.length = 39841 ∧ cs.length = 18569 ∧ residual.length = 21272 ∧
    (∀ c ∈ cs, ¬ Paper31LP.Feasible c.model) :=
  ⟨sharp_LPFeasible S, sharpLP_finite_consequences hcheck⟩

/-- Exact finite claim of `prop:widthLP`: 21,272 sharp-residual rows,
4,071 valid offset-width certificates, and exactly 17,201 rows left after
removing the certified rows. -/
def WidthLPFiniteCheck (sharpResidual widthResidual : List ℕ)
    (cs : List FarkasCertificate) : Prop :=
  sharpResidual.length = 21272 ∧
  cs.length = 4071 ∧
  (∀ c ∈ cs, ValidCertificate c) ∧
  widthResidual = sharpResidual.filter (fun r => decide (r ∉ certificateRows cs)) ∧
  widthResidual.length = 17201

/-- The finite width check gives its exact counts and infeasibility of all
certified models. -/
theorem widthLP_finite_consequences {sharpResidual widthResidual : List ℕ}
    {cs : List FarkasCertificate}
    (h : WidthLPFiniteCheck sharpResidual widthResidual cs) :
    sharpResidual.length = 21272 ∧ cs.length = 4071 ∧ widthResidual.length = 17201 ∧
    (∀ c ∈ cs, ¬ Paper31LP.Feasible c.model) := by
  obtain ⟨hrows, hcs, hvalid, -, hres⟩ := h
  exact ⟨hrows, hcs, hres, fun c hc => infeasible_of_validCertificate c (hvalid c hc)⟩

/-- Arithmetic behind the combined exclusion total: the two steps exclude
22,640 rows and leave 17,201. -/
theorem sharpening_counts : 18569 + 4071 = 22640 ∧ 39841 - 22640 = 17201 := by
  norm_num

/-- `prop:widthLP`: sharp and width soundness, all per-variable width rows,
and the two exact finite certificate outcomes. -/
theorem prop_widthLP (S : NS) {rows sharpResidual widthResidual : List ℕ}
    {sharpCs widthCs : List FarkasCertificate}
    (hsharp : SharpLPFiniteCheck rows sharpResidual sharpCs)
    (hwidth : WidthLPFiniteCheck sharpResidual widthResidual widthCs) :
    (LPFeasible S.q (semProfile S) S.Pleft.card (semanticDecomp S)
      (sharpLevelOK S) (xOf S) ∧
      ∀ τ j, IsType S.q (semProfile S) τ → j ∈ Finset.Icc 2 S.q →
        xOf S τ j ≤ (min (cap (semProfile S) τ) (offsetWidth S τ j) : ℕ)) ∧
    sharpCs.length + widthCs.length = 22640 ∧ widthResidual.length = 17201 ∧
    (∀ c ∈ sharpCs, ¬ Paper31LP.Feasible c.model) ∧
    (∀ c ∈ widthCs, ¬ Paper31LP.Feasible c.model) := by
  refine ⟨width_LPFeasible S, ?_, ?_, ?_, ?_⟩
  · rw [(sharpLP_finite_consequences hsharp).2.1,
      (widthLP_finite_consequences hwidth).2.1]
  · exact (widthLP_finite_consequences hwidth).2.2.1
  · exact (sharpLP_finite_consequences hsharp).2.2.2
  · exact (widthLP_finite_consequences hwidth).2.2.2



end

end NumericalSemigroup.Paper15.LP

import Mathlib
import NumericalSemigroup.Paper31Core
import NumericalSemigroup.Paper31Bound
import NumericalSemigroup.Paper30KunzBase

/-!
# Paper 31, `prop:lp-integration`

This module formalizes the exact integration of the universal genus cut
`g ≥ 2m - e - 1` into the signature relaxation and into the row-level
sharpened-window / width linear models of Paper 31
(`papers/wilf-universal-genus.tex`, v2, 2026-12-24).

Proved in Lean (no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
all finite checks are kernel `decide`):

* **Signature relaxation.** The cut is the integer inequality
  `Δ_U = (q-2)m + e + 1 - rho - L ≥ 0`; for a `Paper31.FormalRow` its slack
  is exactly that expression and equals the conductor form `c - L - 2m + e + 1`.
  A generic filter/key theorem shows that if every row of a list has
  nonnegative slack, filtering by the cut removes no row and no occurring key
  is pruned.
* **Row-level sharpened-window / width models.** The cut is a constant row
  `0 ≤ slack` on the LP variables with zero coefficient vector.  We prove the
  exact rational Farkas soundness lemma for the row model (signed equality
  dual `y`, nonnegative inequality dual `z`), the one-row certificate for a
  violated constant row (`y = 0`, `z_UG = 1`, dual value `= slack`, hence
  infeasible when `slack < 0`), the redundancy equivalence when `slack ≥ 0`,
  and the transfer of an existing certificate with `z_UG = 0`.  The synthetic
  row test uses slack `-1` (certificate dual value `-1`) and the real row of
  the test has slack `65`.
* **Control rows.** The negative control row `40 11 1 1 0 0 12 2 23 6 0 20 12 18 0 0`
  satisfies the full formal-row identities and has slack `-5` (detected);
  the positive control row `40 2 5 20 2 0 5 23 9 38 0 66 5 63 0 0` satisfies
  the identities and has slack `35` (accepted).
* **The K12 identity.** With `m = 13 + a2 + a3 + a4 + p4`,
  `L = 40 + 2 a2 + a3`, `e = 13 + p4`, `q = 4`, the universal slack equals
  `a3 + 2 a4 + 3 p4 - rho` symbolically for all integers, and the Bool
  checker over the full `15·15·8·4·12 = 86400`-point grid evaluates to
  `true`.  The literal inequality `a3 + 2 a4 + 3 p4 - rho ≥ 0` is **not**
  grid-wide (e.g. `(0,0,0,0,1)` gives `-1`); it holds on the saved K12 data
  (verified externally, `verify_lp31.py`).
* **Direct Kunz vectors.** Every valid Kunz list `k` defines a numerical
  semigroup `Paper30Census.nsOfCode`; Theorem `thm:universal-counting`
  (`Paper31.thm_universal_counting`) gives nonnegative universal slack, so a
  direct Kunz search loses no valid vector.
* **Saved-data no-removal.** A compact certificate `lpFileCertificates`
  records the exact row/key/bad/eq/min/max slack totals of the 8 pinned
  LP/sharpened-window/width row files and the `(5,38)` historical residual
  chunks 159–928.  Kernel `decide` proves the certificate checks (9 entries,
  all `badRows = 0`, all `minSlack > 0`, totals `370612`/`25076` rows/keys,
  `351362`/`23507` on the 8 cells).  The theorem `lp_saved_data_no_pruning`
  proves no row and no key is pruned **conditional on** the bridge predicate
  `SavedDataMatches data`; the bridge predicate is certified for the actual
  SHA-256 pinned files by `research/formalization-paper31/verify_lp31.py`
  (which also re-checks the controls, the analytic_core Farkas certificate,
  the 86400-point K12 grid identity, the saved K12 cases and the completion
  frontier).
-/

open scoped BigOperators
open NumericalSemigroup

namespace Paper31LP

/-! ## Signature relaxation: the integer cut -/

/-- Universal slack expression `(q-2)m + e + 1 - rho - L` on integer
parameters. -/
def ugSlack (q m e rho L : ℤ) : ℤ := (q - 2) * m + e + 1 - rho - L

lemma ugSlack_def (q m e rho L : ℤ) :
    ugSlack q m e rho L = (q - 2) * m + e + 1 - rho - L := rfl

/-- The universal cut `0 ≤ ugSlack`. -/
def SignatureCut (q m e rho L : ℤ) : Prop := 0 ≤ ugSlack q m e rho L

/-- The level-identity cut form: `0 ≤ Δ_U` where
`Δ_U = c - L - 2m + e + 1` and `c = qm - rho`. -/
lemma ugSlack_eq_conductor_form (q m e rho L : ℤ) :
    ugSlack q m e rho L = (q * m - rho) - L - 2 * m + e + 1 := by
  unfold ugSlack
  ring

/-- Filtering a row list by the cut removes nothing when every row satisfies
it. -/
theorem signature_filter_eq_self {α : Type*} (slack : α → ℤ) (rows : List α)
    (h : ∀ r ∈ rows, 0 ≤ slack r) :
    rows.filter (fun r => decide (0 ≤ slack r)) = rows := by
  apply List.filter_eq_self.mpr
  intro r hr
  exact decide_eq_true (h r hr)

/-- No key is pruned when every row survives the cut: every key that occurs
has a witness row with nonnegative slack. -/
theorem signature_no_key_pruned {α β : Type*} (slack : α → ℤ) (key : α → β)
    (rows : List α) (h : ∀ r ∈ rows, 0 ≤ slack r)
    (k : β) (hk : ∃ r ∈ rows, key r = k) :
    ∃ r ∈ rows, key r = k ∧ 0 ≤ slack r := by
  obtain ⟨r, hr, hkr⟩ := hk
  exact ⟨r, hr, hkr, h r hr⟩

/-! ## Row-level models and the exact Farkas certificate -/

structure RowModel (N K : Nat) where
  meq : Nat
  eqData : Fin meq → Fin N → ℚ
  beq : Fin meq → ℚ
  rows : Fin K → Fin N → ℚ
  rowUb : Fin K → ℚ

/-- Add the universal cut as a constant row `0 ≤ slack` (zero coefficient
vector). -/
def RowModel.withCut {N K : Nat} (M : RowModel N K) (slack : ℚ) : RowModel N (K + 1) where
  meq := M.meq
  eqData := M.eqData
  beq := M.beq
  rows := fun r => Fin.lastCases (motive := fun _ => Fin N → ℚ) (fun _ => 0) M.rows r
  rowUb := fun r => Fin.lastCases (motive := fun _ => ℚ) slack M.rowUb r

def extendZero {K : Nat} (z : Fin K → ℚ) : Fin (K + 1) → ℚ :=
  Fin.lastCases (motive := fun _ => ℚ) 0 z

def lastOne (K : Nat) : Fin (K + 1) → ℚ :=
  fun r => if r = Fin.last K then 1 else 0

def Feasible {N K : Nat} (M : RowModel N K) : Prop :=
  ∃ x : Fin N → ℚ,
    (∀ j, 0 ≤ x j) ∧
    (∀ i : Fin M.meq, ∑ j, M.eqData i j * x j = M.beq i) ∧
    (∀ r : Fin K, ∑ j, M.rows r j * x j ≤ M.rowUb r)

def dualValue {N K : Nat} (M : RowModel N K) (y : Fin M.meq → ℚ) (z : Fin K → ℚ) : ℚ :=
  (∑ i, y i * M.beq i) + ∑ r, z r * M.rowUb r

def CoeffNonneg {N K : Nat} (M : RowModel N K) (y : Fin M.meq → ℚ) (z : Fin K → ℚ) : Prop :=
  ∀ j : Fin N, 0 ≤ (∑ i, y i * M.eqData i j) + ∑ r, z r * M.rows r j

def FarkasCert {N K : Nat} (M : RowModel N K) (y : Fin M.meq → ℚ) (z : Fin K → ℚ) : Prop :=
  (∀ r, 0 ≤ z r) ∧ CoeffNonneg M y z ∧ dualValue M y z < 0

lemma sum_mul_row_eq {N K : Nat} (M : RowModel N K) (y : Fin M.meq → ℚ) (z : Fin K → ℚ)
    (x : Fin N → ℚ) :
    (∑ j : Fin N, ((∑ i, y i * M.eqData i j) + ∑ r, z r * M.rows r j) * x j)
      = (∑ i, y i * (∑ j, M.eqData i j * x j))
        + ∑ r, z r * (∑ j, M.rows r j * x j) := by
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · calc (∑ j : Fin N, (∑ i : Fin M.meq, y i * M.eqData i j) * x j)
        = ∑ j : Fin N, ∑ i : Fin M.meq, (y i * M.eqData i j) * x j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
      _ = ∑ i : Fin M.meq, ∑ j : Fin N, (y i * M.eqData i j) * x j := Finset.sum_comm
      _ = ∑ i : Fin M.meq, y i * (∑ j : Fin N, M.eqData i j * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  · calc (∑ j : Fin N, (∑ r : Fin K, z r * M.rows r j) * x j)
        = ∑ j : Fin N, ∑ r : Fin K, (z r * M.rows r j) * x j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
      _ = ∑ r : Fin K, ∑ j : Fin N, (z r * M.rows r j) * x j := Finset.sum_comm
      _ = ∑ r : Fin K, z r * (∑ j : Fin N, M.rows r j * x j) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- Exact Farkas soundness for the row-level model: a nonnegative dual
combination of the equality rows (signed `y`) and inequality rows
(nonnegative `z`) whose coefficients are nonnegative and whose dual value is
negative certifies infeasibility. -/
theorem farkas_sound {N K : Nat} (M : RowModel N K) (y : Fin M.meq → ℚ) (z : Fin K → ℚ)
    (hcert : FarkasCert M y z) : ¬ Feasible M := by
  rintro ⟨x, hx, heq, hineq⟩
  obtain ⟨hz, hcoeff, hval⟩ := hcert
  have hnonneg : 0 ≤ ∑ j : Fin N, ((∑ i, y i * M.eqData i j) + ∑ r, z r * M.rows r j) * x j := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hcoeff j) (hx j)
  rw [sum_mul_row_eq M y z x] at hnonneg
  have hsumle : (∑ r : Fin K, z r * (∑ j : Fin N, M.rows r j * x j))
      ≤ ∑ r : Fin K, z r * M.rowUb r := by
    apply Finset.sum_le_sum
    intro r _
    exact mul_le_mul_of_nonneg_left (hineq r) (hz r)
  have h1 : (∑ i : Fin M.meq, y i * (∑ j : Fin N, M.eqData i j * x j))
      = ∑ i : Fin M.meq, y i * M.beq i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [heq i]
  unfold dualValue at hval
  linarith [hnonneg, hsumle, h1, hval]

/-- The Farkas certificate for a violated constant row: the empty equality
dual and dual weight one on the cut row; the dual value equals `slack`. -/
theorem farkas_cut_certificate {N K : Nat} (M : RowModel N K) (slack : ℚ) :
    (∀ r : Fin (K + 1), 0 ≤ lastOne K r) ∧
    CoeffNonneg (M.withCut slack) (fun _ => 0) (lastOne K) ∧
    dualValue (M.withCut slack) (fun _ => 0) (lastOne K) = slack := by
  refine ⟨?_, ?_, ?_⟩
  · intro r; simp only [lastOne]; split_ifs <;> norm_num
  · intro j
    have h1 : (∑ i : Fin (M.withCut slack).meq, (0 : ℚ) * (M.withCut slack).eqData i j) = 0 := by simp
    rw [h1, zero_add]
    have h2 : (∑ r : Fin (K + 1), lastOne K r * (M.withCut slack).rows r j)
        = (M.withCut slack).rows (Fin.last K) j := by
      rw [Fin.sum_univ_castSucc]
      simp [lastOne, RowModel.withCut]
    rw [h2]
    simp [RowModel.withCut]
  · unfold dualValue
    have h1 : (∑ i : Fin (M.withCut slack).meq, (0 : ℚ) * (M.withCut slack).beq i) = 0 := by simp
    rw [h1, zero_add]
    have h2 : (∑ r : Fin (K + 1), lastOne K r * (M.withCut slack).rowUb r)
        = (M.withCut slack).rowUb (Fin.last K) := by
      rw [Fin.sum_univ_castSucc]
      simp [lastOne, RowModel.withCut]
    rw [h2]
    simp [RowModel.withCut]

/-- If the constant row has negative slack, the augmented model is
infeasible, with the exact certificate of dual value one. -/
theorem farkas_cut_infeasible {N K : Nat} (M : RowModel N K) (slack : ℚ) (hneg : slack < 0) :
    ¬ Feasible (M.withCut slack) := by
  apply farkas_sound (M.withCut slack) (y := fun _ => 0) (z := lastOne K)
  obtain ⟨h1, h2, h3⟩ := farkas_cut_certificate M slack
  exact ⟨h1, h2, by rw [h3]; exact hneg⟩

/-- If the constant row has nonnegative slack it is redundant: the feasible
set is unchanged. -/
theorem cut_redundant_of_nonneg {N K : Nat} (M : RowModel N K) (slack : ℚ) (h : 0 ≤ slack) :
    Feasible (M.withCut slack) ↔ Feasible M := by
  constructor
  · rintro ⟨x, hx, heq, hineq⟩
    refine ⟨x, hx, heq, ?_⟩
    intro r
    simpa [RowModel.withCut] using hineq (Fin.castSucc r)
  · rintro ⟨x, hx, heq, hineq⟩
    refine ⟨x, hx, heq, ?_⟩
    intro r
    refine Fin.lastCases (motive := fun r => ∑ j, (M.withCut slack).rows r j * x j ≤
        (M.withCut slack).rowUb r) ?_ ?_ r
    · simp [RowModel.withCut]
      exact h
    · intro r
      simpa [RowModel.withCut] using hineq r

/-- A certificate for the original model extends to the augmented model with
cut weight `z_UG = 0` and the same dual value. -/
theorem farkasCert_withCut_zero {N K : Nat} (M : RowModel N K) (slack : ℚ)
    (y : Fin M.meq → ℚ) (z : Fin K → ℚ) (hcert : FarkasCert M y z) :
    FarkasCert (M.withCut slack) y (extendZero z) ∧
      dualValue (M.withCut slack) y (extendZero z) = dualValue M y z := by
  obtain ⟨hz, hcoeff, hval⟩ := hcert
  have hsumRows : ∀ j : Fin N,
      (∑ r : Fin (K + 1), extendZero z r * (M.withCut slack).rows r j)
        = ∑ r : Fin K, z r * M.rows r j := by
    intro j
    rw [Fin.sum_univ_castSucc]
    simp [extendZero, RowModel.withCut]
  have hsumUb : (∑ r : Fin (K + 1), extendZero z r * (M.withCut slack).rowUb r)
      = ∑ r : Fin K, z r * M.rowUb r := by
    rw [Fin.sum_univ_castSucc]
    simp [extendZero, RowModel.withCut]
  have hvalEq : dualValue (M.withCut slack) y (extendZero z) = dualValue M y z := by
    unfold dualValue
    rw [hsumUb]
    rfl
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro r
      refine Fin.lastCases (motive := fun r => 0 ≤ extendZero z r) ?_ ?_ r
      · simp [extendZero]
      · intro i; simpa [extendZero] using hz i
    · intro j
      have h := hcoeff j
      have h' : (∑ r : Fin (K + 1), extendZero z r * (M.withCut slack).rows r j)
          = ∑ r : Fin K, z r * M.rows r j := hsumRows j
      show 0 ≤ (∑ i, y i * (M.withCut slack).eqData i j)
          + ∑ r : Fin (K + 1), extendZero z r * (M.withCut slack).rows r j
      rw [h']
      exact h
    · rw [hvalEq]; exact hval
  · exact hvalEq

/-! ## Synthetic row and controls -/

/-- Slack of the real row used in the synthetic certificate test:
`(q,m,e,rho,L) = (4,49,5,0,39)`. -/
def syntheticRealSlack : ℤ := (4 - 2) * 49 + 5 + 1 - 0 - 39

theorem synthetic_real_slack : syntheticRealSlack = 65 := by decide

/-- The synthetic cut certificate at slack `-1` has dual value `-1` and the
augmented model is infeasible. -/
theorem synthetic_cut_certificate_value {N K : Nat} (M : RowModel N K) :
    dualValue (M.withCut (-1)) (fun _ => 0) (lastOne K) = -1 := by
  have h := (farkas_cut_certificate M (-1)).2.2
  simpa using h

theorem synthetic_cut_infeasible {N K : Nat} (M : RowModel N K) :
    ¬ Feasible (M.withCut (-1)) :=
  farkas_cut_infeasible M (-1) (by norm_num)

/-! ## Raw signature rows: parser, identities, slack, keys -/

/-- Parsed fields of a raw signature row `L, α_1..α_{q-1}, p_2..p_{q-1},
n, D, δ, α_q, p_q, m, e, ρ, 0, 0` (two trailing marker entries). -/
structure RowFields where
  L : Nat
  alpha : List Nat
  ps : List Nat
  n : Nat
  D : Nat
  delta : Nat
  aq : Nat
  pq : Nat
  m : Nat
  e : Nat
  rho : Nat
  deriving DecidableEq, Repr

/-- Slice a raw row for fixed depth `q`. -/
def parseFields (q : Nat) (r : List Nat) : RowFields :=
  { L := r.getD 0 0
    alpha := (r.drop 1).take (q - 1)
    ps := (r.drop q).take (q - 2)
    n := r.getD (2 * q - 2) 0
    D := r.getD (2 * q - 1) 0
    delta := r.getD (2 * q) 0
    aq := r.getD (2 * q + 1) 0
    pq := r.getD (2 * q + 2) 0
    m := r.getD (2 * q + 3) 0
    e := r.getD (2 * q + 4) 0
    rho := r.getD (2 * q + 5) 0 }

/-- `q + ∑_{i=1}^{q-1} (q-i) α_i` in zero-based list indexing. -/
def RowFields.levelRhs (q : Nat) (f : RowFields) : Nat :=
  q + ((List.range (q - 1)).map (fun k => (q - (k + 1)) * f.alpha.getD k 0)).sum

/-- `α_1 + 1 + ∑_{i=2}^{q-1} p_i` (number of left primitives). -/
def RowFields.nRhs (f : RowFields) : Nat :=
  f.alpha.getD 0 0 + 1 + f.ps.sum

/-- `D = ∑_{i=2}^{q-1} (α_i - p_i)`. -/
def RowFields.dRhs (q : Nat) (f : RowFields) : Nat :=
  ((List.range (q - 2)).map (fun k => f.alpha.getD (k + 1) 0 - f.ps.getD k 0)).sum

/-- `δ = ∑_{i=1}^{q-2} (q-1-i) α_i`. -/
def RowFields.deltaRhs (q : Nat) (f : RowFields) : Nat :=
  ((List.range (q - 2)).map (fun k => (q - 2 - k) * f.alpha.getD k 0)).sum

/-- The full row identity check used by the saved signature data and the
control rows. -/
def RowFields.wellFormed (q L : Nat) (f : RowFields) : Bool :=
  decide (f.alpha.length = q - 1) &&
  decide (f.ps.length = q - 2) &&
  decide (f.L = L) &&
  decide (f.L = f.levelRhs q) &&
  decide (f.m = 1 + f.alpha.sum + f.aq + f.pq) &&
  decide (f.e = f.n + f.pq) &&
  decide (f.n = f.nRhs) &&
  decide (f.D = f.dRhs q) &&
  decide (f.delta = f.deltaRhs q) &&
  decide (f.rho ≤ f.m - 1)

/-- Raw row well-formedness: 16/18/20-column schema with two trailing zero
markers and all level/profile identities. -/
def rawWellFormed (q L : Nat) (r : List Nat) : Bool :=
  decide (r.length = 2 * q + 8) &&
  decide (r.getD (2 * q + 6) 0 = 0) &&
  decide (r.getD (2 * q + 7) 0 = 0) &&
  (parseFields q r).wellFormed q L

/-- Universal slack of a raw row. -/
def rawSlack (q L : Nat) (r : List Nat) : ℤ :=
  let f := parseFields q r
  ((q : ℤ) - 2) * (f.m : ℤ) + (f.e : ℤ) + 1 - (f.rho : ℤ) - (L : ℤ)

lemma rawSlack_eq_ugSlack (q L : Nat) (r : List Nat) :
    rawSlack q L r = ugSlack (q : ℤ) ((parseFields q r).m : ℤ)
      ((parseFields q r).e : ℤ) ((parseFields q r).rho : ℤ) (L : ℤ) := rfl

/-- Boolean detection predicate `slack < 0`. -/
def rawFails (q L : Nat) (r : List Nat) : Bool :=
  decide (rawSlack q L r < 0)

/-- Boolean equality predicate `slack = 0`. -/
def rawZero (q L : Nat) (r : List Nat) : Bool :=
  decide (rawSlack q L r = 0)

/-- The coarse key `(α, p, α_q)` of a raw row. -/
def rawKey (q : Nat) (r : List Nat) : List Nat × List Nat × Nat :=
  ((r.drop 1).take (q - 1), (r.drop q).take (q - 2), r.getD (2 * q + 1) 0)

/-- Minimum slack over a nonempty row list (fold-left `min`). -/
def minSlackList (q L : Nat) : List (List Nat) → Option ℤ
  | [] => none
  | r :: rs => some (rs.foldl (fun acc x => min acc (rawSlack q L x)) (rawSlack q L r))

/-- Maximum slack over a nonempty row list (fold-left `max`). -/
def maxSlackList (q L : Nat) : List (List Nat) → Option ℤ
  | [] => none
  | r :: rs => some (rs.foldl (fun acc x => max acc (rawSlack q L x)) (rawSlack q L r))

/-- `keyOccurs q rows k`: some row of `rows` has key `k`. -/
def keyOccurs (q : Nat) (rows : List (List Nat)) (k : List Nat × List Nat × Nat) : Prop :=
  ∃ r ∈ rows, rawKey q r = k

/-- `keyFails q L rows k`: every row with key `k` has negative slack, so the
key is pruned. -/
def keyFails (q L : Nat) (rows : List (List Nat)) (k : List Nat × List Nat × Nat) : Prop :=
  ∀ r ∈ rows, rawKey q r = k → rawSlack q L r < 0

lemma rawSlack_nonneg_of_countP_zero {q L : Nat} {rows : List (List Nat)}
    (h : rows.countP (rawFails q L) = 0) :
    ∀ r ∈ rows, 0 ≤ rawSlack q L r := by
  intro r hr
  have hf : rawFails q L r = false := by
    have hnot := (List.countP_eq_zero.mp h) r hr
    simpa using hnot
  have hnotlt : ¬ rawSlack q L r < 0 := by
    simpa [rawFails] using hf
  omega

theorem no_key_pruned_of_no_bad_rows {q L : Nat} {rows : List (List Nat)}
    (h : rows.countP (rawFails q L) = 0) :
    ∀ k, keyOccurs q rows k → ¬ keyFails q L rows k := by
  intro k ⟨r, hr, hk⟩ hfail
  have hnonneg := rawSlack_nonneg_of_countP_zero h r hr
  have hneg : rawSlack q L r < 0 := hfail r hr hk
  omega

/-! ## The two control rows -/

/-- Negative control row of `controls_ug.json`: valid formal-row identities
with slack `-5`. -/
def controlNegRow : List Nat :=
  [40, 11, 1, 1, 0, 0, 12, 2, 23, 6, 0, 20, 12, 18, 0, 0]

/-- Positive control row of `controls_ug.json`: minimum-slack `(4,40)` row
with slack `35`. -/
def controlPosRow : List Nat :=
  [40, 2, 5, 20, 2, 0, 5, 23, 9, 38, 0, 66, 5, 63, 0, 0]

theorem control_neg_wellformed : rawWellFormed 4 40 controlNegRow = true := by decide
theorem control_pos_wellformed : rawWellFormed 4 40 controlPosRow = true := by decide
theorem control_neg_slack : rawSlack 4 40 controlNegRow = -5 := by decide
theorem control_pos_slack : rawSlack 4 40 controlPosRow = 35 := by decide
theorem control_neg_detected : rawFails 4 40 controlNegRow = true := by decide
theorem control_pos_accepted : rawFails 4 40 controlPosRow = false := by decide

/-! ## The K12 identity on the 86,400-point grid -/

def k12LHS (a2 a3 a4 p4 rho : ℤ) : ℤ :=
  (4 - 2) * (13 + a2 + a3 + a4 + p4) + (13 + p4) + 1 - rho - (40 + 2 * a2 + a3)

/-- Symbolic K12 identity: the universal slack with
`m = 13 + a2 + a3 + a4 + p4`, `L = 40 + 2 a2 + a3`, `e = 13 + p4`, `q = 4`
equals `a3 + 2 a4 + 3 p4 - rho`. -/
theorem k12_lhs_eq (a2 a3 a4 p4 rho : ℤ) :
    k12LHS a2 a3 a4 p4 rho = a3 + 2 * a4 + 3 * p4 - rho := by
  unfold k12LHS
  ring

def k12GridCheck : Bool :=
  (List.range 15).all fun a2 =>
  (List.range 15).all fun a3 =>
  (List.range 8).all fun a4 =>
  (List.range 4).all fun p4 =>
  (List.range 12).all fun rho =>
    decide (k12LHS (a2 : ℤ) (a3 : ℤ) (a4 : ℤ) (p4 : ℤ) (rho : ℤ) =
      (a3 : ℤ) + 2 * (a4 : ℤ) + 3 * (p4 : ℤ) - (rho : ℤ))

theorem k12_grid_check : k12GridCheck = true := by
  unfold k12GridCheck
  simp [List.all_eq_true, k12_lhs_eq]

def k12GridCount : Nat := 15 * 15 * 8 * 4 * 12

theorem k12_grid_count : k12GridCount = 86400 := by decide

/-- The literal inequality `α3 + 2α4 + 3p4 - rho ≥ 0` does **not** hold on
the full 86,400-point grid: `(0,0,0,0,1)` gives `-1`.  The grid check verifies
the identity of the slack expression, not the inequality at arbitrary grid
points (the inequality holds on the saved data). -/
theorem k12_grid_inequality_false_example :
    k12LHS 0 0 0 0 1 < 0 := by
  unfold k12LHS
  norm_num

/-! ## Generic `List.Forall₂` helpers -/

lemma forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) :
    ∀ a ∈ l₁, ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab htail ih =>
      intro a ha
      cases ha with
      | head => exact ⟨_, by simp, hab⟩
      | tail _ ha' =>
          obtain ⟨b, hb, hr⟩ := ih a ha'
          exact ⟨b, by simp [hb], hr⟩

lemma forall₂_sum_eq {α β : Type*} {R : α → β → Prop} {f : α → Nat} {g : β → Nat}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    (hval : ∀ a b, R a b → f a = g b) :
    (l₁.map f).sum = (l₂.map g).sum := by
  induction h with
  | nil => rfl
  | cons hab htail ih =>
      simp [hval _ _ hab, ih]

lemma forall₂_take {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (n : Nat) :
    List.Forall₂ R (l₁.take n) (l₂.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hab htail ih =>
      cases n with
      | zero => simp
      | succ n =>
          simp only [List.take_succ_cons]
          exact List.Forall₂.cons hab (ih n)

/-! ## Saved K12 cases: conditional nonnegativity certificate -/

/-- A saved K12 concentrated depth-four case `(a2, a3, a4, rho, p4)` (the
auxiliary `de` column is an exact function of `(a2,a3,a4)` and is checked by
the Python bridge). -/
structure K12Case where
  a2 : Nat
  a3 : Nat
  a4 : Nat
  rho : Nat
  p4 : Nat
  deriving DecidableEq, Repr

/-- The K12 cut expression `a3 + 2 a4 + 3 p4 - rho` (equal to the universal
slack by `k12_lhs_eq`). -/
def k12CaseSlack (x : K12Case) : ℤ :=
  (x.a3 : ℤ) + 2 * (x.a4 : ℤ) + 3 * (x.p4 : ℤ) - (x.rho : ℤ)

/-- Boolean failure predicate for a saved K12 case. -/
def k12CaseFails (x : K12Case) : Bool := decide (k12CaseSlack x < 0)

/-- Boolean equality predicate for a saved K12 case. -/
def k12CaseZero (x : K12Case) : Bool := decide (k12CaseSlack x = 0)

/-- Minimum K12 slack over a nonempty case list (fold-left `min`). -/
def k12MinSlack : List K12Case → Option ℤ
  | [] => none
  | x :: xs => some (xs.foldl (fun acc y => min acc (k12CaseSlack y)) (k12CaseSlack x))

/-- Maximum K12 slack over a nonempty case list (fold-left `max`). -/
def k12MaxSlack : List K12Case → Option ℤ
  | [] => none
  | x :: xs => some (xs.foldl (fun acc y => max acc (k12CaseSlack y)) (k12CaseSlack x))

/-- Compact certificate for the two saved K12 case files (`k12_ug.json`). -/
structure K12CellCert where
  kind : String
  cases : Nat
  signatures : Nat
  badCases : Nat
  eqCases : Nat
  minSlack : ℤ
  maxSlack : ℤ
  deriving Repr, DecidableEq

def k12Certificates : List K12CellCert :=
  [ ⟨"forced", 116858, 2037, 0, 0, 555, 845⟩,
    ⟨"nonforced", 348219, 5421, 0, 0, 535, 811⟩ ]

theorem k12Certificates_length : k12Certificates.length = 2 := by decide

theorem k12Certificates_all_bad_zero :
    k12Certificates.all (fun c => c.badCases == 0) = true := by decide

theorem k12Certificates_all_min_positive :
    k12Certificates.all (fun c => decide (0 < c.minSlack)) = true := by decide

theorem k12Certificates_total_cases :
    (k12Certificates.map K12CellCert.cases).sum = 465077 := by decide

theorem k12Certificates_total_signatures :
    (k12Certificates.map K12CellCert.signatures).sum = 7458 := by decide

/-- Summary matching predicate for one saved K12 case file. -/
def K12SummaryMatches (cs : List K12Case) (c : K12CellCert) : Prop :=
  cs.length = c.cases ∧
  (cs.map (fun x => (x.a2, x.a3, x.a4))).eraseDups.length = c.signatures ∧
  cs.countP k12CaseFails = c.badCases ∧
  cs.countP k12CaseZero = c.eqCases ∧
  k12MinSlack cs = some c.minSlack ∧
  k12MaxSlack cs = some c.maxSlack

/-- One saved K12 file (kind + cases). -/
structure K12SavedCell where
  kind : String
  cases : List K12Case

def K12CellMatches (d : K12SavedCell) (c : K12CellCert) : Prop :=
  d.kind = c.kind ∧ K12SummaryMatches d.cases c

/-- Bridge predicate for the saved K12 files (verified externally by
`verify_lp31.py` against the SHA-256 pinned data). -/
def K12DataMatches (data : List K12SavedCell) : Prop :=
  List.Forall₂ K12CellMatches data k12Certificates

/-- Saved K12 nonnegativity, conditional on `K12DataMatches`: every saved K12
case has nonnegative cut value `a3 + 2a4 + 3p4 - rho`, no case is pruned,
and the total case/signature counts are `465077`/`7458`. -/
theorem k12_saved_data_nonneg (data : List K12SavedCell)
    (hbridge : K12DataMatches data) :
    (∀ d ∈ data, ∀ x ∈ d.cases, 0 ≤ k12CaseSlack x) ∧
    (∀ d ∈ data, d.cases.countP k12CaseFails = 0) ∧
    (data.map (fun d => d.cases.length)).sum = 465077 ∧
    (data.map (fun d => (d.cases.map (fun x => (x.a2, x.a3, x.a4))).eraseDups.length)).sum = 7458 := by
  have hbad : ∀ c ∈ k12Certificates, c.badCases = 0 := by
    intro c hc
    have h := (List.all_eq_true.mp k12Certificates_all_bad_zero) c hc
    simpa using h
  have hzero : ∀ d ∈ data, d.cases.countP k12CaseFails = 0 := by
    intro d hd
    obtain ⟨c, hc, hmatch⟩ := forall₂_exists_right hbridge d hd
    obtain ⟨_, _, hbadc, _, _, _⟩ := hmatch.2
    rw [hbadc, hbad c hc]
  have hnonneg : ∀ d ∈ data, ∀ x ∈ d.cases, 0 ≤ k12CaseSlack x := by
    intro d hd x hx
    have h := (List.countP_eq_zero.mp (hzero d hd)) x hx
    have hnot : ¬ k12CaseSlack x < 0 := by
      simpa [k12CaseFails] using h
    omega
  have hlen : ∀ d c, K12CellMatches d c → d.cases.length = c.cases := by
    intro d c h; exact h.2.1
  have hsig : ∀ d c, K12CellMatches d c →
      (d.cases.map (fun x => (x.a2, x.a3, x.a4))).eraseDups.length = c.signatures := by
    intro d c h; exact h.2.2.1
  have hsumRows : (data.map (fun d => d.cases.length)).sum = 465077 := by
    rw [forall₂_sum_eq hbridge hlen]
    exact k12Certificates_total_cases
  have hsumSigs :
      (data.map (fun d => (d.cases.map (fun x => (x.a2, x.a3, x.a4))).eraseDups.length)).sum = 7458 := by
    rw [forall₂_sum_eq hbridge hsig]
    exact k12Certificates_total_signatures
  exact ⟨hnonneg, hzero, hsumRows, hsumSigs⟩

/-! ## Compact certificate for the saved LP/sharp/width row files -/

structure LpCellCert where
  name : String
  q : Nat
  L : Nat
  rows : Nat
  keys : Nat
  badRows : Nat
  eqRows : Nat
  minSlack : ℤ
  maxSlack : ℤ
  deriving Repr, DecidableEq

/-- The compact certificate of the 8 LP/sharp/width row files and the
`(5,38)` historical residual chunks 159--928 of `lp_integration_ug.json`.
Every field is recomputed by `research/formalization-paper31/verify_lp31.py`
from the SHA-256 pinned row files. -/
def lpFileCertificates : List LpCellCert :=
  [ ⟨"q4_L39_lp_surv", 4, 39, 11881, 838, 0, 0, 65, 329⟩,
    ⟨"q4_L39_sharp_feas", 4, 39, 6702, 564, 0, 0, 65, 260⟩,
    ⟨"q4_L39_width_feas", 4, 39, 2733, 302, 0, 0, 65, 260⟩,
    ⟨"q5_L38_lp_surv", 5, 38, 56258, 3464, 0, 0, 65, 280⟩,
    ⟨"q5_L38_sharp_feas", 5, 38, 39858, 2813, 0, 0, 65, 280⟩,
    ⟨"q5_L38_width_feas", 5, 38, 30425, 2373, 0, 0, 65, 280⟩,
    ⟨"q6_L41_lp_surv", 6, 41, 136837, 7934, 0, 0, 90, 274⟩,
    ⟨"q6_L41_width_feas", 6, 41, 66668, 5219, 0, 0, 90, 248⟩,
    ⟨"q5_L38_residual_159_928", 5, 38, 19250, 1569, 0, 0, 69, 249⟩ ]

theorem lp_certificates_length : lpFileCertificates.length = 9 := by decide

theorem lp_certificates_all_bad_zero :
    lpFileCertificates.all (fun c => c.badRows == 0) = true := by decide

theorem lp_certificates_all_eq_zero :
    lpFileCertificates.all (fun c => c.eqRows == 0) = true := by decide

theorem lp_certificates_all_min_positive :
    lpFileCertificates.all (fun c => decide (0 < c.minSlack)) = true := by decide

theorem lp_certificates_all_rows_positive :
    lpFileCertificates.all (fun c => decide (0 < c.rows)) = true := by decide

theorem lp_certificates_all_keys_positive :
    lpFileCertificates.all (fun c => decide (0 < c.keys)) = true := by decide

theorem lp_certificates_total_rows :
    (lpFileCertificates.map LpCellCert.rows).sum = 370612 := by decide

theorem lp_certificates_total_keys :
    (lpFileCertificates.map LpCellCert.keys).sum = 25076 := by decide

theorem lp_certificates_cells_total_rows :
    ((lpFileCertificates.take 8).map LpCellCert.rows).sum = 351362 := by decide

theorem lp_certificates_cells_total_keys :
    ((lpFileCertificates.take 8).map LpCellCert.keys).sum = 23507 := by decide

theorem lp_certificates_names_nodup :
    (lpFileCertificates.map LpCellCert.name).Nodup := by decide

/-- Summary matching predicate for one saved cell: all counts, the key count
and the exact min/max slacks. -/
def LpCellMatch (q L : Nat) (rows : List (List Nat)) (c : LpCellCert) : Prop :=
  rows.length = c.rows ∧
  (rows.map (rawKey q)).eraseDups.length = c.keys ∧
  rows.countP (rawFails q L) = c.badRows ∧
  rows.countP (rawZero q L) = c.eqRows ∧
  minSlackList q L rows = some c.minSlack ∧
  maxSlackList q L rows = some c.maxSlack

/-- Core no-pruning theorem for one cell: if the rows match a certificate
with `badRows = 0`, no row fails the cut and no key is pruned. -/
theorem lp_cell_no_pruning {q L : Nat} {rows : List (List Nat)} {c : LpCellCert}
    (hmatch : LpCellMatch q L rows c) (hbad : c.badRows = 0) :
    rows.countP (rawFails q L) = 0 ∧
      ∀ k, keyOccurs q rows k → ¬ keyFails q L rows k := by
  obtain ⟨_, _, hbadRows, _, _, _⟩ := hmatch
  have hzero : rows.countP (rawFails q L) = 0 := by
    rw [hbadRows, hbad]
  exact ⟨hzero, no_key_pruned_of_no_bad_rows hzero⟩

/-- A saved cell together with its row list. -/
structure LpSavedCell where
  name : String
  q : Nat
  L : Nat
  rows : List (List Nat)

def LpCellMatches (d : LpSavedCell) (c : LpCellCert) : Prop :=
  d.name = c.name ∧ d.q = c.q ∧ d.L = c.L ∧ LpCellMatch d.q d.L d.rows c

/-- The bridge predicate: the saved data (as a list of cells) matches the
compact certificate.  It is verified externally by `verify_lp31.py` against
the SHA-256 pinned row files; in Lean it is an explicit hypothesis. -/
def SavedDataMatches (data : List LpSavedCell) : Prop :=
  List.Forall₂ LpCellMatches data lpFileCertificates

/-- Saved-data no-pruning theorem, conditional on the exact bridge predicate
`SavedDataMatches data`: all rows survive the cut, no key is pruned, and the
row/key totals are `370612`/`25076` (`351362`/`23507` on the 8 LP/sharp/width
cells alone). -/
theorem lp_saved_data_no_pruning (data : List LpSavedCell)
    (hbridge : SavedDataMatches data) :
    (∀ d ∈ data, d.rows.countP (rawFails d.q d.L) = 0) ∧
    (∀ d ∈ data, ∀ k, keyOccurs d.q d.rows k → ¬ keyFails d.q d.L d.rows k) ∧
    (data.map (fun d => d.rows.length)).sum = 370612 ∧
    (data.map (fun d => (d.rows.map (rawKey d.q)).eraseDups.length)).sum = 25076 ∧
    ((data.take 8).map (fun d => d.rows.length)).sum = 351362 ∧
    ((data.take 8).map (fun d => (d.rows.map (rawKey d.q)).eraseDups.length)).sum = 23507 := by
  have hbad : ∀ c ∈ lpFileCertificates, c.badRows = 0 := by
    intro c hc
    have h := (List.all_eq_true.mp lp_certificates_all_bad_zero) c hc
    simpa using h
  have hnoRow : ∀ d ∈ data, d.rows.countP (rawFails d.q d.L) = 0 := by
    intro d hd
    obtain ⟨c, hc, hmatch⟩ := forall₂_exists_right hbridge d hd
    exact (lp_cell_no_pruning hmatch.2.2.2 (hbad c hc)).1
  have hnoKey : ∀ d ∈ data, ∀ k, keyOccurs d.q d.rows k → ¬ keyFails d.q d.L d.rows k := by
    intro d hd k hk
    obtain ⟨c, hc, hmatch⟩ := forall₂_exists_right hbridge d hd
    exact (lp_cell_no_pruning hmatch.2.2.2 (hbad c hc)).2 k hk
  have hlenEq : ∀ d c, LpCellMatches d c → d.rows.length = c.rows := by
    intro d c h; exact h.2.2.2.1
  have hkeyEq : ∀ d c, LpCellMatches d c → (d.rows.map (rawKey d.q)).eraseDups.length = c.keys := by
    intro d c h; exact h.2.2.2.2.1
  have hsumRows : (data.map (fun d => d.rows.length)).sum = 370612 := by
    rw [forall₂_sum_eq hbridge hlenEq]
    exact lp_certificates_total_rows
  have hsumKeys : (data.map (fun d => (d.rows.map (rawKey d.q)).eraseDups.length)).sum = 25076 := by
    rw [forall₂_sum_eq hbridge hkeyEq]
    exact lp_certificates_total_keys
  have htake := forall₂_take hbridge 8
  have hsumRows8 : ((data.take 8).map (fun d => d.rows.length)).sum = 351362 := by
    rw [forall₂_sum_eq htake hlenEq]
    exact lp_certificates_cells_total_rows
  have hsumKeys8 :
      ((data.take 8).map (fun d => (d.rows.map (rawKey d.q)).eraseDups.length)).sum = 23507 := by
    rw [forall₂_sum_eq htake hkeyEq]
    exact lp_certificates_cells_total_keys
  exact ⟨hnoRow, hnoKey, hsumRows, hsumKeys, hsumRows8, hsumKeys8⟩

/-! ## Link to `Paper31.FormalRow` (`def:formal-row`) -/

/-- The `Paper31.FormalRow.slack` of `def:formal-row` is the same integer
expression `(q-2)m + e + 1 - rho - L`. -/
lemma formalRow_slack_eq_ugSlack (R : Paper31.FormalRow) :
    R.slack = ugSlack (R.q : ℤ) (R.m : ℤ) (R.e : ℤ) (R.rho : ℤ) (R.L : ℤ) := by
  unfold ugSlack Paper31.FormalRow.slack
  rfl

/-- The cut form `c - L - 2m + e + 1` of `Paper31.FormalRow.slack`. -/
lemma formalRow_slack_conductor_form (R : Paper31.FormalRow) :
    R.slack = R.c - (R.L : ℤ) - 2 * (R.m : ℤ) + (R.e : ℤ) + 1 :=
  R.slack_eq_c

/-! ## Direct Kunz vectors and Theorem `thm:universal-counting` -/

/-- Universal slack of a numerical semigroup in series notation. -/
noncomputable def nsSlack (S : NS) : ℤ :=
  ugSlack (S.q : ℤ) (S.mult : ℤ) (S.embeddingDim : ℤ) (S.rho : ℤ) (S.L.card : ℤ)

/-- `cor:series-form`: `nsSlack S = g - (2m - e - 1)`. -/
lemma nsSlack_eq_genus_sub (S : NS) :
    nsSlack S = (S.genus : ℤ) - ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) := by
  have h := (Paper31.cor_series_form S).1
  unfold nsSlack ugSlack
  exact h.symm

/-- Every numerical semigroup has nonnegative universal slack (Theorem
`thm:universal-counting` via `cor:series-form`). -/
theorem nsSlack_nonneg (S : NS) : 0 ≤ nsSlack S := by
  have hm2 := Paper31.two_le_mult S
  have hcount := (Paper31.thm_universal_counting S hm2).2.1
  have hcast : ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) ≤ (S.genus : ℤ) := by
    exact_mod_cast hcount
  rw [nsSlack_eq_genus_sub S]
  linarith

/-- **Direct Kunz search:** every valid Kunz vector belongs to a true
numerical semigroup (`Paper30Census.nsOfCode`), so the universal cut holds
and no valid vector is removed. -/
theorem kunz_cut_nonneg (m : Nat) (k : List Nat)
    (hk : Paper30Census.IsKunzList m k) :
    0 ≤ nsSlack (Paper30Census.nsOfCode m k hk) :=
  nsSlack_nonneg _

/-- Boolean acceptance form of `kunz_cut_nonneg`. -/
noncomputable def cutAcceptsNS (S : NS) : Bool := decide (0 ≤ nsSlack S)

theorem kunz_cut_accepted (m : Nat) (k : List Nat)
    (hk : Paper30Census.IsKunzList m k) :
    cutAcceptsNS (Paper30Census.nsOfCode m k hk) = true := by
  simp [cutAcceptsNS, kunz_cut_nonneg m k hk]

/-- Census-format version: every valid Kunz code (`validKunz m k = true`)
satisfies the universal cut. -/
theorem validKunz_cut_nonneg {m : Nat} {k : List Nat}
    (hv : Paper30Census.validKunz m k = true) :
    0 ≤ nsSlack (Paper30Census.nsOfCode m k
      ((Paper30Census.validKunz_eq_true_iff m k).mp hv).1) :=
  kunz_cut_nonneg m k _

/-! ## `prop:lp-integration` -/

/-- Signature-relaxation cut: the displayed integer inequality in the
integer entries `m, e, rho, L` for depth `q`. -/
theorem signature_cut_inequality :
    (∀ q m e rho L : ℤ, ugSlack q m e rho L = (q - 2) * m + e + 1 - rho - L) ∧
    (∀ R : Paper31.FormalRow,
        R.slack = ugSlack (R.q : ℤ) (R.m : ℤ) (R.e : ℤ) (R.rho : ℤ) (R.L : ℤ)) ∧
    (∀ q m e rho L : ℤ, ugSlack q m e rho L = (q * m - rho) - L - 2 * m + e + 1) :=
  ⟨fun _ _ _ _ _ => rfl, formalRow_slack_eq_ugSlack, ugSlack_eq_conductor_form⟩

/-- Row-level sharpened-window / width models: the cut is a constant row;
violation is certified by the exact Farkas certificate with dual value one;
for nonnegative slack the cut is redundant and existing certificates extend
with `z_UG = 0`. -/
theorem row_model_cut_theory :
    (∀ (N K : Nat) (M : RowModel N K) (slack : ℚ), slack < 0 → ¬ Feasible (M.withCut slack)) ∧
    (∀ (N K : Nat) (M : RowModel N K) (slack : ℚ), 0 ≤ slack →
        (Feasible (M.withCut slack) ↔ Feasible M)) ∧
    (∀ (N K : Nat) (M : RowModel N K) (slack : ℚ),
        (∀ r : Fin (K + 1), 0 ≤ lastOne K r) ∧
        CoeffNonneg (M.withCut slack) (fun _ => 0) (lastOne K) ∧
        dualValue (M.withCut slack) (fun _ => 0) (lastOne K) = slack) ∧
    (∀ (N K : Nat) (M : RowModel N K) (slack : ℚ) (y : Fin M.meq → ℚ) (z : Fin K → ℚ),
        FarkasCert M y z →
          FarkasCert (M.withCut slack) y (extendZero z) ∧
          dualValue (M.withCut slack) y (extendZero z) = dualValue M y z) :=
  ⟨fun _ _ M slack h => farkas_cut_infeasible M slack h,
   fun _ _ M slack h => cut_redundant_of_nonneg M slack h,
   fun _ _ M slack => farkas_cut_certificate M slack,
   fun _ _ M slack y z h => farkasCert_withCut_zero M slack y z h⟩

/-- The synthetic row certificate: dual value `-1` at synthetic slack `-1`
and the real row of the test has slack `65`. -/
theorem synthetic_row_certificate :
    (∀ (N K : Nat) (M : RowModel N K),
        dualValue (M.withCut (-1)) (fun _ => 0) (lastOne K) = -1 ∧
        ¬ Feasible (M.withCut (-1))) ∧
    syntheticRealSlack = 65 :=
  ⟨fun _ _ M => ⟨synthetic_cut_certificate_value M, synthetic_cut_infeasible M⟩,
   synthetic_real_slack⟩

/-- The two control rows of `controls_ug.json`, checked in the kernel. -/
theorem controls_arithmetic :
    rawWellFormed 4 40 controlNegRow = true ∧
    rawSlack 4 40 controlNegRow = -5 ∧
    rawFails 4 40 controlNegRow = true ∧
    rawWellFormed 4 40 controlPosRow = true ∧
    rawSlack 4 40 controlPosRow = 35 ∧
    rawFails 4 40 controlPosRow = false :=
  ⟨control_neg_wellformed, control_neg_slack, control_neg_detected,
   control_pos_wellformed, control_pos_slack, control_pos_accepted⟩

/-- The K12 slack identity on the whole 86,400-point grid, plus the exact
grid count and an explicit negative grid point showing the difference
between the identity and the literal inequality. -/
theorem k12_grid :
    (∀ a2 a3 a4 p4 rho : ℤ,
        k12LHS a2 a3 a4 p4 rho = a3 + 2 * a4 + 3 * p4 - rho) ∧
    k12GridCheck = true ∧
    k12GridCount = 86400 ∧
    k12LHS 0 0 0 0 1 < 0 :=
  ⟨k12_lhs_eq, k12_grid_check, k12_grid_count, k12_grid_inequality_false_example⟩

/-- Compact-certificate control: the certificate table has 9 entries, all
`badRows = 0`, all `eqRows = 0`, positive min slacks, and exact totals. -/
theorem lp_certificate_checks :
    lpFileCertificates.length = 9 ∧
    lpFileCertificates.all (fun c => c.badRows == 0) = true ∧
    lpFileCertificates.all (fun c => c.eqRows == 0) = true ∧
    lpFileCertificates.all (fun c => decide (0 < c.minSlack)) = true ∧
    (lpFileCertificates.map LpCellCert.rows).sum = 370612 ∧
    (lpFileCertificates.map LpCellCert.keys).sum = 25076 ∧
    ((lpFileCertificates.take 8).map LpCellCert.rows).sum = 351362 ∧
    ((lpFileCertificates.take 8).map LpCellCert.keys).sum = 23507 :=
  ⟨lp_certificates_length, lp_certificates_all_bad_zero,
   lp_certificates_all_eq_zero, lp_certificates_all_min_positive,
   lp_certificates_total_rows, lp_certificates_total_keys,
   lp_certificates_cells_total_rows, lp_certificates_cells_total_keys⟩

/-- The bundled statement of `prop:lp-integration`: all clauses proved in
Lean (the saved-data clause is conditional on the exact bridge predicate
`SavedDataMatches`, whose antecedent is certified externally by
`verify_lp31.py` on the SHA-256 pinned row files). -/
structure LPIntegrationStatement : Prop where
  /-- Signature relaxation: the cut is the integer inequality
  `(q-2)m + e + 1 - rho - L ≥ 0`. -/
  signature_inequality :
    ∀ q m e rho L : ℤ, ugSlack q m e rho L = (q - 2) * m + e + 1 - rho - L
  /-- `def:formal-row` slack equals the same integer expression. -/
  formal_row_slack :
    ∀ R : Paper31.FormalRow,
      R.slack = ugSlack (R.q : ℤ) (R.m : ℤ) (R.e : ℤ) (R.rho : ℤ) (R.L : ℤ)
  /-- Signature relaxation non-removal criterion: if every row survives the
  cut, filtering by the cut keeps every row and no occurring key is pruned. -/
  signature_no_removal :
    ∀ {α β : Type*} (slack : α → ℤ) (key : α → β) (rows : List α),
      (∀ r ∈ rows, 0 ≤ slack r) →
        rows.filter (fun r => decide (0 ≤ slack r)) = rows ∧
        (∀ k : β, (∃ r ∈ rows, key r = k) →
          ∃ r ∈ rows, key r = k ∧ 0 ≤ slack r)
  /-- Row-level model: negative constant-row slack makes the model
  infeasible (exact Farkas certificate with dual value one). -/
  row_model_violation :
    ∀ (N K : Nat) (M : RowModel N K) (slack : ℚ),
      slack < 0 → ¬ Feasible (M.withCut slack)
  /-- Row-level model: nonnegative constant-row slack is redundant. -/
  row_model_redundant :
    ∀ (N K : Nat) (M : RowModel N K) (slack : ℚ),
      0 ≤ slack → (Feasible (M.withCut slack) ↔ Feasible M)
  /-- Row-level model: the exact one-row Farkas certificate has dual value
  `slack` on the cut row (`z_UG = 1`, zero equality dual). -/
  row_model_certificate :
    ∀ (N K : Nat) (M : RowModel N K) (slack : ℚ),
      (∀ r : Fin (K + 1), 0 ≤ lastOne K r) ∧
      CoeffNonneg (M.withCut slack) (fun _ => 0) (lastOne K) ∧
      dualValue (M.withCut slack) (fun _ => 0) (lastOne K) = slack
  /-- Row-level model: existing certificates transfer with `z_UG = 0` and
  unchanged dual value. -/
  row_model_transfer :
    ∀ (N K : Nat) (M : RowModel N K) (slack : ℚ) (y : Fin M.meq → ℚ) (z : Fin K → ℚ),
      FarkasCert M y z →
        FarkasCert (M.withCut slack) y (extendZero z) ∧
        dualValue (M.withCut slack) y (extendZero z) = dualValue M y z
  /-- Synthetic row certificate at slack `-1` (dual value `-1`) and real
  row slack `65`. -/
  synthetic_row :
    (∀ (N K : Nat) (M : RowModel N K),
      dualValue (M.withCut (-1)) (fun _ => 0) (lastOne K) = -1 ∧
      ¬ Feasible (M.withCut (-1))) ∧
    syntheticRealSlack = 65
  /-- Negative control row (valid identities, slack `-5`, detected). -/
  negative_control :
    rawWellFormed 4 40 controlNegRow = true ∧
    rawSlack 4 40 controlNegRow = -5 ∧
    rawFails 4 40 controlNegRow = true
  /-- Positive control row (valid identities, slack `35`, accepted). -/
  positive_control :
    rawWellFormed 4 40 controlPosRow = true ∧
    rawSlack 4 40 controlPosRow = 35 ∧
    rawFails 4 40 controlPosRow = false
  /-- The K12 identity on the full 86,400-point grid, its Bool check and
  grid count, and an explicit negative grid point of the literal
  inequality. -/
  k12_identity :
    (∀ a2 a3 a4 p4 rho : ℤ,
      k12LHS a2 a3 a4 p4 rho = a3 + 2 * a4 + 3 * p4 - rho) ∧
    k12GridCheck = true ∧
    k12GridCount = 86400 ∧
    k12LHS 0 0 0 0 1 < 0
  /-- Saved K12 data nonnegativity, conditional on the compact certificate
  bridge `K12DataMatches`. -/
  k12_saved_data_nonneg :
    ∀ data : List K12SavedCell, K12DataMatches data →
      (∀ d ∈ data, ∀ x ∈ d.cases, 0 ≤ k12CaseSlack x) ∧
      (∀ d ∈ data, d.cases.countP k12CaseFails = 0) ∧
      (data.map (fun d => d.cases.length)).sum = 465077 ∧
      (data.map (fun d => (d.cases.map (fun x => (x.a2, x.a3, x.a4))).eraseDups.length)).sum = 7458
  /-- Direct Kunz vectors satisfy the universal cut by Theorem
  `thm:universal-counting`. -/
  kunz_bound :
    ∀ (m : Nat) (k : List Nat) (hk : Paper30Census.IsKunzList m k),
      0 ≤ nsSlack (Paper30Census.nsOfCode m k hk)
  /-- Compact certificate checks for the 8 saved LP/sharp/width files and
  the `(5,38)` historical residual. -/
  certificate_checks :
    lpFileCertificates.length = 9 ∧
    lpFileCertificates.all (fun c => c.badRows == 0) = true ∧
    lpFileCertificates.all (fun c => c.eqRows == 0) = true ∧
    lpFileCertificates.all (fun c => decide (0 < c.minSlack)) = true ∧
    (lpFileCertificates.map LpCellCert.rows).sum = 370612 ∧
    (lpFileCertificates.map LpCellCert.keys).sum = 25076 ∧
    ((lpFileCertificates.take 8).map LpCellCert.rows).sum = 351362 ∧
    ((lpFileCertificates.take 8).map LpCellCert.keys).sum = 23507
  /-- Saved-data no-removal/no-pruning theorem conditional on the exact
  bridge predicate `SavedDataMatches`. -/
  saved_data_no_pruning :
    ∀ data : List LpSavedCell, SavedDataMatches data →
      (∀ d ∈ data, d.rows.countP (rawFails d.q d.L) = 0) ∧
      (∀ d ∈ data, ∀ k, keyOccurs d.q d.rows k → ¬ keyFails d.q d.L d.rows k) ∧
      (data.map (fun d => d.rows.length)).sum = 370612 ∧
      (data.map (fun d => (d.rows.map (rawKey d.q)).eraseDups.length)).sum = 25076 ∧
      ((data.take 8).map (fun d => d.rows.length)).sum = 351362 ∧
      ((data.take 8).map (fun d => (d.rows.map (rawKey d.q)).eraseDups.length)).sum = 23507

/-- `prop:lp-integration` of Paper 31, assembled from the proved
components. -/
theorem prop_lp_integration : LPIntegrationStatement where
  signature_inequality := fun q m e rho L => rfl
  formal_row_slack := formalRow_slack_eq_ugSlack
  signature_no_removal := by
    intro α β slack key rows h
    exact ⟨signature_filter_eq_self slack rows h, signature_no_key_pruned slack key rows h⟩
  row_model_violation := fun N K M slack h => farkas_cut_infeasible M slack h
  row_model_redundant := fun N K M slack h => cut_redundant_of_nonneg M slack h
  row_model_certificate := fun N K M slack => farkas_cut_certificate M slack
  row_model_transfer := fun N K M slack y z h => farkasCert_withCut_zero M slack y z h
  synthetic_row := ⟨fun N K M =>
      ⟨synthetic_cut_certificate_value M, synthetic_cut_infeasible M⟩,
    synthetic_real_slack⟩
  negative_control := ⟨control_neg_wellformed, control_neg_slack, control_neg_detected⟩
  positive_control := ⟨control_pos_wellformed, control_pos_slack, control_pos_accepted⟩
  k12_identity := ⟨k12_lhs_eq, k12_grid_check, k12_grid_count,
    k12_grid_inequality_false_example⟩
  k12_saved_data_nonneg := fun data hbridge => k12_saved_data_nonneg data hbridge
  kunz_bound := fun m k hk => kunz_cut_nonneg m k hk
  certificate_checks := ⟨lp_certificates_length, lp_certificates_all_bad_zero,
    lp_certificates_all_eq_zero, lp_certificates_all_min_positive,
    lp_certificates_total_rows, lp_certificates_total_keys,
    lp_certificates_cells_total_rows, lp_certificates_cells_total_keys⟩
  saved_data_no_pruning := fun data hbridge => lp_saved_data_no_pruning data hbridge

end Paper31LP

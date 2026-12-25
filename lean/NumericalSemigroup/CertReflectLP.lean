import NumericalSemigroup.CertReflect
import NumericalSemigroup.RationalLP

/-!
# LP weak-duality bridge for the exact integer-scaled checker

This file connects the generic Boolean reflection layer `CertReflect` to the
accepted rational weak-duality module `NumericalSemigroup.RationalLP`.  It
turns a kernel-accepted integer-scaled dense or sparse dual certificate into a
`ℚ`-valued weak-duality bound for the corresponding list-encoded LP.

Nothing here is specific to `q = 6` or `q = 7`, and no semigroup model or
open-cell rounding is formalized here: those stay in the soundness modules.
The purpose is to give certificate modules and soundness proofs one common
bridge: `Bool` checker true → `RationalLP.DualFeasible` →
`RationalLP.dual_bound_of_scaled_certificate`.
-/

namespace CertReflect

open scoped BigOperators

/-! ## 1. Casting list-encoded integer LP data to `ℚ` -/

/-- Cast the list-encoded matrix `A` (rows `0..A.length-1`, columns
`0..N-1`) to a `Fin`-indexed rational matrix. -/
def ratMatrix (A : List (List ℤ)) (N : Nat) : Fin A.length → Fin N → ℚ :=
  fun i k => ((denseEntry A i.val k.val : ℤ) : ℚ)

/-- Cast a list-encoded right-hand side (or cost vector) to a `Fin`-indexed
rational vector of the requested length. -/
def ratVec (v : List ℤ) (N : Nat) : Fin N → ℚ :=
  fun i => ((v.getD i.val 0 : ℤ) : ℚ)

/-! ## 2. Dense scaled certificate implies rational dual feasibility -/

/-- A passing dense integer-scaled checker yields a rational dual-feasible
vector `w / L` for the cast LP. -/
theorem checkDenseDual_dualFeasible (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (w : List ℤ) (h : checkDenseDual A c L w = true) :
    RationalLP.DualFeasible (ratMatrix A c.length) (ratVec c c.length)
      (fun i : Fin A.length => ((w.getD i.val 0 : ℤ) : ℚ) / (L : ℚ)) := by
  -- Extract the integer-scaled specification.
  obtain ⟨hL, hlen, hnonpos, hcols⟩ := checkDenseDual_sound_rat A c L w h
  -- The two parts of `RationalLP.DualFeasible`.
  refine RationalLP.dual_feasible_of_common_denominator
    (ratMatrix A c.length) (ratVec c c.length) L hL
    (fun i : Fin A.length => w.getD i.val 0) ?_ ?_
  · -- Nonpositivity of the scaled numerators.
    intro i
    exact hnonpos i.val i.isLt
  · -- The scaled column inequalities are exactly the checker's columns.
    intro k
    have hk := hcols k.val k.isLt
    simpa [ratMatrix, ratVec] using hk

/-- Rational column inequalities extracted from a semantic dense
`DenseDualFeasible` predicate. -/
theorem denseDualFeasible_rat_cols (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (w : List ℤ) (h : DenseDualFeasible A c L w) :
    ∀ k, k < c.length →
      (∑ i : Fin A.length,
          ((w.getD i.val 0 : ℤ) : ℚ) * ((denseEntry A i.val k : ℤ) : ℚ))
        ≤ (L : ℚ) * ((c.getD k 0 : ℤ) : ℚ) := by
  -- Unpack the semantic predicate and cast the integer inequality per column.
  obtain ⟨hL, hlen, hnonpos, hcols⟩ := h
  intro k hk
  have hle : (denseLHS A w k : ℚ) ≤ ((L * c.getD k 0 : ℤ) : ℚ) := by
    exact_mod_cast hcols k hk
  have hcast : (denseLHS A w k : ℚ)
      = ∑ i : Fin A.length,
          ((w.getD i.val 0 : ℤ) : ℚ) * ((denseEntry A i.val k : ℤ) : ℚ) := by
    unfold denseLHS
    rw [sumRange_int_cast]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rfl
  rw [hcast] at hle
  simpa using hle

/-- A semantic `DenseDualFeasible` certificate gives a rational
`RationalLP.DualFeasible` vector `w / L`. -/
theorem denseDualFeasible_to_dualFeasible (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (w : List ℤ) (h : DenseDualFeasible A c L w) :
    RationalLP.DualFeasible (ratMatrix A c.length) (ratVec c c.length)
      (fun i : Fin A.length => ((w.getD i.val 0 : ℤ) : ℚ) / (L : ℚ)) := by
  -- Unpack positivity, length and nonpositivity.
  obtain ⟨hL, hlen, hnonpos, hcols⟩ := h
  -- Apply the denominator-clearing dual-feasibility constructor.
  refine RationalLP.dual_feasible_of_common_denominator
    (ratMatrix A c.length) (ratVec c c.length) L hL
    (fun i : Fin A.length => w.getD i.val 0) ?_ ?_
  · intro i
    exact hnonpos i.val i.isLt
  · intro k
    have hk := denseDualFeasible_rat_cols A c L w ⟨hL, hlen, hnonpos, hcols⟩
      k.val k.isLt
    simpa [ratMatrix, ratVec] using hk

/-- Weak-duality lower bound from a semantic `DenseDualFeasible` certificate,
without invoking the Boolean checker. -/
theorem denseDualFeasible_weak_duality
    (A : List (List ℤ)) (b c : List ℤ) (L : Nat) (w : List ℤ)
    (hcert : DenseDualFeasible A c L w)
    (x : Fin c.length → ℚ)
    (hx : RationalLP.PrimalFeasible (ratMatrix A c.length) (ratVec b A.length) x) :
    (∑ i : Fin A.length,
        ((w.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ)) / (L : ℚ)
      ≤ RationalLP.dot (ratVec c c.length) x := by
  -- Extract the integer data and the nonpositivity/column facts.
  obtain ⟨hL, hlen, hnonpos, hcols⟩ := hcert
  -- Rational scaled column inequalities.
  have hAty : ∀ k : Fin c.length,
      (∑ i : Fin A.length,
          ((w.getD i.val 0 : ℤ) : ℚ) * ratMatrix A c.length i k)
        ≤ (L : ℚ) * ratVec c c.length k := by
    intro k
    have hk := denseDualFeasible_rat_cols A c L w
      ⟨hL, hlen, hnonpos, hcols⟩ k.val k.isLt
    simpa [ratMatrix, ratVec] using hk
  -- Apply `RationalLP.dual_bound_of_scaled_certificate`.
  have hb := RationalLP.dual_bound_of_scaled_certificate
    (ratMatrix A c.length) (ratVec b A.length) (ratVec c c.length) 0 L hL
    (fun i : Fin A.length => w.getD i.val 0)
    (fun i => hnonpos i.val i.isLt) hAty x hx
  simpa [ratVec, RationalLP.dot] using hb

/-! ## 3. Dense and sparse weak-duality bounds -/

/-- Weak-duality lower bound for any primal-feasible point `x` when the
dense scaled checker accepts.  The bound is
`(∑ i, w_i b_i) / L ≤ cᵀ x`. -/
theorem checkDenseDual_weak_duality
    (A : List (List ℤ)) (b c : List ℤ) (L : Nat) (w : List ℤ)
    (hcheck : checkDenseDual A c L w = true)
    (x : Fin c.length → ℚ)
    (hx : RationalLP.PrimalFeasible (ratMatrix A c.length) (ratVec b A.length) x) :
    (∑ i : Fin A.length,
        ((w.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ)) / (L : ℚ)
      ≤ RationalLP.dot (ratVec c c.length) x := by
  -- Extract the scaled specification and feed it to `RationalLP`.
  obtain ⟨hL, hlen, hnonpos, hcols⟩ := checkDenseDual_sound_rat A c L w hcheck
  -- Rational dual feasibility in common-denominator form.
  have hAty : ∀ k : Fin c.length,
      (∑ i : Fin A.length,
          ((w.getD i.val 0 : ℤ) : ℚ) * ratMatrix A c.length i k)
        ≤ (L : ℚ) * ratVec c c.length k := by
    intro k
    have hk := hcols k.val k.isLt
    simpa [ratMatrix, ratVec] using hk
  -- Apply RationalLP's scaled weak-duality theorem with zero constant.
  have hb := RationalLP.dual_bound_of_scaled_certificate
    (ratMatrix A c.length) (ratVec b A.length) (ratVec c c.length) 0 L hL
    (fun i : Fin A.length => w.getD i.val 0)
    (fun i => hnonpos i.val i.isLt) hAty x hx
  -- Remove the zero constant and unfold the rational dot product.
  simpa [ratVec, RationalLP.dot] using hb

/-- A passing sparse checker yields a rational dual-feasible vector via the
dense conversion `sparseToDense`. -/
theorem checkSparseDual_dualFeasible (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (entries : List (Nat × ℤ))
    (h : checkSparseDual A c L entries = true) :
    RationalLP.DualFeasible (ratMatrix A c.length) (ratVec c c.length)
      (fun i : Fin A.length =>
        ((sparseToDense entries A.length).getD i.val 0 : ℤ) / (L : ℚ)) := by
  -- Unpack the sparse checker.
  obtain ⟨hL, hentries, hcols⟩ := checkSparseDual_sound A c L entries h
  -- Validity and nonpositivity of every sparse entry.
  have hvalid : ∀ e ∈ entries, e.1 < A.length := fun e he => (hentries e he).1
  have hnonpos_e : ∀ e ∈ entries, e.2 ≤ 0 := fun e he => (hentries e he).2
  -- The accumulated weight on every row is nonpositive.
  have hrow_nonpos : ∀ i : Fin A.length,
      (sparseToDense entries A.length).getD i.val 0 ≤ 0 := by
    intro i
    rw [sparseToDense_getD entries i.isLt]
    -- Prove nonpositivity by induction on the sparse list.
    have hacc : ∀ (es : List (Nat × ℤ)) (init : ℤ),
        (∀ e ∈ es, e.2 ≤ 0) → init ≤ 0 →
        es.foldl (fun acc e => if e.1 = i.val then acc + e.2 else acc) init ≤ 0 := by
      intro es
      induction es with
      | nil =>
          intro init _ hinit
          simpa using hinit
      | cons e es ih =>
          intro init hneg hinit
          rw [List.foldl_cons]
          have hrest : ∀ e' ∈ es, e'.2 ≤ 0 := by
            intro e' he'
            exact hneg e' (by simp [he'])
          -- Either the head is added (still nonpositive) or ignored.
          by_cases heq : e.1 = i.val
          · have hstep : (if e.1 = i.val then init + e.2 else init) = init + e.2 := by
              simp [heq]
            rw [hstep]
            have hle : init + e.2 ≤ 0 := by
              have h1 : e.2 ≤ 0 := hneg e (by simp)
              omega
            exact ih (init + e.2) hrest hle
          · have hstep : (if e.1 = i.val then init + e.2 else init) = init := by
              simp [heq]
            rw [hstep]
            exact ih init hrest hinit
    -- Identify the structural `sparseWeightAt` with the fold accumulator.
    have hfold : entries.foldl
        (fun acc e => if e.1 = i.val then acc + e.2 else acc) 0
        = sparseWeightAt entries i.val := by
      simpa using foldl_sparseWeightAt entries i.val 0
    rw [← hfold]
    exact hacc entries 0 hnonpos_e (le_refl 0)
  -- Column inequalities transfer through `sparse_to_dense_lhs`.
  have hcol : ∀ k : Fin c.length,
      (∑ i : Fin A.length,
          ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
            (denseEntry A i.val k.val : ℤ))
        ≤ (L : ℤ) * c.getD k.val 0 := by
    intro k
    -- Rewrite the `Fin` sum as the dense left-hand side.
    have hsum : (∑ i : Fin A.length,
          ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
            (denseEntry A i.val k.val : ℤ))
        = denseLHS A (sparseToDense entries A.length) k.val := by
      rw [denseLHS, sumRange_eq_fin_sum]
    rw [hsum, sparse_to_dense_lhs A entries hvalid k.val]
    exact hcols k.val k.isLt
  -- Apply the common-denominator dual feasibility lemma.
  refine RationalLP.dual_feasible_of_common_denominator
    (ratMatrix A c.length) (ratVec c c.length) L hL
    (fun i : Fin A.length => (sparseToDense entries A.length).getD i.val 0)
    ?_ ?_
  · intro i
    exact hrow_nonpos i
  · intro k
    have hk := hcol k
    -- Cast the integer `Fin` sum inequality to `ℚ`.
    have hkq : ((∑ i : Fin A.length,
        ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
          (denseEntry A i.val k.val : ℤ) : ℤ) : ℚ)
        ≤ ((L * c.getD k.val 0 : ℤ) : ℚ) := by
      exact_mod_cast hk
    simpa [ratMatrix, ratVec] using hkq

/-- Weak-duality lower bound from a sparse scaled certificate.  The lower
bound is written with the accumulated row weights `sparseWeightAt`. -/
theorem checkSparseDual_weak_duality
    (A : List (List ℤ)) (b c : List ℤ) (L : Nat)
    (entries : List (Nat × ℤ))
    (hcheck : checkSparseDual A c L entries = true)
    (x : Fin c.length → ℚ)
    (hx : RationalLP.PrimalFeasible (ratMatrix A c.length) (ratVec b A.length) x) :
    (∑ i : Fin A.length,
        ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
          ((b.getD i.val 0 : ℤ) : ℚ)) / (L : ℚ)
      ≤ RationalLP.dot (ratVec c c.length) x := by
  -- Unpack the sparse checker and reuse the dense weak-duality theorem.
  obtain ⟨hL, hentries, hcols⟩ := checkSparseDual_sound A c L entries hcheck
  have hvalid : ∀ e ∈ entries, e.1 < A.length := fun e he => (hentries e he).1
  -- The key column facts.
  have hcols' : ∀ k, k < c.length →
      denseLHS A (sparseToDense entries A.length) k ≤ L * c.getD k 0 := by
    intro k hk
    rw [sparse_to_dense_lhs A entries hvalid k]
    exact hcols k hk
  -- Row nonpositivity (same induction as in the dual-feasibility proof).
  have hrow_nonpos : ∀ i : Fin A.length,
      (sparseToDense entries A.length).getD i.val 0 ≤ 0 := by
    intro i
    rw [sparseToDense_getD entries i.isLt]
    have hacc : ∀ (es : List (Nat × ℤ)) (init : ℤ),
        (∀ e ∈ es, e.2 ≤ 0) → init ≤ 0 →
        es.foldl (fun acc e => if e.1 = i.val then acc + e.2 else acc) init ≤ 0 := by
      intro es
      induction es with
      | nil =>
          intro init _ hinit
          simpa using hinit
      | cons e es ih =>
          intro init hneg hinit
          rw [List.foldl_cons]
          have hrest : ∀ e' ∈ es, e'.2 ≤ 0 := by
            intro e' he'
            exact hneg e' (by simp [he'])
          by_cases heq : e.1 = i.val
          · have hstep : (if e.1 = i.val then init + e.2 else init) = init + e.2 := by
              simp [heq]
            rw [hstep]
            have hle : init + e.2 ≤ 0 := by
              have h1 : e.2 ≤ 0 := hneg e (by simp)
              omega
            exact ih (init + e.2) hrest hle
          · have hstep : (if e.1 = i.val then init + e.2 else init) = init := by
              simp [heq]
            rw [hstep]
            exact ih init hrest hinit
    have hfold : entries.foldl
        (fun acc e => if e.1 = i.val then acc + e.2 else acc) 0
        = sparseWeightAt entries i.val := by
      simpa using foldl_sparseWeightAt entries i.val 0
    rw [← hfold]
    exact hacc entries 0 (fun e he => (hentries e he).2) (le_refl 0)
  -- Use the dense checker reflection on the converted vector.
  have hdenseSpec : DenseDualFeasible A c L (sparseToDense entries A.length) := by
    refine ⟨hL, by simp [sparseToDense], ?_, ?_⟩
    · intro i hi
      exact hrow_nonpos ⟨i, hi⟩
    · intro k hk
      exact hcols' k hk
  have hdense : checkDenseDual A c L (sparseToDense entries A.length) = true :=
    (checkDenseDual_eq_true_iff A c L _).mpr hdenseSpec
  -- Apply the dense weak-duality theorem.
  exact checkDenseDual_weak_duality A b c L (sparseToDense entries A.length)
    hdense x hx

/-- Sparse lower bound written directly as a sum over the sparse entries
`∑_{(i,x) ∈ entries} x * b_i / L ≤ cᵀ x`. -/
theorem checkSparseDual_weak_duality_entries
    (A : List (List ℤ)) (b c : List ℤ) (L : Nat)
    (entries : List (Nat × ℤ))
    (hcheck : checkSparseDual A c L entries = true)
    (x : Fin c.length → ℚ)
    (hx : RationalLP.PrimalFeasible (ratMatrix A c.length) (ratVec b A.length) x) :
    ((entries.foldl (fun acc e => acc + e.2 * b.getD e.1 0) 0 : ℤ) : ℚ) / (L : ℚ)
      ≤ RationalLP.dot (ratVec c c.length) x := by
  -- Unpack the sparse checker for the entry bounds and column inequalities.
  obtain ⟨hL, hentries, hcols⟩ := checkSparseDual_sound A c L entries hcheck
  have hvalid : ∀ e ∈ entries, e.1 < A.length := fun e he => (hentries e he).1
  -- Convert the objective sum over entries to the dense accumulated weight.
  have hdot : sumRange A.length
        (fun i => sparseWeightAt entries i * b.getD i 0)
      = entries.foldl (fun acc e => acc + e.2 * b.getD e.1 0) 0 := by
    -- Only entries with index below `A.length` matter, but `b` may be
    -- shorter/equal; use the bound on `A.length` and generalise through
    -- `sparseToDense` when `b` is padded.
    -- Here the sparse objective is evaluated at all valid row indices;
    -- we use `b.getD` on `A.length` rows, so validity is relative to `A`.
    have hgen := sumRange_sparseWeightAt_mul A.length
      (fun i => b.getD i 0) entries hvalid
    exact hgen
  -- The dense weak-duality bound from the previous theorem.
  have hweak := checkSparseDual_weak_duality A b c L entries hcheck x hx
  -- Rewrite the dense sum with the `Fin` sum and identify with the entries sum.
  have hcast : (∑ i : Fin A.length,
      ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
        ((b.getD i.val 0 : ℤ) : ℚ))
      = ((entries.foldl (fun acc e => acc + e.2 * b.getD e.1 0) 0 : ℤ) : ℚ) := by
    -- Convert the `Fin` sum of integers to `sumRange` and use `hdot`.
    have hsum : (∑ i : Fin A.length,
        ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
          (b.getD i.val 0 : ℤ))
        = sumRange A.length
            (fun i => sparseWeightAt entries i * b.getD i 0) := by
      rw [sumRange_eq_fin_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [sparseToDense_getD entries i.isLt]
    have hcastInt : ((∑ i : Fin A.length,
        ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
          (b.getD i.val 0 : ℤ) : ℤ) : ℚ)
        = ∑ i : Fin A.length,
          ((sparseToDense entries A.length).getD i.val 0 : ℚ) *
            (b.getD i.val 0 : ℚ) := by
      push_cast
      rfl
    rw [← hcastInt, hsum, hdot]
  -- Termwise cast `∑` equals the `ℚ` sum in `hweak`; rewrite and close.
  have hweak' : (∑ i : Fin A.length,
        ((sparseToDense entries A.length).getD i.val 0 : ℤ) *
          ((b.getD i.val 0 : ℤ) : ℚ)) / (L : ℚ)
      ≤ RationalLP.dot (ratVec c c.length) x := by
    -- `hweak` uses the same expression modulo casts.
    simpa using hweak
  rw [hcast] at hweak'
  exact hweak'

/-! ## 4. Integer objective rounding wrapper -/

/-- Generic integer-objective rounding wrapper: if a passing dense scaled
certificate certifies a lower bound `> -1` after adding a rational correction
`extra`, then the integer objective `z` is nonnegative. -/
theorem checkDenseDual_integer_nonneg
    (A : List (List ℤ)) (b c : List ℤ) (L : Nat) (w : List ℤ)
    (const extra : ℚ)
    (hcheck : checkDenseDual A c L w = true)
    (x : Fin c.length → ℚ)
    (hx : RationalLP.PrimalFeasible (ratMatrix A c.length) (ratVec b A.length) x)
    (z : ℤ)
    (hz : const + RationalLP.dot (ratVec c c.length) x + extra ≤ (z : ℚ))
    (hgt : (-1 : ℚ) <
      const + (∑ i : Fin A.length,
          ((w.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ)) / (L : ℚ) + extra) :
    0 ≤ z := by
  -- Reuse the weak-duality bound and `RationalLP`'s rounding lemma.
  have hbound := checkDenseDual_weak_duality A b c L w hcheck x hx
  -- The certified lower bound is at most the primal objective.
  have hcomb : const + (∑ i : Fin A.length,
      ((w.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ)) / (L : ℚ) + extra
      ≤ (z : ℚ) := by
    linarith
  exact RationalLP.int_nonneg_of_le_lower_add hcomb hgt


/-! ## 5. Verified rational lower-bound record for one LP cell -/

/-- Arithmetic part of a scaled dual lower-bound record.  The LP itself is
supplied separately as `(A,b,c)`; this record stores the common denominator
`L` and scaled dual weights `w`, a rational constant `constN/constD`, the
claimed exact lower bound `lowN/lowD`, and the rational correction
`extraN/extraD` of an open cell.  All fields are integers. -/
structure ScaledBoundRecord where
  /-- Positive common denominator of the dual weights. -/
  L : Nat
  /-- Integer numerators of the dual weights, one per LP row. -/
  w : List ℤ
  /-- Numerator of the rational constant term. -/
  constN : ℤ
  /-- Positive denominator of the constant term. -/
  constD : Nat
  /-- Numerator of the claimed exact lower bound. -/
  lowN : ℤ
  /-- Positive denominator of the claimed exact lower bound. -/
  lowD : Nat
  /-- Numerator of the added rounding correction. -/
  extraN : ℤ
  /-- Positive denominator of the added rounding correction. -/
  extraD : Nat
  deriving Repr, DecidableEq

/-- Scaled dual objective dot product `∑_{i<M} w_i b_i` in integer
arithmetic. -/
def scaledDualDot (M : Nat) (b : List ℤ) (w : List ℤ) : ℤ :=
  sumRange M (fun i => w.getD i 0 * b.getD i 0)

/-- Pure integer arithmetic check for a `ScaledBoundRecord`: positive
denominators, exact equality of the claimed lower bound with
`const + (∑ w_i b_i)/L`, and strict margin `low + extra + 1 > 0`. -/
def checkBoundArithmetic (M : Nat) (b : List ℤ) (r : ScaledBoundRecord) : Bool :=
  -- Positive denominators and matching weight/right-hand-side lengths.
  decide (0 < r.L) &&
  decide (0 < r.constD) &&
  decide (0 < r.lowD) &&
  decide (0 < r.extraD) &&
  (r.w.length == M) &&
  -- Exact rational equality `constN/constD + (∑ w_i b_i)/L = lowN/lowD`.
  decide (((r.constN * Int.ofNat r.L +
      scaledDualDot M b r.w * Int.ofNat r.constD) *
      Int.ofNat r.lowD) = r.lowN * Int.ofNat (r.constD * r.L)) &&
  -- Strict margin `lowN/lowD + extraN/extraD + 1 > 0`.
  decide (0 < r.lowN * Int.ofNat r.extraD + r.extraN * Int.ofNat r.lowD +
    Int.ofNat r.lowD * Int.ofNat r.extraD)

/-- Combined checker: dense dual feasibility plus the exact objective and
margin arithmetic of a `ScaledBoundRecord`. -/
def checkScaledBound (A : List (List ℤ)) (b c : List ℤ)
    (r : ScaledBoundRecord) : Bool :=
  checkDenseDual A c r.L r.w && checkBoundArithmetic A.length b r

/-- Reflection of the arithmetic part of a scaled bound record. -/
theorem checkBoundArithmetic_sound (M : Nat) (b : List ℤ)
    (r : ScaledBoundRecord) (h : checkBoundArithmetic M b r = true) :
    0 < r.L ∧ 0 < r.constD ∧ 0 < r.lowD ∧ 0 < r.extraD ∧ r.w.length = M ∧
    ((r.constN * Int.ofNat r.L +
        scaledDualDot M b r.w * Int.ofNat r.constD) *
          Int.ofNat r.lowD = r.lowN * Int.ofNat (r.constD * r.L)) ∧
    (0 < r.lowN * Int.ofNat r.extraD + r.extraN * Int.ofNat r.lowD +
      Int.ofNat r.lowD * Int.ofNat r.extraD) := by
  -- Split all Boolean conjuncts of the checker.
  unfold checkBoundArithmetic at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hL, hconstD⟩, hlowD⟩, hextraD⟩, hlen⟩, heq⟩, hmargin⟩ := h
  exact ⟨hL, hconstD, hlowD, hextraD, hlen, heq, hmargin⟩

/-- **Soundness of a verified scaled lower-bound record.**  If the combined
checker accepts, `x` is primal feasible, and the primal objective plus the
extra correction is at most an integer `z`, then `z ≥ 0`. -/
theorem checkScaledBound_sound
    (A : List (List ℤ)) (b c : List ℤ) (r : ScaledBoundRecord)
    (hcheck : checkScaledBound A b c r = true)
    (x : Fin c.length → ℚ)
    (hx : RationalLP.PrimalFeasible (ratMatrix A c.length) (ratVec b A.length) x)
    (z : ℤ)
    (hz : (r.constN : ℚ) / (r.constD : ℚ) +
        RationalLP.dot (ratVec c c.length) x +
        (r.extraN : ℚ) / (r.extraD : ℚ) ≤ (z : ℚ)) :
    0 ≤ z := by
  -- Unpack the combined checker.
  unfold checkScaledBound at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hdual, harith⟩ := hcheck
  -- Extract the arithmetic facts.
  obtain ⟨hL, hconstD, hlowD, hextraD, hlen, heq, hmargin⟩ :=
    checkBoundArithmetic_sound A.length b r harith
  -- The dense dual checker gives dual feasibility and the weak-duality bound.
  obtain ⟨hL', hwlen, hwnonpos, hwcols⟩ :=
    checkDenseDual_sound_rat A c r.L r.w hdual
  -- `dualB` as an integer and its cast to `ℚ`.
  let dualB : ℤ := scaledDualDot A.length b r.w
  have hdualB_cast : (dualB : ℚ) =
      ∑ i : Fin A.length,
        ((r.w.getD i.val 0 : ℤ) : ℚ) * ((b.getD i.val 0 : ℤ) : ℚ) := by
    -- Apply the general cast lemma for range sums.
    unfold dualB scaledDualDot
    rw [sumRange_int_cast]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rfl
  -- The claimed lower bound is exactly `const + dualB / L`.
  have hlow_eq : (r.lowN : ℚ) / (r.lowD : ℚ)
      = (r.constN : ℚ) / (r.constD : ℚ) + (dualB : ℚ) / (r.L : ℚ) := by
    -- Cast the integer cross-multiplication equality to `ℚ`.
    have heqQ : ((r.constN * Int.ofNat r.L + dualB * Int.ofNat r.constD) *
          Int.ofNat r.lowD : ℤ)
        = (r.lowN * Int.ofNat (r.constD * r.L) : ℤ) := by
      simpa [dualB, scaledDualDot] using heq
    have heqQ' : ((r.constN : ℚ) * (r.L : ℚ) + (dualB : ℚ) * (r.constD : ℚ)) *
          (r.lowD : ℚ) = (r.lowN : ℚ) * ((r.constD : ℚ) * (r.L : ℚ)) := by
      exact_mod_cast heqQ
    have hD1 : (r.constD : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hconstD)
    have hD2 : (r.lowD : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hlowD)
    have hD3 : (r.L : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hL)
    -- Clear denominators using the nonzero hypotheses.
    field_simp [hD1, hD2, hD3] at heqQ' ⊢
    linarith
  -- The margin check gives `-1 < low + extra`.
  have hmarginQ : (-1 : ℚ) <
      (r.lowN : ℚ) / (r.lowD : ℚ) + (r.extraN : ℚ) / (r.extraD : ℚ) := by
    have hm : (0 : ℤ) < r.lowN * Int.ofNat r.extraD +
        r.extraN * Int.ofNat r.lowD +
        Int.ofNat r.lowD * Int.ofNat r.extraD := hmargin
    have hmQ : (0 : ℚ) < (r.lowN : ℚ) * (r.extraD : ℚ) +
        (r.extraN : ℚ) * (r.lowD : ℚ) + (r.lowD : ℚ) * (r.extraD : ℚ) := by
      exact_mod_cast hm
    have hD1 : (r.lowD : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hlowD)
    have hD2 : (r.extraD : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hextraD)
    have hpos : (0 : ℚ) < (r.lowD : ℚ) * (r.extraD : ℚ) := by positivity
    have hfrac : (r.lowN : ℚ) / (r.lowD : ℚ) +
        (r.extraN : ℚ) / (r.extraD : ℚ) + 1
        = ((r.lowN : ℚ) * (r.extraD : ℚ) +
            (r.extraN : ℚ) * (r.lowD : ℚ) +
            (r.lowD : ℚ) * (r.extraD : ℚ)) /
          ((r.lowD : ℚ) * (r.extraD : ℚ)) := by
      field_simp [hD1, hD2]
    have hposfrac : (0 : ℚ) < (r.lowN : ℚ) / (r.lowD : ℚ) +
        (r.extraN : ℚ) / (r.extraD : ℚ) + 1 := by
      rw [hfrac]
      exact div_pos hmQ hpos
    linarith
  -- Weak duality with the verified dual weights.
  have hAty : ∀ k : Fin c.length,
      (∑ i : Fin A.length,
          ((r.w.getD i.val 0 : ℤ) : ℚ) * ratMatrix A c.length i k)
        ≤ (r.L : ℚ) * ratVec c c.length k := by
    intro k
    have hk := hwcols k.val k.isLt
    simpa [ratMatrix, ratVec] using hk
  have hweak := RationalLP.dual_bound_of_scaled_certificate
    (ratMatrix A c.length) (ratVec b A.length) (ratVec c c.length)
    ((r.constN : ℚ) / (r.constD : ℚ)) r.L hL
    (fun i : Fin A.length => r.w.getD i.val 0)
    (fun i => hwnonpos i.val i.isLt) hAty x hx
  -- Rewrite the dual bound using the exact lower-bound identity.
  have hweak' : (r.constN : ℚ) / (r.constD : ℚ) +
        (dualB : ℚ) / (r.L : ℚ) ≤
      (r.constN : ℚ) / (r.constD : ℚ) +
        RationalLP.dot (ratVec c c.length) x := by
    -- The left side of `hweak` equals `const + dualB / L`.
    have hdot : (∑ i : Fin A.length,
        ((r.w.getD i.val 0 : ℤ) : ℚ) * ratVec b A.length i)
        = (dualB : ℚ) := by
      rw [hdualB_cast]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hdot] at hweak
    exact hweak
  -- Combine weak duality, the exact identity, the margin and the hypothesis.
  have hgt : (-1 : ℚ) < (z : ℚ) := by
    have hlow_comb : (-1 : ℚ) <
        (r.constN : ℚ) / (r.constD : ℚ) + (dualB : ℚ) / (r.L : ℚ) +
          (r.extraN : ℚ) / (r.extraD : ℚ) := by
      linarith [hmarginQ, hlow_eq]
    linarith [hweak', hlow_eq, hlow_comb, hz]
  -- Integrality: an integer strictly above `-1` is nonnegative.
  exact RationalLP.int_nonneg_of_gt_neg_one hgt

end CertReflect

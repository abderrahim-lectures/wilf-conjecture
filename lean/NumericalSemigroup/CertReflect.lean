import Mathlib

/-!
# Generic exact integer-scaled dual-certificate reflection layer

This file is the deliverable for direction `d9` of swarm `smy1hr3ua`
(member `m5`).  It is a q-independent arithmetic layer, meant as a shared
interface between concrete certificate-data modules (which only run a
Boolean checker under kernel reduction) and mathematical soundness proofs
(which need a `Prop` statement about the checked integers).

All data are integer-scaled: rational dual weights are represented by an
integer numerator vector together with a positive common denominator `L`,
so every test is an exact `Int` or `Nat` inequality.  There is no floating
point, no `native_decide`, and no axiom beyond Lean's standard ones.

Main contents:

* `sumRange` / `sumRange_eq_sum` / `sumRange_eq_fin_sum`: executable
  `List.range` fold and its identification with `Finset`/`Fin` sums.
* `checkDenseDual` and its `Prop` specification `DenseDualFeasible`:
  reflection theorem `checkDenseDual = true ↔ DenseDualFeasible`.
* `checkSparseDual` and `SparseDualFeasible` for sparse `(row, weight)`
  dual vectors, plus the dense conversion `sparseWeightAt` and the
  identification of the associated dense and sparse left-hand sides.
* generic chunk/list composition lemmas `checkAll`, `checkChunks`, and
  keyed-block lookup theorems, used to recombine chunked kernel checks
  without evaluating a giant list at once.
-/

namespace CertReflect

/-! ## 1. Executable integer sums over `List.range` -/

/-- Executable sum `∑_{0 ≤ i < n} f i` implemented by a `List.foldl` over
`List.range n`.  This is the arithmetic core used by all checkers below. -/
def sumRange (n : Nat) (f : Nat → ℤ) : ℤ :=
  (List.range n).foldl (fun acc i => acc + f i) 0

/-- Generalised fold: adding the range sum to an initial accumulator. -/
theorem foldl_add_range (f : Nat → ℤ) (n : Nat) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) init
      = init + ∑ i ∈ Finset.range n, f i := by
  -- Induction on the range length.
  induction n generalizing init with
  | zero =>
      -- Empty range: both sides are the initial accumulator.
      simp
  | succ n ih =>
      -- Peel off the last index using `List.range_succ` and `sum_range_succ`.
      rw [List.range_succ, List.foldl_append]
      -- The appended singleton contributes `f n`.
      simp only [List.foldl]
      -- Apply the induction hypothesis to the prefix fold.
      rw [ih, Finset.sum_range_succ]
      -- Rearrange the resulting integer terms.
      ring

/-- The fold equals the ordinary `Finset.range` sum. -/
theorem sumRange_eq_sum (n : Nat) (f : Nat → ℤ) :
    sumRange n f = ∑ i ∈ Finset.range n, f i := by
  -- Start the generalised fold at zero.
  unfold sumRange
  simpa using foldl_add_range f n 0

/-- The fold also equals the `Fin n` sum. -/
theorem sumRange_eq_fin_sum (n : Nat) (f : Nat → ℤ) :
    sumRange n f = ∑ i : Fin n, f i.val := by
  -- Transport the `Finset.range` sum to `Fin n`.
  rw [sumRange_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => f i) n]

/-- Casting a range sum to `ℚ` gives the `Fin` sum of the cast terms. -/
theorem sumRange_int_cast (n : Nat) (f : Nat → ℤ) :
    ((sumRange n f : ℤ) : ℚ) = ∑ i : Fin n, ((f i.val : ℤ) : ℚ) := by
  -- Rewrite the left side as a `Fin` sum of integers, then push casts.
  rw [sumRange_eq_fin_sum]
  push_cast
  rfl

/-- `sumRange` respects pointwise equality on the range. -/
theorem sumRange_congr (n : Nat) (f g : Nat → ℤ)
    (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  -- Rewrite both sides as `Finset.range` sums and apply `sum_congr`.
  rw [sumRange_eq_sum, sumRange_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- `sumRange` is additive. -/
theorem sumRange_add (n : Nat) (f g : Nat → ℤ) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  -- Convert to `Finset.range` sums and use `Finset.sum_add_distrib`.
  rw [sumRange_eq_sum, sumRange_eq_sum, sumRange_eq_sum, Finset.sum_add_distrib]

/-! ## 2. Dense integer-scaled dual certificates -/

/-- Row `i` of a list-encoded dense integer matrix, defaulting to the empty
row if `i` is out of bounds. -/
def denseRow (A : List (List ℤ)) (i : Nat) : List ℤ :=
  A.getD i []

/-- Entry `(i,k)` of a list-encoded dense integer matrix, defaulting to `0`
outside the encoded rectangle. -/
def denseEntry (A : List (List ℤ)) (i k : Nat) : ℤ :=
  (denseRow A i).getD k 0

/-- Integer-scaled dual left-hand side in column `k`:
`∑_{i < A.length} w_i * A_{i,k}`. -/
def denseLHS (A : List (List ℤ)) (w : List ℤ) (k : Nat) : ℤ :=
  sumRange A.length (fun i => w.getD i 0 * denseEntry A i k)

/-- Semantic specification of a scaled dense dual certificate.  `w` has one
integer numerator per row, `L > 0` is the common denominator, all numerators
are nonpositive, and every column inequality `Aᵀ w ≤ L c` holds. -/
def DenseDualFeasible (A : List (List ℤ)) (c : List ℤ) (L : Nat) (w : List ℤ) : Prop :=
  0 < L ∧
  w.length = A.length ∧
  (∀ i, i < A.length → w.getD i 0 ≤ 0) ∧
  (∀ k, k < c.length → denseLHS A w k ≤ L * c.getD k 0)

/-- Pure `Nat`/`Int` Boolean checker for a dense scaled dual certificate. -/
def checkDenseDual (A : List (List ℤ)) (c : List ℤ) (L : Nat) (w : List ℤ) : Bool :=
  -- Positive denominator.
  decide (0 < L) &&
  -- Weight vector has exactly one numerator per row.
  (w.length == A.length) &&
  -- Every dual numerator is nonpositive.
  w.all (fun x => decide (x ≤ 0)) &&
  -- Every scaled column inequality holds.
  (List.range c.length).all (fun k =>
    decide (denseLHS A w k ≤ L * c.getD k 0))

/-- The checker accepts exactly the semantic scaled dual-feasibility
predicate.  This is the reflection theorem: kernel evaluation of the Boolean
checker yields the `Prop` specification. -/
theorem checkDenseDual_eq_true_iff (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (w : List ℤ) :
    checkDenseDual A c L w = true ↔ DenseDualFeasible A c L w := by
  -- Unfold the checker and split the Boolean conjunctions.
  unfold checkDenseDual DenseDualFeasible
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range]
  -- The resulting proposition is a rearrangement of the definition.
  constructor
  · rintro ⟨⟨⟨hL, hlen⟩, hnonpos⟩, hcols⟩
    refine ⟨hL, hlen, ?_, hcols⟩
    intro i hi
    -- Convert the membership statement on `w` to a statement on `getD`.
    have hi' : i < w.length := by simpa [hlen] using hi
    have hmem : w[i]'hi' ∈ w := List.getElem_mem hi'
    have hle := hnonpos (w[i]'hi') hmem
    -- `getD` at an in-range index is the corresponding list element.
    rw [List.getD_eq_getElem w 0 hi']
    exact hle
  · rintro ⟨hL, hlen, hnonpos, hcols⟩
    refine ⟨⟨⟨hL, hlen⟩, ?_⟩, hcols⟩
    intro x hx
    -- Every list member is a `getD` at its own index.
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < A.length := by simpa [hlen] using hi
    have hle := hnonpos i hi'
    rw [List.getD_eq_getElem w 0 hi] at hle
    exact hle

/-- Soundness direction of the dense checker, packaged as an implication. -/
theorem checkDenseDual_sound (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (w : List ℤ) (h : checkDenseDual A c L w = true) :
    DenseDualFeasible A c L w :=
  (checkDenseDual_eq_true_iff A c L w).mp h

/-- Rational form of dense checker soundness: the scaled integer column
inequality casts to the corresponding `ℚ`-valued `Fin` sum. -/
theorem checkDenseDual_sound_rat (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (w : List ℤ) (h : checkDenseDual A c L w = true) :
    0 < L ∧ w.length = A.length ∧
    (∀ i, i < A.length → w.getD i 0 ≤ 0) ∧
    (∀ k, k < c.length →
      (∑ i : Fin A.length,
          ((w.getD i.val 0 : ℤ) : ℚ) * ((denseEntry A i.val k : ℤ) : ℚ))
        ≤ (L : ℚ) * ((c.getD k 0 : ℤ) : ℚ)) := by
  -- Extract the integer specification.
  obtain ⟨hL, hlen, hnonpos, hcols⟩ := checkDenseDual_sound A c L w h
  refine ⟨hL, hlen, hnonpos, ?_⟩
  intro k hk
  -- Cast the integer column inequality to `ℚ`.
  have hle : (denseLHS A w k : ℚ) ≤ ((L * c.getD k 0 : ℤ) : ℚ) := by
    exact_mod_cast hcols k hk
  -- Identify the cast left-hand side with the `Fin` sum.
  have hcast : (denseLHS A w k : ℚ)
      = ∑ i : Fin A.length, ((w.getD i.val 0 : ℤ) : ℚ) * ((denseEntry A i.val k : ℤ) : ℚ) := by
    unfold denseLHS
    rw [sumRange_int_cast]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rfl
  -- Rewrite the cast right-hand side.
  rw [hcast] at hle
  simpa using hle

/-! ## 3. Sparse integer-scaled dual certificates -/

/-- Sparse integer-scaled dual left-hand side in column `k`:
`∑_{(i,x) ∈ entries} x * A_{i,k}`.  Repeated row indices are allowed and
simply add (their sum is again nonpositive). -/
def sparseLHS (A : List (List ℤ)) (entries : List (Nat × ℤ)) (k : Nat) : ℤ :=
  entries.foldl (fun acc e => acc + e.2 * denseEntry A e.1 k) 0

/-- The accumulated weight of `entries` on row `i`, defined structurally on
the sparse entry list. -/
def sparseWeightAt : List (Nat × ℤ) → Nat → ℤ
  | [], _ => 0
  | e :: es, i => (if e.1 = i then e.2 else 0) + sparseWeightAt es i

/-- Recursive equation for `sparseWeightAt` at a cons cell. -/
theorem sparseWeightAt_cons (e : Nat × ℤ) (es : List (Nat × ℤ)) (i : Nat) :
    sparseWeightAt (e :: es) i
      = (if e.1 = i then e.2 else 0) + sparseWeightAt es i := rfl

/-- Semantic specification of a sparse scaled dual certificate. -/
def SparseDualFeasible (A : List (List ℤ)) (c : List ℤ) (L : Nat)
    (entries : List (Nat × ℤ)) : Prop :=
  0 < L ∧
  (∀ e ∈ entries, e.1 < A.length ∧ e.2 ≤ 0) ∧
  (∀ k, k < c.length → sparseLHS A entries k ≤ L * c.getD k 0)

/-- Pure `Nat`/`Int` Boolean checker for a sparse scaled dual certificate. -/
def checkSparseDual (A : List (List ℤ)) (c : List ℤ) (L : Nat)
    (entries : List (Nat × ℤ)) : Bool :=
  -- Positive denominator.
  decide (0 < L) &&
  -- Row indices are valid and all weights are nonpositive.
  entries.all (fun e => decide (e.1 < A.length) && decide (e.2 ≤ 0)) &&
  -- Every scaled column inequality holds.
  (List.range c.length).all (fun k =>
    decide (sparseLHS A entries k ≤ L * c.getD k 0))

/-- Reflection theorem for the sparse checker. -/
theorem checkSparseDual_eq_true_iff (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (entries : List (Nat × ℤ)) :
    checkSparseDual A c L entries = true ↔ SparseDualFeasible A c L entries := by
  -- Split the checker's Boolean conjunctions.
  unfold checkSparseDual SparseDualFeasible
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hL, hentries⟩, hcols⟩
    refine ⟨hL, ?_, hcols⟩
    intro e he
    -- Read the two Boolean conjuncts attached to `e`.
    have h := hentries e he
    exact ⟨h.1, h.2⟩
  · rintro ⟨hL, hentries, hcols⟩
    refine ⟨⟨hL, ?_⟩, hcols⟩
    intro e he
    have h := hentries e he
    exact ⟨h.1, h.2⟩

/-- Soundness direction of the sparse checker. -/
theorem checkSparseDual_sound (A : List (List ℤ)) (c : List ℤ)
    (L : Nat) (entries : List (Nat × ℤ))
    (h : checkSparseDual A c L entries = true) :
    SparseDualFeasible A c L entries :=
  (checkSparseDual_eq_true_iff A c L entries).mp h

/-- Accumulator form of `sparseWeightAt`: adding a sparse list adds its
accumulated weight at every row. -/
theorem foldl_sparseWeightAt (entries : List (Nat × ℤ)) (i : Nat) (init : ℤ) :
    entries.foldl (fun acc e => if e.1 = i then acc + e.2 else acc) init
      = init + sparseWeightAt entries i := by
  -- Induction on the sparse entry list, generalising the accumulator.
  induction entries generalizing init with
  | nil =>
      -- Empty list: both sums are zero.
      simp [sparseWeightAt]
  | cons e es ih =>
      -- Peel one entry and branch on whether it sits on row `i`.
      rw [List.foldl_cons]
      by_cases h : e.1 = i
      · -- The entry contributes its weight to the accumulator.
        have hstep : (if e.1 = i then init + e.2 else init) = init + e.2 := by simp [h]
        rw [hstep, ih (init + e.2)]
        simp only [sparseWeightAt, h, ↓reduceIte]
        ring
      · -- The entry is ignored on row `i`.
        have hstep : (if e.1 = i then init + e.2 else init) = init := by simp [h]
        rw [hstep, ih init]
        simp only [sparseWeightAt, h, ↓reduceIte]
        ring

/-- The dense weight vector obtained from a sparse entry list by summing
the entries on each row. -/
def sparseToDense (entries : List (Nat × ℤ)) (n : Nat) : List ℤ :=
  (List.range n).map (fun i => sparseWeightAt entries i)

/-- Reading an in-range row of `sparseToDense` returns `sparseWeightAt`. -/
theorem sparseToDense_getD (entries : List (Nat × ℤ)) {n i : Nat} (hi : i < n) :
    (sparseToDense entries n).getD i 0 = sparseWeightAt entries i := by
  -- First show the index is inside the mapped list.
  have hlen : i < (sparseToDense entries n).length := by
    simp [sparseToDense, hi]
  -- Rewrite `getD` as the list element, then evaluate the map and range.
  rw [List.getD_eq_getElem _ 0 hlen]
  simp only [sparseToDense, List.getElem_map, List.getElem_range]

/-- Weighted range sum of the accumulated sparse weights: for any weight
function `f` on rows, `∑_i sparseWeightAt entries i * f i` equals the
folded sparse sum `∑_{(i,x) ∈ entries} x * f i`, provided every entry index
lies below `n`. -/
theorem sumRange_sparseWeightAt_mul (n : Nat) (f : Nat → ℤ)
    (entries : List (Nat × ℤ))
    (hvalid : ∀ e ∈ entries, e.1 < n) :
    sumRange n (fun i => sparseWeightAt entries i * f i)
      = entries.foldl (fun acc e => acc + e.2 * f e.1) 0 := by
  -- Prove the accumulator version by induction on the sparse list.
  have hmain : ∀ (entries : List (Nat × ℤ)) (init : ℤ),
      (∀ e ∈ entries, e.1 < n) →
      entries.foldl (fun acc e => acc + e.2 * f e.1) init
        = init + sumRange n (fun i => sparseWeightAt entries i * f i) := by
    intro entries
    induction entries with
    | nil =>
        intro init _
        -- Empty list contributes zero.
        simp [sparseWeightAt, sumRange]
    | cons e es ih =>
        intro init hval
        -- Peel the head contribution.
        rw [List.foldl_cons]
        have he1 : e.1 < n := hval e (by simp)
        have hval_tail : ∀ e' ∈ es, e'.1 < n := by
          intro e' he'
          exact hval e' (by simp [he'])
        rw [ih (init + e.2 * f e.1) hval_tail]
        -- Split the range sum using the recursive weight equation.
        have hsum : sumRange n (fun i => sparseWeightAt (e :: es) i * f i)
            = sumRange n (fun i => (if e.1 = i then e.2 else 0) * f i)
              + sumRange n (fun i => sparseWeightAt es i * f i) := by
          rw [← sumRange_add]
          apply sumRange_congr
          intro i _
          rw [sparseWeightAt_cons]
          ring
        rw [hsum]
        -- Evaluate the singleton-indicator range sum at `i = e.1`.
        have hind : sumRange n (fun i => (if e.1 = i then e.2 else 0) * f i)
            = e.2 * f e.1 := by
          rw [sumRange_eq_sum, Finset.sum_eq_single e.1]
          · simp
          · intro b _ hb
            have hne : ¬ e.1 = b := fun heq => hb heq.symm
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr he1) hnot
        rw [hind]
        ring
  -- Start the accumulator at zero.
  have h0 := hmain entries 0 hvalid
  simpa using h0.symm

/-- The sparse entry list sums to a genuine dense weight vector
`sparseToDense entries A.length`, provided all row indices fit inside `A`. -/
theorem sparse_to_dense_lhs (A : List (List ℤ)) (entries : List (Nat × ℤ))
    (hvalid : ∀ e ∈ entries, e.1 < A.length) (k : Nat) :
    denseLHS A (sparseToDense entries A.length) k = sparseLHS A entries k := by
  -- Prove a stronger identity for an arbitrary initial accumulator of the
  -- sparse fold, by induction on `entries`.
  have hmain : ∀ (entries : List (Nat × ℤ)) (init : ℤ),
      (∀ e ∈ entries, e.1 < A.length) →
      entries.foldl (fun acc e => acc + e.2 * denseEntry A e.1 k) init
        = init + sumRange A.length (fun i => sparseWeightAt entries i * denseEntry A i k) := by
    intro entries
    induction entries with
    | nil =>
        intro init _
        -- Empty sparse list has zero contribution.
        simp [sparseWeightAt, sumRange]
    | cons e es ih =>
        intro init hval
        -- The head entry adds `e.2 * A_{e.1,k}`.
        rw [List.foldl_cons]
        have he1 : e.1 < A.length := hval e (by simp)
        have hval_tail : ∀ e' ∈ es, e'.1 < A.length := by
          intro e' he'
          exact hval e' (by simp [he'])
        -- Apply induction to the tail with the updated accumulator.
        rw [ih (init + e.2 * denseEntry A e.1 k) hval_tail]
        -- Rewrite the range sum using the recursive equation for the weight.
        have hsum : sumRange A.length (fun i => sparseWeightAt (e :: es) i * denseEntry A i k)
            = sumRange A.length (fun i =>
                (if e.1 = i then e.2 else 0) * denseEntry A i k)
              + sumRange A.length (fun i => sparseWeightAt es i * denseEntry A i k) := by
          -- Use pointwise decomposition and additivity of `sumRange`.
          rw [← sumRange_add]
          apply sumRange_congr
          intro i _
          rw [sparseWeightAt_cons]
          ring
        rw [hsum]
        -- Evaluate the singleton-indicator range sum at `i = e.1`.
        have hind : sumRange A.length (fun i =>
              (if e.1 = i then e.2 else 0) * denseEntry A i k)
            = e.2 * denseEntry A e.1 k := by
          rw [sumRange_eq_sum, Finset.sum_eq_single e.1]
          · -- At `i = e.1` the indicator is one.
            simp
          · -- At every other index the indicator is zero.
            intro b _ hb
            have hne : ¬ e.1 = b := fun heq => hb heq.symm
            simp [hne]
          · -- The selected index lies in the range because it is valid.
            intro hnot
            exact absurd (Finset.mem_range.mpr he1) hnot
        rw [hind]
        ring
  -- Apply the main identity with initial accumulator zero.
  have h0 := hmain entries 0 hvalid
  -- Expand `denseLHS` and replace `getD` by `sparseWeightAt` under the map.
  have hmap : denseLHS A (sparseToDense entries A.length) k
      = sumRange A.length (fun i => sparseWeightAt entries i * denseEntry A i k) := by
    unfold denseLHS
    apply sumRange_congr
    intro i hi
    rw [sparseToDense_getD entries hi]
  rw [hmap]
  -- Unfold `sparseLHS` and use the accumulator identity at `init = 0`.
  unfold sparseLHS
  rw [h0]
  ring

/-! ## 4. Chunk and list composition for kernel-checked data -/

/-- Check every item of a list with a Boolean checker. -/
def checkAll {α : Type*} (check : α → Bool) (xs : List α) : Bool :=
  xs.all check

/-- Reflection of `checkAll` to the `Prop`-level universal statement. -/
theorem checkAll_eq_true_iff {α : Type*} (check : α → Bool) (xs : List α) :
    checkAll check xs = true ↔ ∀ x ∈ xs, check x = true := by
  -- This is exactly `List.all_eq_true`.
  simp [checkAll, List.all_eq_true]

/-- Soundness of concatenation: two checked lists concatenate to a checked
list. -/
theorem checkAll_append {α : Type*} (check : α → Bool) (xs ys : List α) :
    checkAll check (xs ++ ys) = (checkAll check xs && checkAll check ys) := by
  -- `List.all_append` distributes `.all` over append.
  simp [checkAll, List.all_append]

/-- Chunked verification: every chunk in a list of chunks passes `checkAll`. -/
def checkChunks {α : Type*} (check : α → Bool) (chunks : List (List α)) : Bool :=
  chunks.all (fun ch => checkAll check ch)

/-- Reflection theorem for chunked verification. -/
theorem checkChunks_eq_true_iff {α : Type*} (check : α → Bool)
    (chunks : List (List α)) :
    checkChunks check chunks = true ↔
      ∀ x ∈ chunks.flatten, check x = true := by
  -- Unfold the chunk predicate and use `List.mem_flatten`.
  unfold checkChunks
  rw [List.all_eq_true]
  constructor
  · intro h x hx
    -- Membership in the flattening gives a witnessing chunk.
    rw [List.mem_flatten] at hx
    obtain ⟨ch, hch, hxch⟩ := hx
    have hcheck : checkAll check ch = true := h ch hch
    exact (checkAll_eq_true_iff check ch).mp hcheck x hxch
  · intro h ch hch
    -- Every item of a member chunk is in the flattening.
    apply (checkAll_eq_true_iff check ch).mpr
    intro x hx
    apply h x
    rw [List.mem_flatten]
    exact ⟨ch, hch, hx⟩

/-- Soundness direction of chunk composition. -/
theorem checkChunks_sound {α : Type*} (check : α → Bool)
    (chunks : List (List α))
    (h : checkChunks check chunks = true) :
    ∀ x ∈ chunks.flatten, check x = true :=
  (checkChunks_eq_true_iff check chunks).mp h

/-- Appending chunk lists preserves chunked verification. -/
theorem checkChunks_append {α : Type*} (check : α → Bool)
    (cs ds : List (List α)) :
    checkChunks check (cs ++ ds) =
      (checkChunks check cs && checkChunks check ds) := by
  -- Both sides reduce to conjunctions over the member chunks.
  simp [checkChunks, List.all_append]

/-- A keyed block of certificate items, used for profile-indexed data
(`key` is e.g. a profile list). -/
structure KeyedBlock (Key : Type*) (α : Type*) where
  /-- The profile key, e.g. `(p₁,p₂,p₃,p₄)`. -/
  key : Key
  /-- The certificate items belonging to this key. -/
  items : List α
  deriving Repr

/-- Check every item in one keyed block. -/
def checkKeyedBlock {Key α : Type*} (check : α → Bool)
    (b : KeyedBlock Key α) : Bool :=
  checkAll check b.items

/-- Check a whole list of keyed blocks. -/
def checkKeyedBlocks {Key α : Type*} (check : α → Bool)
    (blocks : List (KeyedBlock Key α)) : Bool :=
  blocks.all (checkKeyedBlock check)

/-- Reflection theorem for keyed blocks in both directions: acceptance is
equivalent to every item of every block passing `check`. -/
theorem checkKeyedBlocks_eq_true_iff {Key α : Type*} (check : α → Bool)
    (blocks : List (KeyedBlock Key α)) :
    checkKeyedBlocks check blocks = true ↔
      ∀ b ∈ blocks, ∀ x ∈ b.items, check x = true := by
  -- Unfold `checkKeyedBlocks`, then rewrite both nested `List.all`s.
  unfold checkKeyedBlocks checkKeyedBlock
  rw [List.all_eq_true]
  constructor
  · intro h b hb x hx
    exact (checkAll_eq_true_iff check b.items).mp (h b hb) x hx
  · intro h b hb
    exact (checkAll_eq_true_iff check b.items).mpr (h b hb)

/-- Appending two lists of keyed blocks preserves verification. -/
theorem checkKeyedBlocks_append {Key α : Type*} (check : α → Bool)
    (bs cs : List (KeyedBlock Key α)) :
    checkKeyedBlocks check (bs ++ cs) =
      (checkKeyedBlocks check bs && checkKeyedBlocks check cs) := by
  -- Distribute `.all` over append.
  simp [checkKeyedBlocks, List.all_append]

/-- Reflection theorem for keyed blocks: acceptance implies every item of
every block passes its checker. -/
theorem checkKeyedBlocks_sound {Key α : Type*} (check : α → Bool)
    (blocks : List (KeyedBlock Key α))
    (h : checkKeyedBlocks check blocks = true) :
    ∀ b ∈ blocks, ∀ x ∈ b.items, check x = true := by
  -- Unpack the `List.all` over blocks and then the per-block `checkAll`.
  unfold checkKeyedBlocks at h
  rw [List.all_eq_true] at h
  intro b hb x hx
  have hblk : checkKeyedBlock check b = true := h b hb
  exact (checkAll_eq_true_iff check b.items).mp hblk x hx

/-- Lookup a keyed block by key, returning the first matching block. -/
def lookupKeyed? {Key α : Type*} [DecidableEq Key]
    (blocks : List (KeyedBlock Key α)) (k : Key) : Option (KeyedBlock Key α) :=
  blocks.find? (fun b => decide (b.key = k))

/-- A successful lookup returns a block belonging to the list and carrying
the requested key. -/
theorem lookupKeyed?_mem {Key α : Type*} [DecidableEq Key]
    (blocks : List (KeyedBlock Key α)) (k : Key) (b : KeyedBlock Key α)
    (h : lookupKeyed? blocks k = some b) :
    b ∈ blocks ∧ b.key = k := by
  -- `mem_of_find?_eq_some` gives membership; `find?_some` gives the predicate.
  unfold lookupKeyed? at h
  have hmem : b ∈ blocks := List.mem_of_find?_eq_some h
  have hpred : decide (b.key = k) = true :=
    List.find?_some (l := blocks) (p := fun b : KeyedBlock Key α => decide (b.key = k))
      (a := b) h
  refine ⟨hmem, ?_⟩
  exact of_decide_eq_true hpred

/-- A successful lookup into verified keyed blocks exposes a verified item
list: if `checkKeyedBlocks check blocks = true` and `lookupKeyed? blocks k =
some b`, then every item of `b` passes `check`. -/
theorem lookupKeyed?_check {Key α : Type*} [DecidableEq Key]
    (check : α → Bool) (blocks : List (KeyedBlock Key α))
    (hblocks : checkKeyedBlocks check blocks = true)
    (k : Key) (b : KeyedBlock Key α)
    (hlook : lookupKeyed? blocks k = some b) :
    b.key = k ∧ ∀ x ∈ b.items, check x = true := by
  -- Membership from the lookup, then the block verification theorem.
  obtain ⟨hmem, hkey⟩ := lookupKeyed?_mem blocks k b hlook
  exact ⟨hkey, checkKeyedBlocks_sound check blocks hblocks b hmem⟩

/-- Covering theorem: if a list of keys is contained in the keys of verified
blocks, every key has a verified block whose items all pass. -/
theorem lookupKeyed?_exists_of_covered {Key α : Type*} [DecidableEq Key]
    (check : α → Bool) (blocks : List (KeyedBlock Key α))
    (hblocks : checkKeyedBlocks check blocks = true)
    (keys : List Key) (hcover : ∀ k ∈ keys, ∃ b ∈ blocks, b.key = k) :
    ∀ k ∈ keys, ∃ b : KeyedBlock Key α,
      lookupKeyed? blocks k = some b ∧ b.key = k ∧
        ∀ x ∈ b.items, check x = true := by
  -- For each covered key, inspect the result of `List.find?`.
  intro k hk
  obtain ⟨b, hb, hbk⟩ := hcover k hk
  -- Show that the finder cannot return `none`.
  have hsome : (lookupKeyed? blocks k).isSome = true := by
    unfold lookupKeyed?
    rw [List.find?_isSome]
    exact ⟨b, hb, by simp [hbk]⟩
  -- Convert `isSome` to an explicit `some b'`.
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨b', hb', lookupKeyed?_check check blocks hblocks k b' hb'⟩

/-! ## 5. Canonical finite lists of integer linear inequalities -/

/-- A single integer linear inequality `∑_{(k,a) ∈ coeffs} a * w_k ≤ rhs`
over a finite integer weight vector `w`. -/
structure IntIneq where
  /-- Sparse coefficients `(variable index, integer coefficient)`. -/
  coeffs : List (Nat × ℤ)
  /-- Integer right-hand side. -/
  rhs : ℤ
  deriving Repr, DecidableEq

/-- Evaluate the left-hand side of an `IntIneq` at the weight vector `w`,
using zero for indices outside the list. -/
def evalIneqLHS (coeffs : List (Nat × ℤ)) (w : List ℤ) : ℤ :=
  coeffs.foldl (fun acc p => acc + p.2 * w.getD p.1 0) 0

/-- Semantic satisfaction of one integer linear inequality. -/
def IntIneq.Holds (ineq : IntIneq) (w : List ℤ) : Prop :=
  evalIneqLHS ineq.coeffs w ≤ ineq.rhs

/-- Pure `Nat`/`Int` Boolean checker for one integer linear inequality. -/
def checkIneq (ineq : IntIneq) (w : List ℤ) : Bool :=
  decide (evalIneqLHS ineq.coeffs w ≤ ineq.rhs)

/-- Reflection theorem for one inequality. -/
theorem checkIneq_eq_true_iff (ineq : IntIneq) (w : List ℤ) :
    checkIneq ineq w = true ↔ ineq.Holds w := by
  -- Unfold the checker and the semantic predicate.
  simp [checkIneq, IntIneq.Holds]

/-- Check a finite list of integer linear inequalities at a common weight
vector. -/
def checkIneqs (ineqs : List IntIneq) (w : List ℤ) : Bool :=
  ineqs.all (fun ineq => checkIneq ineq w)

/-- Reflection theorem for a finite list of linear inequalities: checker
acceptance implies every listed inequality holds at `w`. -/
theorem checkIneqs_eq_true_iff (ineqs : List IntIneq) (w : List ℤ) :
    checkIneqs ineqs w = true ↔ ∀ ineq ∈ ineqs, ineq.Holds w := by
  -- Unfold the list checker and use the one-inequality reflection.
  unfold checkIneqs
  rw [List.all_eq_true]
  constructor
  · intro h ineq hineq
    exact (checkIneq_eq_true_iff ineq w).mp (h ineq hineq)
  · intro h ineq hineq
    exact (checkIneq_eq_true_iff ineq w).mpr (h ineq hineq)

/-- Soundness direction of the inequality-list checker. -/
theorem checkIneqs_sound (ineqs : List IntIneq) (w : List ℤ)
    (h : checkIneqs ineqs w = true) :
    ∀ ineq ∈ ineqs, ineq.Holds w :=
  (checkIneqs_eq_true_iff ineqs w).mp h

/-- Appending inequality lists preserves the checker. -/
theorem checkIneqs_append (is js : List IntIneq) (w : List ℤ) :
    checkIneqs (is ++ js) w = (checkIneqs is w && checkIneqs js w) := by
  -- Distribute `.all` over append.
  simp [checkIneqs, List.all_append]

end CertReflect

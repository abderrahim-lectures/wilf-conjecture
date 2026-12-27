import NumericalSemigroup.Paper9Core

/-!
# Paper 9, Section 6: sparse deficit certificates

This candidate gives an executable Lean formulation of the exact finite
admissibility and pair-count predicates.  The companion exact Python checker
`m9_verify_sparse9.py` verifies the complete sparse partition/matching table.
Only kernel `decide` is used for the small concrete checks in this file.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- Convert a Boolean side/carry bit to an integer in the usual way. -/
def bit : Bool → ℕ
  | false => 0
  | true => 1

/-- **Paper 9 pair/target admissibility.**  The Boolean `sameOccurrence`
distinguishes the diagonal pair `i = j` from a pair of two distinct occurrences
having equal values.  The three top-deficit conditions say `δ_x = 0` whenever
`x = q-1`; the final two implications are exactly the order constraints of
`lem:deficit`. -/
def SparseAdmissible (q a b c : ℕ) (sameOccurrence : Bool) : Prop :=
  ∃ da db dc eps : Bool,
    (a : ℤ) + (b : ℤ) - (c : ℤ) =
      (q : ℤ) + (bit eps : ℤ) + (bit dc : ℤ) - (bit da : ℤ) - (bit db : ℤ) ∧
    (a = q - 1 → da = false) ∧
    (b = q - 1 → db = false) ∧
    (c = q - 1 → dc = false) ∧
    ((bit eps = 0 → 1 ≤ bit da + bit db → bit dc = 1)) ∧
    ((bit eps = 1 → ¬ (da = true ∧ db = true) → bit dc = 0)) ∧
    (sameOccurrence = true → da = db)

instance (q a b c : ℕ) (sameOccurrence : Bool) :
    Decidable (SparseAdmissible q a b c sameOccurrence) := by
  unfold SparseAdmissible
  infer_instance

/-- Boolean computational form of `SparseAdmissible`. -/
def sparseAdmissible (q a b c : ℕ) (sameOccurrence : Bool) : Bool :=
  decide (SparseAdmissible q a b c sameOccurrence)

lemma sparseAdmissible_eq_true_iff (q a b c : ℕ) (sameOccurrence : Bool) :
    sparseAdmissible q a b c sameOccurrence = true ↔
      SparseAdmissible q a b c sameOccurrence := by
  unfold sparseAdmissible
  exact decide_eq_true_iff

/-- Every unordered pair of part occurrences.  The first component of each
recursive block is the same-occurrence loop `(a,a)`; the mapped components are
pairs with later, distinct occurrences.  Thus a part occurring `n` times gives
exactly `n*(n+1)/2` pairs. -/
def pairOccurrences : List ℕ → List (ℕ × ℕ × Bool)
  | [] => []
  | a :: lam =>
      ((a, a, true) :: (lam.map (fun b => (a, b, false)))) ++ pairOccurrences lam

lemma pair_length_aux (n : ℕ) :
    n + 1 + n * (n + 1) / 2 = (n + 1) * (n + 2) / 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have hk' : n * (n + 1) = k * 2 := by rw [hk, Nat.mul_two]
  have hdiv : k * 2 / 2 = k := Nat.mul_div_left k (by norm_num : 0 < 2)
  have hmul : (n + 1) * (n + 2) = k * 2 + (n + 1) * 2 := by
    rw [← hk']; ring
  rw [hk', hmul, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), hdiv]
  omega

lemma pairOccurrences_length : ∀ lam : List ℕ,
    (pairOccurrences lam).length = lam.length * (lam.length + 1) / 2
  | [] => rfl
  | a :: lam => by
      simp [pairOccurrences, pairOccurrences_length]
      rw [Nat.add_right_comm]
      exact pair_length_aux lam.length

/-- Number of pair occurrences admissible for at least one positive target
part of `lam`. -/
def Ppos (q : ℕ) (lam : List ℕ) : ℕ :=
  (pairOccurrences lam).countP (fun g =>
    lam.any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2))

/-- Number of pair occurrences admissible for a positive target part or zero. -/
def Pany (q : ℕ) (lam : List ℕ) : ℕ :=
  (pairOccurrences lam).countP (fun g =>
    (0 :: lam).any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2))

/-- A list representing the multiset of positive deficits: its sum is `Delta`,
and every part is positive and at most `q-1`.  Sorting is deliberately not
required, since `Ppos` and `Pany` are occurrence-multiset invariants. -/
def IsDeficitPartition (q Delta : ℕ) (lam : List ℕ) : Prop :=
  lam.sum = Delta ∧ ∀ a ∈ lam, 0 < a ∧ a ≤ q - 1

/-- `B` is an upper bound for the paper's `B3(q,Delta,m)`. -/
def B3Le (q Delta m B : ℕ) : Prop :=
  ∀ lam : List ℕ, IsDeficitPartition q Delta lam → lam.length ≤ m - 2 →
    min (Pany q lam) (Ppos q lam + (m - 1 - lam.length)) ≤ B

/-- The exact threshold predicate from `thm:sparse`: from `M` onwards the B3
bound proves the sparse inequality. -/
def B3ThresholdAt (q Delta M : ℕ) : Prop :=
  3 ≤ M ∧ ∀ m, M ≤ m → ∃ B, B3Le q Delta m B ∧ B * (q + Delta) ≤ m * Delta

/-- `M` is the least threshold at least three. -/
def IsLeastB3Threshold (q Delta M : ℕ) : Prop :=
  B3ThresholdAt q Delta M ∧ ∀ N, B3ThresholdAt q Delta N → M ≤ N

/-- A combined B3/matching statement will be supplied by the finite checker.
This first component is the B3 alternative; the matching predicate is defined
below without identifying same-occurrence loops with distinct-occurrence pairs. -/
abbrev SparseGroup := ℕ × ℕ × Bool

/-- Distinct grouped source pairs, retaining the same-occurrence flag. -/
def sourceGroups (lam : List ℕ) : Finset SparseGroup :=
  (pairOccurrences lam).toFinset

/-- Capacity of a grouped source pair: its number of actual occurrences. -/
def sourceGroupCap (lam : List ℕ) (g : SparseGroup) : ℕ :=
  (pairOccurrences lam).count g

/-- Positive target values together with zero. -/
def sparseTargets (lam : List ℕ) : Finset ℕ := insert 0 lam.toFinset

/-- Target capacity `n_c`, respectively `m-1-h` at zero. -/
def sparseTargetCap (m : ℕ) (lam : List ℕ) (c : ℕ) : ℕ :=
  if c = 0 then m - 1 - lam.length else lam.count c

/-- An integer feasible grouped bipartite `b`-matching flow for the exact Paper
9 admissibility relation. -/
def IsSparseFlow (q m : ℕ) (lam : List ℕ)
    (f : SparseGroup → ℕ → ℕ) : Prop :=
  (∀ g c, (g ∉ sourceGroups lam ∨ c ∉ sparseTargets lam ∨
      ¬ SparseAdmissible q g.1 g.2.1 c g.2.2) → f g c = 0) ∧
  (∀ g ∈ sourceGroups lam,
      (∑ c ∈ sparseTargets lam, f g c) ≤ sourceGroupCap lam g) ∧
  (∀ c ∈ sparseTargets lam,
      (∑ g ∈ sourceGroups lam, f g c) ≤ sparseTargetCap m lam c)

/-- Total value of a grouped sparse flow. -/
def sparseFlowValue (lam : List ℕ) (f : SparseGroup → ℕ → ℕ) : ℕ :=
  ∑ g ∈ sourceGroups lam, ∑ c ∈ sparseTargets lam, f g c

/-- `K` is an upper bound for the exact bipartite matching value. -/
def SparseMatchingLe (q m : ℕ) (lam : List ℕ) (K : ℕ) : Prop :=
  ∀ f, IsSparseFlow q m lam f → sparseFlowValue lam f ≤ K

/-- Per-partition combined bound: either the elementary B3 estimate already
works, or the exact matching estimate supplies the required upper bound. -/
def SparsePartitionBound (q m : ℕ) (lam : List ℕ) (B : ℕ) : Prop :=
  min (Pany q lam) (Ppos q lam + (m - 1 - lam.length)) ≤ B ∨
    SparseMatchingLe q m lam B

/-- Uniform combined bound over all deficit partitions of length at most `m-2`. -/
def SparseCombinedLe (q Delta m B : ℕ) : Prop :=
  ∀ lam : List ℕ, IsDeficitPartition q Delta lam → lam.length ≤ m - 2 →
    SparsePartitionBound q m lam B

/-- The explicit finite input for the sparse range.  The first conjunct is the
threshold computation (bounded by 25); the second covers the only multiplicities
`20 ≤ m ≤ 25` which can remain after the Kliem--Stump range.  The companion
Python checker evaluates both conjuncts by exact partition enumeration and
integer max-flow/min-cut. -/
def SparseFiniteCheck : Prop :=
  (∀ q Delta, 4 ≤ q → q ≤ 25 → 1 ≤ Delta → Delta ≤ 2 * q - 1 →
    ∃ M, IsLeastB3Threshold q Delta M ∧ M ≤ 25) ∧
  (∀ q Delta m, 4 ≤ q → q ≤ 25 → 1 ≤ Delta → Delta ≤ 2 * q - 1 →
    20 ≤ m → m ≤ 25 →
    ∃ B, SparseCombinedLe q Delta m B ∧ B * (q + Delta) ≤ m * Delta)

/-- The published maximum thresholds for `q = 4,...,25`. -/
def maxThresholdTable : List (ℕ × ℕ) :=
  [(4,15),(5,17),(6,14),(7,16),(8,11),(9,16),(10,13),(11,16),(12,11),
   (13,16),(14,13),(15,16),(16,16),(17,16),(18,17),(19,19),(20,19),(21,20),
   (22,22),(23,22),(24,23),(25,25)]

/-- The 30 residual matching cases `(q,Delta,m,B_match)`. -/
def residualTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(22,43,20,0),(22,43,21,10),
   (23,42,20,10),(23,44,20,0),(23,44,21,10),(23,45,20,8),(23,45,21,11),
   (24,43,20,10),(24,44,20,11),(24,45,20,0),(24,45,21,10),
   (24,46,20,8),(24,46,21,11),(24,47,20,9),(24,47,21,12),(24,47,22,10),
   (25,44,20,10),(25,45,20,11),(25,46,20,12),(25,46,21,10),
   (25,47,20,8),(25,47,21,11),(25,48,20,9),(25,48,21,12),(25,48,22,10),
   (25,49,20,10),(25,49,21,13),(25,49,22,11),(25,49,23,0),(25,49,24,12)]

theorem maxThresholdTable_kernel_check :
    maxThresholdTable.length = 22 ∧
      maxThresholdTable.all (fun qt => decide (4 ≤ qt.1 ∧ qt.1 ≤ 25 ∧ qt.2 ≤ 25)) = true := by
  decide

theorem residualTable_kernel_check :
    residualTable.length = 30 ∧
      residualTable.all (fun e =>
        decide (4 ≤ e.1 ∧ e.1 ≤ 25 ∧ 20 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 25 ∧
          e.2.2.2 * (e.1 + e.2.1) ≤ e.2.2.1 * e.2.1)) = true := by
  decide

/-- The exceptional partition `(20,2^9,1^5)` at `(q,Delta)=(22,43)`. -/
def exceptionalLam : List ℕ := 20 :: (List.replicate 9 2 ++ List.replicate 5 1)

theorem exceptionalLam_deficit_partition : IsDeficitPartition 22 43 exceptionalLam := by
  constructor
  · unfold exceptionalLam
    decide
  · intro a ha
    simp only [exceptionalLam, List.mem_cons, List.mem_append, List.mem_replicate] at ha
    omega

/-- The exact pair counts `P_pos=9`, `P_any=14` in the paper's displayed
example.  This evaluates the Boolean admissibility relation in the kernel. -/
theorem exceptionalLam_pair_counts :
    Ppos 22 exceptionalLam = 9 ∧ Pany 22 exceptionalLam = 14 := by
  decide

theorem exceptionalLam_B3_at_21 :
    min (Pany 22 exceptionalLam)
      (Ppos 22 exceptionalLam + (21 - 1 - exceptionalLam.length)) = 14 := by
  decide

end Paper9
end NumericalSemigroup

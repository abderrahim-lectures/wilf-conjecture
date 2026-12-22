import Mathlib

namespace SparseAudit

def sum21 (a b : Fin 21) : Fin 21 :=
  ⟨(a.val + b.val) % 21, Nat.mod_lt _ (by decide)⟩

def sumSet21 (S : Finset (Fin 21)) : Finset (Fin 21) :=
  (S.product S).image (fun p => sum21 p.1 p.2)

/-- No 5-element subset S of the 20 nonzero residues mod 21 has all 15
unordered sums (with repetition) distinct, nonzero and outside S. -/
theorem five_subset_sum_lemma :
    ∀ S : Finset (Fin 21),
      (∀ x ∈ S, x ≠ 0) → S.card = 5 →
      ¬ ((sumSet21 S).card = 15 ∧ (0 : Fin 21) ∉ sumSet21 S ∧
          Disjoint (sumSet21 S) S) := by
  native_decide

end SparseAudit

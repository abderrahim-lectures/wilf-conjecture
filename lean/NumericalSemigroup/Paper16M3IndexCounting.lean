import Mathlib

/-!
# Finite index counting for Eliahou graphs

This module is independent of numerical semigroups.  Ordered pairs `(i,j)` with
`i ≤ j` are used as canonical representatives of unordered pairs with repetition.
-/

namespace Paper16.Graph

open Finset

/-- Canonical unordered pairs of positive indices whose sum is at most `n`. -/
def indexPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p =>
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ n

@[simp] theorem mem_indexPairs {n i j : ℕ} :
    (i, j) ∈ indexPairs n ↔ 1 ≤ i ∧ i ≤ j ∧ i + j ≤ n := by
  simp [indexPairs]
  omega

private def pairShiftForward (p : ℕ × ℕ) : ℕ ⊕ (ℕ × ℕ) :=
  if p.1 = 1 then Sum.inl (p.2 - 1) else Sum.inr (p.1 - 1, p.2 - 1)

private def pairShiftInverse (q : ℕ ⊕ (ℕ × ℕ)) : ℕ × ℕ :=
  q.elim (fun k => (1, k + 1)) (fun p => (p.1 + 1, p.2 + 1))

/-- Deleting one from both coordinates identifies pairs with `2 ≤ i` with
`indexPairs n`; pairs with `i = 1` contribute exactly `n+1` new elements. -/
theorem card_indexPairs_succ_succ (n : ℕ) :
    (indexPairs (n + 2)).card = (n + 1) + (indexPairs n).card := by
  rw [← Finset.card_range (n + 1), ← Finset.card_disjSum]
  apply Finset.card_bij'
    (fun p _ => pairShiftForward p) (fun q _ => pairShiftInverse q)
  case hi =>
    intro p hp
    have hp' := mem_indexPairs.mp hp
    by_cases hi : p.1 = 1
    · simp only [pairShiftForward, hi, ↓reduceIte, Finset.mem_disjSum]
      left
      exact ⟨p.2 - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · simp only [pairShiftForward, hi, ↓reduceIte, Finset.mem_disjSum]
      right
      exact ⟨(p.1 - 1, p.2 - 1), mem_indexPairs.mpr (by omega), rfl⟩
  case hj =>
    intro q hq
    rcases q with k | p
    · simp only [Finset.mem_disjSum] at hq
      rcases hq with ⟨k', hk', heq⟩ | ⟨p, hp, heq⟩
      · cases heq
        apply mem_indexPairs.mpr
        simp only [Finset.mem_range] at hk'
        omega
      · contradiction
    · simp only [Finset.mem_disjSum] at hq
      rcases hq with ⟨k, hk, heq⟩ | ⟨p', hp', heq⟩
      · contradiction
      · cases heq
        apply mem_indexPairs.mpr
        have hp := mem_indexPairs.mp hp'
        omega
  case left_inv =>
    intro p hp
    have hp' := mem_indexPairs.mp hp
    by_cases hi : p.1 = 1
    · simp [pairShiftForward, pairShiftInverse, hi]
      apply Prod.ext
      · exact hi.symm
      · dsimp
        omega
    · simp [pairShiftForward, pairShiftInverse, hi]
      apply Prod.ext <;> dsimp <;> omega
  case right_inv =>
    intro q hq
    rcases q with k | p
    · simp [pairShiftForward, pairShiftInverse]
    · have hp : p ∈ indexPairs n := by
        simp only [Finset.mem_disjSum] at hq
        rcases hq with ⟨k, hk, heq⟩ | ⟨p', hp', heq⟩
        · contradiction
        · cases heq
          exact hp'
      have hp' := mem_indexPairs.mp hp
      simp [pairShiftForward, pairShiftInverse]
      omega

/-- The exact quadratic count behind the two-generated Eliahou graph. -/
theorem card_indexPairs (n : ℕ) : (indexPairs n).card = n ^ 2 / 4 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
      rw [card_indexPairs_succ_succ, ih]
      rw [show (n + 2) ^ 2 = n ^ 2 + 4 * (n + 1) by ring]
      rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 (n + 1))]
      omega

/-- All canonical unordered pairs with repetition from `{1, ..., a}`. -/
def allPairs (a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (a + 1)) ×ˢ (Finset.range (a + 1))).filter fun p =>
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a

@[simp] theorem mem_allPairs {a i j : ℕ} :
    (i, j) ∈ allPairs a ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ a := by
  simp [allPairs]
  omega

/-- The canonical-presentation bridge to Mathlib's `Finset.sym2`. -/
theorem card_allPairs (a : ℕ) : (allPairs a).card = a * (a + 1) / 2 := by
  have hbij : (allPairs a).card = ((Finset.Icc 1 a).sym2).card := by
    apply Finset.card_bij (fun p _ => s(p.1, p.2))
    · intro p hp
      have hp' := mem_allPairs.mp hp
      exact Finset.mk_mem_sym2_iff.mpr ⟨by simp; omega, by simp; omega⟩
    · intro p hp q hq heq
      have hp' := mem_allPairs.mp hp
      have hq' := mem_allPairs.mp hq
      rw [Sym2.mk_eq_mk_iff] at heq
      rcases heq with heq | heq
      · exact heq
      · have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp at h1 h2
        apply Prod.ext <;> omega
    · intro z hz
      induction z using Sym2.ind with
      | _ x y =>
        have hz' := Finset.mk_mem_sym2_iff.mp hz
        simp only [Finset.mem_Icc] at hz'
        rcases le_total x y with hxy | hyx
        · exact ⟨(x, y), mem_allPairs.mpr ⟨by omega, hxy, by omega⟩, rfl⟩
        · exact ⟨(y, x), mem_allPairs.mpr ⟨by omega, hyx, by omega⟩, Sym2.eq_swap⟩
  rw [hbij, Finset.card_sym2, Nat.card_Icc, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  congr 1
  ring

/-- Edges in the quadratic family's index model: pairs from `{1, ..., a}`
whose sum is at least `a+1`. -/
def quadraticEdges (a : ℕ) : Finset (ℕ × ℕ) :=
  (allPairs a).filter fun p => a + 1 ≤ p.1 + p.2

@[simp] theorem mem_quadraticEdges {a i j : ℕ} :
    (i, j) ∈ quadraticEdges a ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ a ∧ a + 1 ≤ i + j := by
  simp only [quadraticEdges, Finset.mem_filter, mem_allPairs]
  tauto

/-- The high-sum and low-sum pairs partition all unordered pairs. -/
theorem card_quadraticEdges_add_card_indexPairs (a : ℕ) :
    (quadraticEdges a).card + (indexPairs a).card = (allPairs a).card := by
  have hlow : indexPairs a = (allPairs a).filter (fun p => ¬a + 1 ≤ p.1 + p.2) := by
    ext p
    rcases p with ⟨i, j⟩
    simp only [mem_indexPairs, Finset.mem_filter, mem_allPairs]
    omega
  rw [quadraticEdges, hlow]
  exact Finset.card_filter_add_card_filter_not _

/-- Cycle rank `|E|-|V|+c`, in integers to avoid truncated subtraction. -/
def cycleRank (E V c : ℕ) : ℤ := (E : ℤ) - (V : ℤ) + (c : ℤ)

/-- The two-generated index model has `m-2` vertices and one component. -/
def twoGenBeta (m : ℕ) : ℤ := cycleRank (indexPairs (m - 1)).card (m - 2) 1

/-- `thm:twogenrank`, after the standard Apéry-set identification. -/
theorem twoGenBeta_eq (m : ℕ) (hm : 3 ≤ m) :
    twoGenBeta m = ((m - 1) ^ 2 / 4 : ℕ) - (m : ℤ) + 3 := by
  unfold twoGenBeta cycleRank
  rw [card_indexPairs, Nat.cast_sub (by omega : 2 ≤ m)]
  norm_num
  ring

/-- The quadratic index model has `a` vertices and one component. -/
def quadraticBeta (a : ℕ) : ℤ := cycleRank (quadraticEdges a).card a 1

/-- Exact edge count in the quadratic family's index model. -/
theorem quadraticBeta_eq (a : ℕ) :
    quadraticBeta a =
      (a * (a + 1) / 2 : ℕ) - (a ^ 2 / 4 : ℕ) - (a : ℤ) + 1 := by
  have hcard := card_quadraticEdges_add_card_indexPairs a
  rw [card_indexPairs, card_allPairs] at hcard
  have hcardZ : ((quadraticEdges a).card : ℤ) + (a ^ 2 / 4 : ℕ) =
      (a * (a + 1) / 2 : ℕ) := by
    exact_mod_cast hcard
  unfold quadraticBeta cycleRank
  push_cast at hcardZ ⊢
  omega

/-- Even case of `prop:quadraticrank`. -/
theorem quadraticBeta_two_mul (k : ℕ) :
    quadraticBeta (2 * k) =
      (k : ℤ) ^ 2 - (k : ℤ) + 1 := by
  rw [quadraticBeta_eq]
  have htotal : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := by
    rw [show (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hquarter : (2 * k) ^ 2 / 4 = k ^ 2 := by
    rw [show (2 * k) ^ 2 = 0 + 4 * k ^ 2 by ring]
    rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 (k ^ 2))]
    simp
  rw [htotal, hquarter]
  push_cast
  ring

/-- Odd case of `prop:quadraticrank`. -/
theorem quadraticBeta_two_mul_add_one (k : ℕ) :
    quadraticBeta (2 * k + 1) =
      (k : ℤ) ^ 2 + 1 := by
  rw [quadraticBeta_eq]
  have htotal : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
    rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hquarter : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
    rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) by ring]
    rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 (k * (k + 1)))]
    simp
  rw [htotal, hquarter]
  push_cast
  ring

/-- Indices giving loops in the quadratic family. -/
def quadraticLoopIndices (a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 a).filter fun i => a + 1 ≤ 2 * i

@[simp] theorem mem_quadraticLoopIndices {a i : ℕ} :
    i ∈ quadraticLoopIndices a ↔ 1 ≤ i ∧ i ≤ a ∧ a + 1 ≤ 2 * i := by
  simp only [quadraticLoopIndices, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- The reflection `i ↦ a-i` counts the quadratic-family loops. -/
theorem card_quadraticLoopIndices (a : ℕ) :
    (quadraticLoopIndices a).card = (a + 1) / 2 := by
  rw [← Finset.card_range ((a + 1) / 2)]
  apply Finset.card_bij' (fun i _ => a - i) (fun k _ => a - k)
  case hi =>
    intro i hi
    have hi' := mem_quadraticLoopIndices.mp hi
    exact Finset.mem_range.mpr (by omega)
  case hj =>
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply mem_quadraticLoopIndices.mpr
    omega
  case left_inv =>
    intro i hi
    have hi' := mem_quadraticLoopIndices.mp hi
    omega
  case right_inv =>
    intro k hk
    have hk' := Finset.mem_range.mp hk
    omega

/-- Indices giving loops in the two-generated model with `n=m-1`. -/
def twoGenLoopIndices (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i => 2 * i ≤ n

@[simp] theorem mem_twoGenLoopIndices {n i : ℕ} :
    i ∈ twoGenLoopIndices n ↔ 1 ≤ i ∧ i ≤ n ∧ 2 * i ≤ n := by
  simp only [twoGenLoopIndices, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem card_twoGenLoopIndices (n : ℕ) :
    (twoGenLoopIndices n).card = n / 2 := by
  rw [← Finset.card_range (n / 2)]
  apply Finset.card_bij' (fun i _ => i - 1) (fun k _ => k + 1)
  case hi =>
    intro i hi
    have hi' := mem_twoGenLoopIndices.mp hi
    exact Finset.mem_range.mpr (by omega)
  case hj =>
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply mem_twoGenLoopIndices.mpr
    omega
  case left_inv =>
    intro i hi
    have hi' := mem_twoGenLoopIndices.mp hi
    omega
  case right_inv =>
    intro k hk
    omega

/-- The four counterexamples in `prop:linearbounds`, expressed using the exact
index models.  The last example is the quadratic family at `a=12` (so `m=25`,
`e=13`, `t=12`, and `λ=6`). -/
theorem linear_bound_refutations :
    (8 : ℤ) - 2 < twoGenBeta 8 ∧
    (10 : ℤ) - 2 + ((twoGenLoopIndices 9).card : ℤ) < twoGenBeta 10 ∧
    (9 : ℤ) - 2 + 1 < twoGenBeta 9 ∧
    (25 : ℤ) - 13 + ((quadraticLoopIndices 12).card : ℤ) + 12 <
      quadraticBeta 12 := by
  rw [card_twoGenLoopIndices, card_quadraticLoopIndices]
  have h8 := twoGenBeta_eq 8 (by norm_num)
  have h10 := twoGenBeta_eq 10 (by norm_num)
  have h9 := twoGenBeta_eq 9 (by norm_num)
  have h12 := quadraticBeta_two_mul 6
  norm_num at h8 h10 h9 h12 ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

end Paper16.Graph

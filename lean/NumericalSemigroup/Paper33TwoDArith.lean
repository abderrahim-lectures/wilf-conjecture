import NumericalSemigroup.Paper33TwoDBase

/-!
# Arithmetic helpers for the 2D workstream

Splitting sums over `range (2k)` and `range (2k+1)` into even and odd
indices, and a few `ℕ`-division-by-two lemmas.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

section SumParity

variable {α : Type*} [AddCommMonoid α]

/-- Sum over `0 .. 2k-1` split into even and odd indices. -/
lemma sum_range_even_odd (f : ℕ → α) : ∀ k : ℕ,
    (∑ i ∈ Finset.range (2 * k), f i) =
      (∑ i ∈ Finset.range k, f (2 * i)) +
        (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (∑ i ∈ Finset.range (2 * (k + 1)), f i)
            = ∑ i ∈ Finset.range ((2 * k + 1) + 1), f i := by
                rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          _ = (∑ i ∈ Finset.range (2 * k + 1), f i) + f (2 * k + 1) :=
                Finset.sum_range_succ f (2 * k + 1)
          _ = ((∑ i ∈ Finset.range (2 * k), f i) + f (2 * k)) + f (2 * k + 1) := by
                rw [Finset.sum_range_succ f (2 * k)]
          _ = ((∑ i ∈ Finset.range k, f (2 * i)) +
                (∑ i ∈ Finset.range k, f (2 * i + 1)) + f (2 * k)) + f (2 * k + 1) := by
                rw [ih]
          _ = (∑ i ∈ Finset.range (k + 1), f (2 * i)) +
                (∑ i ∈ Finset.range (k + 1), f (2 * i + 1)) := by
                rw [Finset.sum_range_succ (fun i => f (2 * i)) k,
                    Finset.sum_range_succ (fun i => f (2 * i + 1)) k]
                ac_rfl

/-- Sum over `0 .. 2k` split into even and odd indices. -/
lemma sum_range_even_odd_succ (f : ℕ → α) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 1), f i) =
      (∑ i ∈ Finset.range (k + 1), f (2 * i)) +
        (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
  rw [Finset.sum_range_succ f (2 * k), sum_range_even_odd f k,
      Finset.sum_range_succ (fun i => f (2 * i)) k]
  ac_rfl

/-- Telescoping sum of nonnegative integer differences is nonnegative. -/
lemma sum_diff_nonneg (g : ℕ → ℕ)
    (hg : ∀ i, g (2 * i + 1) ≤ g (2 * i)) (k : ℕ) :
    (0 : ℤ) ≤ ∑ i ∈ Finset.range k, ((g (2 * i) : ℤ) - (g (2 * i + 1) : ℤ)) := by
  apply Finset.sum_nonneg
  intro i hi
  have hle : (g (2 * i + 1) : ℤ) ≤ (g (2 * i) : ℤ) := by exact_mod_cast hg i
  omega

/-- If a sum of nonnegative integer differences vanishes, all terms vanish. -/
lemma eq_even_odd_of_sum_diff_eq_zero (g : ℕ → ℕ)
    (hg : ∀ i, g (2 * i + 1) ≤ g (2 * i)) (k : ℕ)
    (h : ∑ i ∈ Finset.range k, ((g (2 * i) : ℤ) - (g (2 * i + 1) : ℤ)) = 0) :
    ∀ i < k, g (2 * i) = g (2 * i + 1) := by
  intro i hi
  have hterm_nonneg : ∀ j ∈ Finset.range k,
      0 ≤ (g (2 * j) : ℤ) - (g (2 * j + 1) : ℤ) := by
    intro j hj
    have hle : (g (2 * j + 1) : ℤ) ≤ (g (2 * j) : ℤ) := by exact_mod_cast hg j
    omega
  have hzero : (g (2 * i) : ℤ) - (g (2 * i + 1) : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h i (Finset.mem_range.mpr hi)
  have hnat : (g (2 * i) : ℤ) = (g (2 * i + 1) : ℤ) := by omega
  exact_mod_cast hnat

/-- Sum of differences is the difference of the even and odd sums. -/
lemma sum_diff_eq (g : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((g (2 * i) : ℤ) - (g (2 * i + 1) : ℤ)) =
      (∑ i ∈ Finset.range k, (g (2 * i) : ℤ)) -
        (∑ i ∈ Finset.range k, (g (2 * i + 1) : ℤ)) := by
  rw [Finset.sum_sub_distrib]

end SumParity

section DivTwo

lemma div2_lt_iff {s ν : ℕ} : s / 2 < ν ↔ s < 2 * ν := by
  have h := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  omega

lemma lt_div2_add_one_iff {i r : ℕ} : i < (r + 1) / 2 ↔ 2 * i < r := by
  have h := Nat.div_add_mod (r + 1) 2
  have hmod := Nat.mod_lt (r + 1) (by norm_num : 0 < 2)
  omega

lemma div2_two_mul (k : ℕ) : (2 * k) / 2 = k := by
  have h := Nat.div_add_mod (2 * k) 2
  have hmod := Nat.mod_lt (2 * k) (by norm_num : 0 < 2)
  omega

lemma div2_two_mul_add_one (k : ℕ) : (2 * k + 1) / 2 = k := by
  have h := Nat.div_add_mod (2 * k + 1) 2
  have hmod := Nat.mod_lt (2 * k + 1) (by norm_num : 0 < 2)
  omega

lemma two_mul_div2 {s : ℕ} (hs : Even s) : 2 * (s / 2) = s := by
  rcases hs with ⟨k, rfl⟩
  have h2 : k + k = 2 * k := by omega
  rw [h2, div2_two_mul]

end DivTwo

end

end NumericalSemigroup.Paper33

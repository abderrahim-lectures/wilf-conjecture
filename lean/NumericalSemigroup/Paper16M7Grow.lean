import NumericalSemigroup.Paper16Bridge
import NumericalSemigroup.Paper16M7Unbounded

/-!
# Paper 16: unbounded Möbius values below the conductor

This module identifies the recurrence sequence `Paper16.a` with the Möbius
function of `T = {0} ∪ [3,∞)`.  It then constructs the semigroups
`S_b = ⟨6,8,10,b⟩` by their explicit carriers and transfers the even
coefficients for `n < b`.  The transfer is proved directly from the finite
Möbius recurrence, without dividing formal power series.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The carrier `T = {0} ∪ [3,∞)` in `thm:unboundedmu`. -/
def unboundedBaseCarrier : Set ℕ := {n | n = 0 ∨ 3 ≤ n}

/-- The numerical semigroup `T = {0} ∪ [3,∞)`. -/
def unboundedBaseNS : NS where
  carrier := unboundedBaseCarrier
  zero_mem := Or.inl rfl
  add_mem := by
    -- A sum containing a nonzero element of `T` is at least three.
    intro x y hx hy
    change (x = 0 ∨ 3 ≤ x) at hx
    change (y = 0 ∨ 3 ≤ y) at hy
    change x + y = 0 ∨ 3 ≤ x + y
    omega
  finite_compl := (Set.finite_lt_nat 3).subset (by
    -- Every gap is one of `0,1,2`; zero is not a gap.
    intro n hn
    change ¬(n = 0 ∨ 3 ≤ n) at hn
    change n < 3
    omega)
  exists_gap := ⟨1, by
    -- The element one is a gap.
    change ¬(1 = 0 ∨ 3 ≤ 1)
    omega⟩

@[simp] lemma mem_unboundedBaseNS {n : ℕ} :
    n ∈ unboundedBaseNS ↔ n = 0 ∨ 3 ≤ n := Iff.rfl

/-- The explicit carrier of `S_b = ⟨6,8,10,b⟩` from `thm:growmu`. -/
def growCarrier (b : ℕ) : Set ℕ :=
  {n | n = 0 ∨ (6 ≤ n ∧ n % 2 = 0) ∨ n = b ∨
    (b + 6 ≤ n ∧ n % 2 = 1)}

/-- The numerical semigroup `S_b` for `b ≥ 11` and `b ≡ 5 (mod 6)`.
The explicit carrier makes both closure and cofiniteness direct arithmetic. -/
def growNS (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5) : NS where
  carrier := growCarrier b
  zero_mem := Or.inl rfl
  add_mem := by
    -- Reduce all sixteen nonempty cases to parity and size arithmetic.
    intro x y hx hy
    change (x = 0 ∨ (6 ≤ x ∧ x % 2 = 0) ∨ x = b ∨
      (b + 6 ≤ x ∧ x % 2 = 1)) at hx
    change (y = 0 ∨ (6 ≤ y ∧ y % 2 = 0) ∨ y = b ∨
      (b + 6 ≤ y ∧ y % 2 = 1)) at hy
    change x + y = 0 ∨ (6 ≤ x + y ∧ (x + y) % 2 = 0) ∨ x + y = b ∨
      (b + 6 ≤ x + y ∧ (x + y) % 2 = 1)
    have hbodd : b % 2 = 1 := by omega
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      subst_vars <;> omega
  finite_compl := (Set.finite_lt_nat (b + 6)).subset (by
    -- Every integer at least `b+6` occurs in the even or odd tail.
    intro n hn
    change ¬(n = 0 ∨ (6 ≤ n ∧ n % 2 = 0) ∨ n = b ∨
      (b + 6 ≤ n ∧ n % 2 = 1)) at hn
    change n < b + 6
    by_contra hlt
    have hge : b + 6 ≤ n := by omega
    apply hn
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · exact Or.inr (Or.inl ⟨by omega, heven⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hge, hodd⟩)))
  exists_gap := ⟨1, by
    -- The lower bound on `b` keeps one outside every branch.
    change ¬(1 = 0 ∨ (6 ≤ 1 ∧ 1 % 2 = 0) ∨ 1 = b ∨
      (b + 6 ≤ 1 ∧ 1 % 2 = 1))
    omega⟩

@[simp] lemma mem_growNS {b : ℕ} {hb : 11 ≤ b} {hb6 : b % 6 = 5} {n : ℕ} :
    n ∈ growNS b hb hb6 ↔
      n = 0 ∨ (6 ≤ n ∧ n % 2 = 0) ∨ n = b ∨
        (b + 6 ≤ n ∧ n % 2 = 1) := Iff.rfl

/-- The multiplicity of `S_b` is six. -/
lemma growNS_mult (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5) :
    (growNS b hb hb6).mult = 6 := by
  apply le_antisymm
  · -- Six is a positive semigroup element.
    apply (growNS b hb hb6).mult_le (x := 6)
    · exact Or.inr (Or.inl ⟨le_rfl, by norm_num⟩)
    · omega
  · -- No positive integer below six occurs in the explicit carrier.
    have hmem := (growNS b hb hb6).mult_mem
    have hpos := (growNS b hb hb6).mult_pos
    change ((growNS b hb hb6).mult = 0 ∨
      (6 ≤ (growNS b hb hb6).mult ∧ (growNS b hb hb6).mult % 2 = 0) ∨
      (growNS b hb hb6).mult = b ∨
      (b + 6 ≤ (growNS b hb hb6).mult ∧ (growNS b hb hb6).mult % 2 = 1)) at hmem
    omega

/-- The Frobenius number of `S_b` is `b+4`. -/
lemma growNS_frob (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5) :
    (growNS b hb hb6).frob = b + 4 := by
  have hbodd : b % 2 = 1 := by omega
  apply le_antisymm
  · -- Every integer at least `b+5` belongs to `S_b`.
    by_contra hle
    have hge : b + 5 ≤ (growNS b hb hb6).frob := by omega
    apply (growNS b hb hb6).frob_not_mem
    change (growNS b hb hb6).frob = 0 ∨
      (6 ≤ (growNS b hb hb6).frob ∧ (growNS b hb hb6).frob % 2 = 0) ∨
      (growNS b hb hb6).frob = b ∨
      (b + 6 ≤ (growNS b hb hb6).frob ∧ (growNS b hb hb6).frob % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one (growNS b hb hb6).frob with heven | hodd
    · exact Or.inr (Or.inl ⟨by omega, heven⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hodd⟩))
  · -- The odd integer `b+4` lies strictly between the two odd branches.
    apply (growNS b hb hb6).le_frob
    intro hmem
    change (b + 4 = 0 ∨ (6 ≤ b + 4 ∧ (b + 4) % 2 = 0) ∨ b + 4 = b ∨
      (b + 6 ≤ b + 4 ∧ (b + 4) % 2 = 1)) at hmem
    omega

/-- The conductor of `S_b` is `b+5`. -/
lemma growNS_conductor (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5) :
    (growNS b hb hb6).conductor = b + 5 := by
  -- The project defines the conductor as one more than the Frobenius number.
  change (growNS b hb hb6).frob + 1 = b + 5
  rw [growNS_frob]

end

end Paper16
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- From degree six onward, the lower Möbius sum for `T` gains exactly the
summand at `d-3` when `d-1` is replaced by `d`. -/
lemma unboundedBase_pairs_insert {d : ℕ} (hd : 6 ≤ d) :
    (Finset.range d).filter
        (fun z => z ∈ unboundedBaseNS ∧ d - z ∈ unboundedBaseNS) =
      insert (d - 3) ((Finset.range (d - 1)).filter
        (fun z => z ∈ unboundedBaseNS ∧ d - 1 - z ∈ unboundedBaseNS)) := by
  ext z
  -- Expand membership in `T`; truncated subtraction is handled by `omega`.
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  change (z < d ∧ ((z = 0 ∨ 3 ≤ z) ∧ (d - z = 0 ∨ 3 ≤ d - z))) ↔
    z = d - 3 ∨ (z < d - 1 ∧
      ((z = 0 ∨ 3 ≤ z) ∧ (d - 1 - z = 0 ∨ 3 ≤ d - 1 - z)))
  omega

/-- The order-three recurrence for the Möbius function of `T`, in degrees at
least six. -/
lemma muS_unboundedBase_recur_of_six_le {d : ℕ} (hd : 6 ≤ d) :
    muS unboundedBaseNS d =
      muS unboundedBaseNS (d - 1) - muS unboundedBaseNS (d - 3) := by
  have hdmem : d ∈ unboundedBaseNS := Or.inr (by omega)
  have hdprev : d - 1 ∈ unboundedBaseNS := Or.inr (by omega)
  -- Use the defining negative lower sums at `d` and `d-1`.
  rw [muS_eq_neg_sum_range hdmem (by omega),
    muS_eq_neg_sum_range hdprev (by omega), unboundedBase_pairs_insert hd]
  have hnot : d - 3 ∉ (Finset.range (d - 1)).filter
      (fun z => z ∈ unboundedBaseNS ∧ d - 1 - z ∈ unboundedBaseNS) := by
    -- At the prospective new index the complementary difference is two.
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro hlt hmem
    change (d - 3 = 0 ∨ 3 ≤ d - 3) at hmem
    change ¬(d - 1 - (d - 3) = 0 ∨ 3 ≤ d - 1 - (d - 3))
    omega
  -- The inserted summand is precisely `μ_T(d-3)`.
  rw [Finset.sum_insert hnot]
  ring

/-- The initial Möbius values of `T` through degree five. -/
lemma muS_unboundedBase_initial :
    muS unboundedBaseNS 0 = 1 ∧ muS unboundedBaseNS 1 = 0 ∧
      muS unboundedBaseNS 2 = 0 ∧ muS unboundedBaseNS 3 = -1 ∧
      muS unboundedBaseNS 4 = -1 ∧ muS unboundedBaseNS 5 = -1 := by
  -- Degrees one and two are outside `T`.
  have h1 : muS unboundedBaseNS 1 = 0 := by
    apply muS_of_not_mem
    change ¬(1 = 0 ∨ 3 ≤ 1)
    omega
  have h2 : muS unboundedBaseNS 2 = 0 := by
    apply muS_of_not_mem
    change ¬(2 = 0 ∨ 3 ≤ 2)
    omega
  -- The only lower summand in degrees three, four and five is degree zero.
  have h3pairs : (Finset.range 3).filter
      (fun z => z ∈ unboundedBaseNS ∧ 3 - z ∈ unboundedBaseNS) = {0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    change (z < 3 ∧ ((z = 0 ∨ 3 ≤ z) ∧ (3 - z = 0 ∨ 3 ≤ 3 - z))) ↔ z = 0
    omega
  have h4pairs : (Finset.range 4).filter
      (fun z => z ∈ unboundedBaseNS ∧ 4 - z ∈ unboundedBaseNS) = {0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    change (z < 4 ∧ ((z = 0 ∨ 3 ≤ z) ∧ (4 - z = 0 ∨ 3 ≤ 4 - z))) ↔ z = 0
    omega
  have h5pairs : (Finset.range 5).filter
      (fun z => z ∈ unboundedBaseNS ∧ 5 - z ∈ unboundedBaseNS) = {0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    change (z < 5 ∧ ((z = 0 ∨ 3 ≤ z) ∧ (5 - z = 0 ∨ 3 ≤ 5 - z))) ↔ z = 0
    omega
  have h3 : muS unboundedBaseNS 3 = -1 := by
    rw [muS_eq_neg_sum_range (Or.inr (by omega)) (by omega), h3pairs]
    simp [muS_zero]
  have h4 : muS unboundedBaseNS 4 = -1 := by
    rw [muS_eq_neg_sum_range (Or.inr (by omega)) (by omega), h4pairs]
    simp [muS_zero]
  have h5 : muS unboundedBaseNS 5 = -1 := by
    rw [muS_eq_neg_sum_range (Or.inr (by omega)) (by omega), h5pairs]
    simp [muS_zero]
  exact ⟨muS_zero _, h1, h2, h3, h4, h5⟩

/-- Full identification of the sequence `a` with `Paper16.muS` on `T`. -/
theorem muS_unboundedBase_eq_a (n : ℕ) :
    muS unboundedBaseNS n = _root_.Paper16.a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := muS_unboundedBase_initial
    by_cases hn4 : n < 4
    · -- The four initial values agree definitionally with `a`.
      interval_cases n <;> assumption
    by_cases hn6 : 6 ≤ n
    · -- Both functions satisfy the same order-three recurrence.
      rw [muS_unboundedBase_recur_of_six_le hn6]
      rw [ih (n - 1) (by omega), ih (n - 3) (by omega)]
      exact (_root_.Paper16.a_sub (n := n) (by omega)).symm
    · -- Degrees four and five were computed from the singleton lower sums.
      have hn : n = 4 ∨ n = 5 := by omega
      rcases hn with rfl | rfl
      · simpa using h4
      · simpa using h5

/-- The same identification using the independent `NS.muS` definition. -/
theorem NS_muS_unboundedBase_eq_a (n : ℕ) :
    NS.muS unboundedBaseNS n = _root_.Paper16.a n := by
  rw [muS_NS_eq, muS_unboundedBase_eq_a]

end

end Paper16
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- In an even degree below `2b`, a lower Möbius summand for `S_b` must be
even: otherwise both it and its complement are odd elements, hence at least
`b`, and their sum is at least `2b`. -/
lemma grow_summand_even {b : ℕ} {hb : 11 ≤ b} {hb6 : b % 6 = 5}
    {n z : ℕ} (hn : n < b) (hz : z < 2 * n)
    (hzS : z ∈ growNS b hb hb6)
    (hcompS : 2 * n - z ∈ growNS b hb hb6) : z % 2 = 0 := by
  have hbodd : b % 2 = 1 := by omega
  have h2nb : 2 * n < 2 * b := by omega
  have hzle : z ≤ 2 * n := by omega
  by_contra hzeven
  have hzodd : z % 2 = 1 := by omega
  have hcompodd : (2 * n - z) % 2 = 1 := by omega
  -- An odd member of the explicit carrier is at least `b`.
  have hzge : b ≤ z := by
    change (z = 0 ∨ (6 ≤ z ∧ z % 2 = 0) ∨ z = b ∨
      (b + 6 ≤ z ∧ z % 2 = 1)) at hzS
    omega
  have hcompge : b ≤ 2 * n - z := by
    change (2 * n - z = 0 ∨ (6 ≤ 2 * n - z ∧ (2 * n - z) % 2 = 0) ∨
      2 * n - z = b ∨ (b + 6 ≤ 2 * n - z ∧ (2 * n - z) % 2 = 1)) at hcompS
    omega
  omega

/-- The even Möbius coefficients of `S_b` below degree `2b` are exactly the
sequence `a`.  The proof maps a lower summand `w` for `T` to `2*w` for `S_b`. -/
theorem muS_growNS_two_mul (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5) :
    ∀ n : ℕ, n < b →
      muS (growNS b hb hb6) (2 * n) = _root_.Paper16.a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn0 : n = 0
    · -- Degree zero is the diagonal Möbius value.
      subst n
      simp [muS_zero]
    by_cases hn3 : 3 ≤ n
    · have h2nmem : 2 * n ∈ growNS b hb hb6 := by
        -- For `n ≥ 3`, `2*n` lies in the even tail.
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      have hnmem : n ∈ unboundedBaseNS := Or.inr hn3
      -- Expand both Möbius functions as negative sums over lower pairs.
      rw [muS_eq_neg_sum_range h2nmem (by omega),
        ← muS_unboundedBase_eq_a n, muS_eq_neg_sum_range hnmem hn0]
      congr 1
      symm
      -- The doubling map is a bijection between the two filtered ranges.
      apply Finset.sum_bij (fun w _ => 2 * w)
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwlt, hwS, hcompS⟩
        have hwlt' : w < n := Finset.mem_range.mp hwlt
        change w = 0 ∨ 3 ≤ w at hwS
        change n - w = 0 ∨ 3 ≤ n - w at hcompS
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · change 2 * w = 0 ∨ (6 ≤ 2 * w ∧ (2 * w) % 2 = 0) ∨
            2 * w = b ∨ (b + 6 ≤ 2 * w ∧ (2 * w) % 2 = 1)
          omega
        · change 2 * n - 2 * w = 0 ∨
            (6 ≤ 2 * n - 2 * w ∧ (2 * n - 2 * w) % 2 = 0) ∨
            2 * n - 2 * w = b ∨
            (b + 6 ≤ 2 * n - 2 * w ∧ (2 * n - 2 * w) % 2 = 1)
          omega
      · -- Doubling is injective on natural numbers.
        intro w₁ hw₁ w₂ hw₂ heq
        omega
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzlt, hzS, hcompS⟩
        have hzlt' : z < 2 * n := Finset.mem_range.mp hzlt
        have hzle : z ≤ 2 * n := by omega
        have hbodd : b % 2 = 1 := by omega
        have hzeven : z % 2 = 0 := grow_summand_even hn hzlt' hzS hcompS
        have hcompeven : (2 * n - z) % 2 = 0 := by omega
        -- Parity removes the two odd branches from both memberships.
        have hzchar : z = 0 ∨ 6 ≤ z := by
          change (z = 0 ∨ (6 ≤ z ∧ z % 2 = 0) ∨ z = b ∨
            (b + 6 ≤ z ∧ z % 2 = 1)) at hzS
          omega
        have hcompchar : 2 * n - z = 0 ∨ 6 ≤ 2 * n - z := by
          change (2 * n - z = 0 ∨
            (6 ≤ 2 * n - z ∧ (2 * n - z) % 2 = 0) ∨ 2 * n - z = b ∨
            (b + 6 ≤ 2 * n - z ∧ (2 * n - z) % 2 = 1)) at hcompS
          omega
        -- Halving gives the unique preimage in the lower pairs for `T`.
        refine ⟨z / 2, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          have hzeq : 2 * (z / 2) = z := by omega
          have hcompeq : 2 * n - z = 2 * (n - z / 2) := by omega
          refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
          · change z / 2 = 0 ∨ 3 ≤ z / 2
            omega
          · change n - z / 2 = 0 ∨ 3 ≤ n - z / 2
            omega
        · omega
      · -- Every source index is smaller, so strong induction identifies it.
        intro w hw
        have hwlt : w < n := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
        rw [ih w hwlt (by omega), muS_unboundedBase_eq_a]
    · -- Degrees two and four are gaps of `S_b`, and `a₁=a₂=0`.
      have hsmall : n = 1 ∨ n = 2 := by omega
      have hnot : 2 * n ∉ growNS b hb hb6 := by
        change ¬(2 * n = 0 ∨ (6 ≤ 2 * n ∧ (2 * n) % 2 = 0) ∨
          2 * n = b ∨ (b + 6 ≤ 2 * n ∧ (2 * n) % 2 = 1))
        have hbodd : b % 2 = 1 := by omega
        omega
      rw [muS_of_not_mem hnot]
      rcases hsmall with rfl | rfl <;> simp

/-- The same coefficient transfer using the independent `NS.muS` definition. -/
theorem NS_muS_growNS_two_mul (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5)
    (n : ℕ) (hn : n < b) :
    NS.muS (growNS b hb hb6) (2 * n) = _root_.Paper16.a n := by
  rw [muS_NS_eq, muS_growNS_two_mul b hb hb6 n hn]

/-- **Paper 16, `thm:growmu`.**  The semigroup `S_b` has multiplicity six,
conductor `b+5`, and its even Möbius coefficients for `n < b` are `a_n`. -/
theorem thm_growmu (b : ℕ) (hb : 11 ≤ b) (hb6 : b % 6 = 5) :
    (growNS b hb hb6).mult = 6 ∧
      (growNS b hb hb6).conductor = b + 5 ∧
      ∀ n : ℕ, n < b →
        muS (growNS b hb hb6) (2 * n) = _root_.Paper16.a n := by
  exact ⟨growNS_mult b hb hb6, growNS_conductor b hb hb6,
    muS_growNS_two_mul b hb hb6⟩

end

end Paper16
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The integral Möbius series of `T` is the previously defined series `A`. -/
theorem unboundedBase_mobiusSeries_eq_A :
    PowerSeries.mk (fun n => muS unboundedBaseNS n) = _root_.Paper16.A := by
  ext n
  -- Compare coefficients using the pointwise identification.
  simp [PowerSeries.coeff_mk, _root_.Paper16.A, muS_unboundedBase_eq_a]

/-- **Paper 16, `thm:unboundedmu`.**  The recurrence sequence is exactly the
semigroup Möbius sequence of `T`, has the displayed generating identity, and
is unbounded in both signs. -/
theorem thm_unboundedmu :
    (∀ n : ℕ, NS.muS unboundedBaseNS n = _root_.Paper16.a n) ∧
    (PowerSeries.mk (fun n => muS unboundedBaseNS n) = _root_.Paper16.A) ∧
    (1 - PowerSeries.X + PowerSeries.X ^ 3) * _root_.Paper16.A =
      (1 - PowerSeries.X : PowerSeries ℤ) ∧
    (_root_.Paper16.a 0 = 1 ∧ _root_.Paper16.a 1 = 0 ∧
      _root_.Paper16.a 2 = 0 ∧ _root_.Paper16.a 3 = -1 ∧
      ∀ n ≥ 4, _root_.Paper16.a n = _root_.Paper16.a (n - 1) -
        _root_.Paper16.a (n - 3)) ∧
    (∀ B : ℤ, ∃ n, B < _root_.Paper16.a n) ∧
    (∀ B : ℤ, ∃ n, _root_.Paper16.a n < B) := by
  refine ⟨NS_muS_unboundedBase_eq_a, unboundedBase_mobiusSeries_eq_A,
    _root_.Paper16.generating_mobius, ?_, _root_.Paper16.unbounded_above,
    _root_.Paper16.unbounded_below⟩
  -- The recurrence is valid already at three, hence certainly from four.
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro n hn
  exact _root_.Paper16.a_sub (by omega)

/-- A convenient parameter `b ≡ 5 (mod 6)` large enough to realize the `n`-th
coefficient below the conductor. -/
def growParameter (n : ℕ) : ℕ := 6 * (n + 1) + 5

/-- Every sequence value occurs below the conductor of an explicit `S_b`. -/
theorem exists_growNS_realizes (n : ℕ) :
    ∃ S : NS, 2 * n < S.conductor ∧ muS S (2 * n) = _root_.Paper16.a n := by
  let b := growParameter n
  have hb : 11 ≤ b := by dsimp [b, growParameter]; omega
  have hb6 : b % 6 = 5 := by dsimp [b, growParameter]; omega
  have hnb : n < b := by dsimp [b, growParameter]; omega
  refine ⟨growNS b hb hb6, ?_, muS_growNS_two_mul b hb hb6 n hnb⟩
  -- In fact `2*n < b < b+5` for the chosen parameter.
  rw [growNS_conductor]
  dsimp [b, growParameter]
  omega

/-- Absolute Möbius values below the conductor are unbounded. -/
theorem cor_unboundedbelow_abs (B : ℤ) :
    ∃ S : NS, ∃ x : ℕ, x < S.conductor ∧ B < |muS S x| := by
  obtain ⟨n, hn⟩ := _root_.Paper16.unbounded_abs B
  obtain ⟨S, hxc, hmu⟩ := exists_growNS_realizes n
  refine ⟨S, 2 * n, hxc, ?_⟩
  rwa [hmu]

/-- Positive Möbius values below the conductor are unbounded above. -/
theorem cor_unboundedbelow_pos (B : ℤ) :
    ∃ S : NS, ∃ x : ℕ, x < S.conductor ∧ B < muS S x := by
  obtain ⟨n, hn⟩ := _root_.Paper16.unbounded_above B
  obtain ⟨S, hxc, hmu⟩ := exists_growNS_realizes n
  refine ⟨S, 2 * n, hxc, ?_⟩
  rwa [hmu]

/-- Negative Möbius values below the conductor are unbounded below. -/
theorem cor_unboundedbelow_neg (B : ℤ) :
    ∃ S : NS, ∃ x : ℕ, x < S.conductor ∧ muS S x < B := by
  obtain ⟨n, hn⟩ := _root_.Paper16.unbounded_below B
  obtain ⟨S, hxc, hmu⟩ := exists_growNS_realizes n
  refine ⟨S, 2 * n, hxc, ?_⟩
  rwa [hmu]

/-- **Paper 16, `cor:unboundedbelow`.**  Absolute Möbius values below the
conductor are unbounded, and both signs occur with arbitrarily large magnitude. -/
theorem cor_unboundedbelow :
    (∀ B : ℤ, ∃ S : NS, ∃ x : ℕ, x < S.conductor ∧ B < |muS S x|) ∧
    (∀ B : ℤ, ∃ S : NS, ∃ x : ℕ, x < S.conductor ∧ B < muS S x) ∧
    (∀ B : ℤ, ∃ S : NS, ∃ x : ℕ, x < S.conductor ∧ muS S x < B) := by
  exact ⟨cor_unboundedbelow_abs, cor_unboundedbelow_pos, cor_unboundedbelow_neg⟩

end

end Paper16
end NumericalSemigroup

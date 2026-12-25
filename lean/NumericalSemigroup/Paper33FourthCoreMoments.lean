import NumericalSemigroup.Paper33FourthCoreDefs

/-! # `prop:momentreduction`, algebraic part: moments over `B_d`

This file formalizes the moment identities of Proposition `prop:momentreduction`
of Paper 33 v4.  The two-dimensional triangle `tri2 d` is used to compute the
moments of `B_d`; all formulas are exact rational polynomial identities.
We also record the integer-scaled identities used for the modular moment
obstruction of Theorem `thm:primeobstruction`. -/

namespace NumericalSemigroup.Paper33

open scoped BigOperators
set_option linter.all false
noncomputable section

/-! ## Summation over the triangle `tri2 d` -/

/-- Fubini decomposition of a sum over `tri2 d` into row sums. -/
lemma sum_tri2 {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ tri2 d, f p =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i), f (i, j) := by
  rw [tri2, Finset.sum_biUnion (tri2_disjoint d)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_image]
  intro a ha b hb hEq
  exact congrArg Prod.snd hEq

/-- The triangle `tri2 d` is invariant under swapping the two coordinates. -/
lemma tri2_swap_image (d : ℕ) :
    (tri2 d).image (fun p : ℕ × ℕ => (p.2, p.1)) = tri2 d := by
  ext p
  simp only [Finset.mem_image, mem_tri2]
  constructor
  · rintro ⟨q, hq, rfl⟩
    omega
  · intro h
    refine ⟨(p.2, p.1), by omega, ?_⟩
    ext <;> rfl

/-- Summation symmetry: summing `f (j,i)` equals summing `f (i,j)` on `tri2 d`. -/
lemma sum_tri2_swap (d : ℕ) (f : ℕ × ℕ → ℚ) :
    ∑ p ∈ tri2 d, f (p.2, p.1) = ∑ p ∈ tri2 d, f p := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ((p.2, p.1) : ℕ × ℕ))
      (tri2 d : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    ext <;> simp_all
  rw [← Finset.sum_image hinj, tri2_swap_image]

/-! ## Power sums on `Finset.range` in `ℚ` -/

/-- `∑_{i=0}^d i^0 = d+1`. -/
lemma range_sum_zero (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), ((i : ℚ) ^ 0) = (d : ℚ) + 1 := by
  simp

/-- `∑_{i=0}^d i = d(d+1)/2`. -/
lemma range_sum_one (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (i : ℚ) = (d : ℚ) * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `∑_{i=0}^d i^2 = d(d+1)(2d+1)/6`. -/
lemma range_sum_two (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 2 =
      (d : ℚ) * (d + 1) * (2 * d + 1) / 6 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `∑_{i=0}^d i^3 = (d(d+1)/2)^2`. -/
lemma range_sum_three (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 3 =
      ((d : ℚ) * (d + 1) / 2) ^ 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `∑_{i=0}^d i^4 = d(d+1)(2d+1)(3d^2+3d-1)/30`. -/
lemma range_sum_four (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 4 =
      (d : ℚ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d - 1) / 30 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-! ## Shifted power sums `∑_{i<d} (i+1)^k` -/

/-- `∑_{i<d} (i+1) = d(d+1)/2`. -/
lemma range_shift_one (d : ℕ) :
    ∑ i ∈ Finset.range d, ((i : ℚ) + 1) = (d : ℚ) * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `∑_{i<d} (i+1)^2 = d(d+1)(2d+1)/6`. -/
lemma range_shift_two (d : ℕ) :
    ∑ i ∈ Finset.range d, ((i : ℚ) + 1) ^ 2 =
      (d : ℚ) * (d + 1) * (2 * d + 1) / 6 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `∑_{i<d} (i+1)^3 = (d(d+1)/2)^2`. -/
lemma range_shift_three (d : ℕ) :
    ∑ i ∈ Finset.range d, ((i : ℚ) + 1) ^ 3 =
      ((d : ℚ) * (d + 1) / 2) ^ 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-! ## First-coordinate sums over `tri2 d` -/

/-- `∑_{tri2 d} i = d(d+1)(d+2)/6`. -/
lemma tri_first_one (d : ℕ) :
    ∑ p ∈ tri2 d, (p.1 : ℚ) = (d : ℚ) * (d + 1) * (d + 2) / 6 := by
  -- evaluate the iterated sum and use the helper `triA1`
  have htriA : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (i : ℚ) * ((n + 1 - i : ℕ) : ℚ) =
        (n : ℚ) * (n + 1) * (n + 2) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hcongr : ∀ i ∈ Finset.range (m + 1),
            (i : ℚ) * (((m + 1 + 1 - i : ℕ)) : ℚ) =
              (i : ℚ) * (((m + 1 - i : ℕ)) : ℚ) + (i : ℚ) := by
          intro i hi
          have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
          have hsub : (m + 1 + 1 - i : ℕ) = (m + 1 - i) + 1 := by omega
          rw [hsub]
          push_cast
          ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
        have hlast : ((m + 1 : ℕ) : ℚ) *
            (((m + 1 + 1 - (m + 1) : ℕ)) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
          have h1 : m + 1 + 1 - (m + 1) = 1 := by omega
          rw [h1]
          push_cast
          ring
        rw [hlast, ih, range_sum_one m]
        push_cast
        ring
  rw [sum_tri2]
  calc ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1 - i), (i : ℚ)
      = ∑ i ∈ Finset.range (d + 1), (i : ℚ) * ((d + 1 - i : ℕ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ = (d : ℚ) * (d + 1) * (d + 2) / 6 := htriA d

/-- `∑_{tri2 d} i^2 = d(d+1)^2(d+2)/12`. -/
lemma tri_first_two (d : ℕ) :
    ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 =
      (d : ℚ) * (d + 1) ^ 2 * (d + 2) / 12 := by
  have htriA : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (i : ℚ) ^ 2 * ((n + 1 - i : ℕ) : ℚ) =
        (n : ℚ) * (n + 1) ^ 2 * (n + 2) / 12 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hcongr : ∀ i ∈ Finset.range (m + 1),
            (i : ℚ) ^ 2 * (((m + 1 + 1 - i : ℕ)) : ℚ) =
              (i : ℚ) ^ 2 * (((m + 1 - i : ℕ)) : ℚ) + (i : ℚ) ^ 2 := by
          intro i hi
          have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
          have hsub : (m + 1 + 1 - i : ℕ) = (m + 1 - i) + 1 := by omega
          rw [hsub]
          push_cast
          ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
        have hlast : ((m + 1 : ℕ) : ℚ) ^ 2 *
            (((m + 1 + 1 - (m + 1) : ℕ)) : ℚ) = ((m + 1 : ℕ) : ℚ) ^ 2 := by
          have h1 : m + 1 + 1 - (m + 1) = 1 := by omega
          rw [h1]
          push_cast
          ring
        rw [hlast, ih, range_sum_two m]
        push_cast
        ring
  rw [sum_tri2]
  calc ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1 - i), (i : ℚ) ^ 2
      = ∑ i ∈ Finset.range (d + 1),
          (i : ℚ) ^ 2 * ((d + 1 - i : ℕ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ = (d : ℚ) * (d + 1) ^ 2 * (d + 2) / 12 := htriA d

/-- `∑_{tri2 d} i^3 = d(d+1)(d+2)(3d^2+6d+1)/60`. -/
lemma tri_first_three (d : ℕ) :
    ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 3 =
      (d : ℚ) * (d + 1) * (d + 2) * (3 * d ^ 2 + 6 * d + 1) / 60 := by
  have htriA : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (i : ℚ) ^ 3 * ((n + 1 - i : ℕ) : ℚ) =
        (n : ℚ) * (n + 1) * (n + 2) * (3 * n ^ 2 + 6 * n + 1) / 60 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hcongr : ∀ i ∈ Finset.range (m + 1),
            (i : ℚ) ^ 3 * (((m + 1 + 1 - i : ℕ)) : ℚ) =
              (i : ℚ) ^ 3 * (((m + 1 - i : ℕ)) : ℚ) + (i : ℚ) ^ 3 := by
          intro i hi
          have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
          have hsub : (m + 1 + 1 - i : ℕ) = (m + 1 - i) + 1 := by omega
          rw [hsub]
          push_cast
          ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
        have hlast : ((m + 1 : ℕ) : ℚ) ^ 3 *
            (((m + 1 + 1 - (m + 1) : ℕ)) : ℚ) = ((m + 1 : ℕ) : ℚ) ^ 3 := by
          have h1 : m + 1 + 1 - (m + 1) = 1 := by omega
          rw [h1]
          push_cast
          ring
        rw [hlast, ih, range_sum_three m]
        push_cast
        ring
  rw [sum_tri2]
  calc ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1 - i), (i : ℚ) ^ 3
      = ∑ i ∈ Finset.range (d + 1),
          (i : ℚ) ^ 3 * ((d + 1 - i : ℕ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ = (d : ℚ) * (d + 1) * (d + 2) * (3 * d ^ 2 + 6 * d + 1) / 60 := htriA d

/-- Second-coordinate power sums over `tri2 d` (by swap symmetry). -/
lemma tri_second_one (d : ℕ) :
    ∑ p ∈ tri2 d, (p.2 : ℚ) = (d : ℚ) * (d + 1) * (d + 2) / 6 := by
  have h := sum_tri2_swap d (fun p => (p.1 : ℚ))
  have h' : ∑ p ∈ tri2 d, (p.2 : ℚ) = ∑ p ∈ tri2 d, (p.1 : ℚ) := by
    simpa using h
  exact h'.trans (tri_first_one d)

/-- `∑_{tri2 d} j^2 = d(d+1)^2(d+2)/12`. -/
lemma tri_second_two (d : ℕ) :
    ∑ p ∈ tri2 d, (p.2 : ℚ) ^ 2 = (d : ℚ) * (d + 1) ^ 2 * (d + 2) / 12 := by
  have h := sum_tri2_swap d (fun p => (p.1 : ℚ) ^ 2)
  have h' : ∑ p ∈ tri2 d, (p.2 : ℚ) ^ 2 = ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 := by
    simpa using h
  exact h'.trans (tri_first_two d)

/-- `∑_{tri2 d} j^3 = d(d+1)(d+2)(3d^2+6d+1)/60`. -/
lemma tri_second_three (d : ℕ) :
    ∑ p ∈ tri2 d, (p.2 : ℚ) ^ 3 =
      (d : ℚ) * (d + 1) * (d + 2) * (3 * d ^ 2 + 6 * d + 1) / 60 := by
  have h := sum_tri2_swap d (fun p => (p.1 : ℚ) ^ 3)
  have h' : ∑ p ∈ tri2 d, (p.2 : ℚ) ^ 3 = ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 3 := by
    simpa using h
  exact h'.trans (tri_first_three d)

/-- `∑_{tri2 d} i j = d(d-1)(d+1)(d+2)/24`. -/
lemma tri_xy (d : ℕ) :
    ∑ p ∈ tri2 d, (p.1 : ℚ) * (p.2 : ℚ) =
      (d : ℚ) * (d - 1) * (d + 1) * (d + 2) / 24 := by
  rw [sum_tri2]
  have hinner : ∀ i ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (d + 1 - i), (i : ℚ) * (j : ℚ) =
        (i : ℚ) * ((d : ℚ) - i) * ((d : ℚ) + 1 - i) / 2 := by
    intro i hi
    have hile : i ≤ d := by have := Finset.mem_range.mp hi; omega
    rw [← Finset.mul_sum]
    have hN : d + 1 - i = (d - i) + 1 := by omega
    rw [hN, range_sum_one (d - i)]
    have hcast : ((d - i : ℕ) : ℚ) = (d : ℚ) - (i : ℚ) := by
      rw [Nat.cast_sub hile]
    rw [hcast]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner]
  have hexp : ∀ i : ℚ,
      i * ((d : ℚ) - i) * ((d : ℚ) + 1 - i) / 2 =
        (((d : ℚ) * (d + 1) * i - (2 * d + 1) * i ^ 2 + i ^ 3) / 2) := by
    intro i; ring
  have hrewrite : ∑ i ∈ Finset.range (d + 1),
      ((i : ℚ) * ((d : ℚ) - i) * ((d : ℚ) + 1 - i) / 2) =
      ∑ i ∈ Finset.range (d + 1),
        (((d : ℚ) * (d + 1) * (i : ℚ) - (2 * d + 1) * (i : ℚ) ^ 2 + (i : ℚ) ^ 3) / 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    simpa using hexp (i : ℚ)
  rw [hrewrite]
  have hsum : ∑ i ∈ Finset.range (d + 1),
      (((d : ℚ) * (d + 1) * (i : ℚ) - (2 * d + 1) * (i : ℚ) ^ 2 + (i : ℚ) ^ 3) / 2) =
      ((d : ℚ) * (d + 1) * (∑ i ∈ Finset.range (d + 1), (i : ℚ))
        - (2 * d + 1) * (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 2)
        + (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 3)) / 2 := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, range_sum_one, range_sum_two, range_sum_three]
  push_cast
  ring

/-- `∑_{tri2 d} i^2 j = d(d-1)(d+1)(d+2)(2d+1)/120`. -/
lemma tri_x2y (d : ℕ) :
    ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) =
      (d : ℚ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1) / 120 := by
  rw [sum_tri2]
  have hinner : ∀ i ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (d + 1 - i), (i : ℚ) ^ 2 * (j : ℚ) =
        (i : ℚ) ^ 2 * ((d : ℚ) - i) * ((d : ℚ) + 1 - i) / 2 := by
    intro i hi
    have hile : i ≤ d := by have := Finset.mem_range.mp hi; omega
    rw [← Finset.mul_sum]
    have hN : d + 1 - i = (d - i) + 1 := by omega
    rw [hN, range_sum_one (d - i)]
    have hcast : ((d - i : ℕ) : ℚ) = (d : ℚ) - (i : ℚ) := by
      rw [Nat.cast_sub hile]
    rw [hcast]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner]
  have hexp : ∀ i : ℚ,
      i ^ 2 * ((d : ℚ) - i) * ((d : ℚ) + 1 - i) / 2 =
        (((d : ℚ) * (d + 1) * i ^ 2 - (2 * d + 1) * i ^ 3 + i ^ 4) / 2) := by
    intro i; ring
  have hrewrite : ∑ i ∈ Finset.range (d + 1),
      ((i : ℚ) ^ 2 * ((d : ℚ) - i) * ((d : ℚ) + 1 - i) / 2) =
      ∑ i ∈ Finset.range (d + 1),
        (((d : ℚ) * (d + 1) * (i : ℚ) ^ 2 - (2 * d + 1) * (i : ℚ) ^ 3 + (i : ℚ) ^ 4) / 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    simpa using hexp (i : ℚ)
  rw [hrewrite]
  have hsum : ∑ i ∈ Finset.range (d + 1),
      (((d : ℚ) * (d + 1) * (i : ℚ) ^ 2
        - (2 * d + 1) * (i : ℚ) ^ 3 + (i : ℚ) ^ 4) / 2) =
      ((d : ℚ) * (d + 1) * (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 2)
        - (2 * d + 1) * (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 3)
        + (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 4)) / 2 := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, range_sum_two, range_sum_three, range_sum_four]
  push_cast
  ring

/-- `∑_{tri2 d} i j^2 = d(d-1)(d+1)(d+2)(2d+1)/120` (swap symmetry). -/
lemma tri_xy2 (d : ℕ) :
    ∑ p ∈ tri2 d, (p.1 : ℚ) * (p.2 : ℚ) ^ 2 =
      (d : ℚ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1) / 120 := by
  have h := sum_tri2_swap d (fun p => (p.1 : ℚ) ^ 2 * (p.2 : ℚ))
  have h' : ∑ p ∈ tri2 d, (p.2 : ℚ) ^ 2 * (p.1 : ℚ) = ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) := by
    simpa [Prod.fst, Prod.snd] using h
  have h'' : ∑ p ∈ tri2 d, (p.1 : ℚ) * (p.2 : ℚ) ^ 2 = ∑ p ∈ tri2 d, (p.2 : ℚ) ^ 2 * (p.1 : ℚ) := by
    apply Finset.sum_congr rfl; intro p hp; ring
  exact h''.trans (h'.trans (tri_x2y d))

/-! ## Sums over the filtered triangles -/

/-- Image formula for sums over `bdryX`. -/
lemma sum_bdryX (d : ℕ) (f : P3 → ℚ) :
    ∑ u ∈ bdryX d, f u = ∑ p ∈ tri2 d, f ⟨0, p.1, p.2⟩ := by
  rw [bdryX, Finset.sum_image]
  intro a ha b hb h
  exact bdryX_map_inj h

/-- Image formula for sums over `bdryY`. -/
lemma sum_bdryY (d : ℕ) (f : P3 → ℚ) :
    ∑ u ∈ bdryY d, f u = ∑ p ∈ tri2Pos d, f ⟨p.1, 0, p.2⟩ := by
  rw [bdryY, Finset.sum_image]
  intro a ha b hb h
  exact bdryY_map_inj h

/-- Image formula for sums over `bdryZ`. -/
lemma sum_bdryZ (d : ℕ) (f : P3 → ℚ) :
    ∑ u ∈ bdryZ d, f u = ∑ p ∈ tri2Pos2 d, f ⟨p.1, p.2, 0⟩ := by
  rw [bdryZ, Finset.sum_image]
  intro a ha b hb h
  exact bdryZ_map_inj h

/-- Decomposition of a sum over `bdry d` into the three disjoint pieces. -/
lemma sum_bdry_decomp (d : ℕ) (f : P3 → ℚ) :
    ∑ u ∈ bdry d, f u =
      (∑ u ∈ bdryX d, f u) + (∑ u ∈ bdryY d, f u) + (∑ u ∈ bdryZ d, f u) := by
  show ∑ u ∈ bdryX d ∪ bdryY d ∪ bdryZ d, f u = _
  rw [Finset.sum_union (disjoint_bdryXY_bdryZ d),
    Finset.sum_union (disjoint_bdryX_bdryY d)]

/-- Splitting a sum over `tri2 d` into the row `i = 0` and `tri2Pos`. -/
lemma sum_tri2Pos_eq (d : ℕ) (f : ℕ × ℕ → ℚ) :
    ∑ p ∈ tri2Pos d, f p = ∑ p ∈ tri2 d, f p - ∑ p ∈ tri2Row0 d, f p := by
  have h := congrArg (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, f p)
    (tri2_eq_row0_union_pos d)
  rw [Finset.sum_union (disjoint_row0_pos d)] at h
  linarith

/-- Splitting a sum over `tri2Pos d` into the column `j = 0` and `tri2Pos2`. -/
lemma sum_tri2Pos2_eq (d : ℕ) (f : ℕ × ℕ → ℚ) :
    ∑ p ∈ tri2Pos2 d, f p =
      ∑ p ∈ tri2Pos d, f p - ∑ p ∈ tri2PosCol0 d, f p := by
  have h := congrArg (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, f p)
    (tri2Pos_eq_col0_union_pos2 d)
  rw [Finset.sum_union (disjoint_col0_pos2 d)] at h
  linarith

/-- A sum over the row `i = 0` is a one-dimensional range sum. -/
lemma sum_row0 (d : ℕ) (f : ℕ × ℕ → ℚ) :
    ∑ p ∈ tri2Row0 d, f p = ∑ j ∈ Finset.range (d + 1), f (0, j) := by
  rw [tri2Row0_eq_image, Finset.sum_image]
  intro a ha b hb h
  exact congrArg Prod.snd h

/-- A sum over the positive column is a one-dimensional range sum. -/
lemma sum_col0 (d : ℕ) (f : ℕ × ℕ → ℚ) :
    ∑ p ∈ tri2PosCol0 d, f p = ∑ i ∈ Finset.range d, f (i + 1, 0) := by
  rw [tri2PosCol0_eq_image, Finset.sum_image]
  intro a ha b hb h
  exact Nat.succ.inj (by simpa using congrArg Prod.fst h)

/-- First-coordinate `k`-th powers on `tri2Pos` equal those on `tri2` for `k≥1`. -/
lemma sum_tri2Pos_first_pow (d k : ℕ) (hk : k ≠ 0) :
    ∑ p ∈ tri2Pos d, (p.1 : ℚ) ^ k = ∑ p ∈ tri2 d, (p.1 : ℚ) ^ k := by
  rw [sum_tri2Pos_eq d (fun p => (p.1 : ℚ) ^ k), sum_row0]
  have hzero : ∑ j ∈ Finset.range (d + 1), ((0 : ℕ) : ℚ) ^ k = 0 := by
    simp [zero_pow hk]
  rw [hzero, sub_zero]

/-- Second-coordinate `k`-th powers on `tri2Pos`: total minus the row sum. -/
lemma sum_tri2Pos_second_pow_eq (d k : ℕ) :
    ∑ p ∈ tri2Pos d, (p.2 : ℚ) ^ k =
      (∑ p ∈ tri2 d, (p.2 : ℚ) ^ k) -
        (∑ j ∈ Finset.range (d + 1), (j : ℚ) ^ k) := by
  rw [sum_tri2Pos_eq d (fun p => (p.2 : ℚ) ^ k), sum_row0]

/-- First-coordinate powers on `tri2Pos2`: total tri2 minus column zero. -/
lemma sum_tri2Pos2_first_pow_eq (d k : ℕ) (hk : k ≠ 0) :
    ∑ p ∈ tri2Pos2 d, (p.1 : ℚ) ^ k =
      (∑ p ∈ tri2 d, (p.1 : ℚ) ^ k) -
        (∑ i ∈ Finset.range d, ((i : ℚ) + 1) ^ k) := by
  rw [sum_tri2Pos2_eq d (fun p => (p.1 : ℚ) ^ k),
    sum_tri2Pos_first_pow d k hk, sum_col0]
  simp [Nat.cast_add]

/-- Sums of `xy` over `tri2Pos2` equal the full triangle sums. -/
lemma sum_tri2Pos2_xy (d : ℕ) :
    ∑ p ∈ tri2Pos2 d, (p.1 : ℚ) * (p.2 : ℚ) =
      ∑ p ∈ tri2 d, (p.1 : ℚ) * (p.2 : ℚ) := by
  rw [sum_tri2Pos2_eq d (fun p => (p.1 : ℚ) * (p.2 : ℚ)),
    sum_tri2Pos_eq d (fun p => (p.1 : ℚ) * (p.2 : ℚ))]
  have hrow : ∑ p ∈ tri2Row0 d, (p.1 : ℚ) * (p.2 : ℚ) = 0 := by
    rw [sum_row0]; simp
  have hcol : ∑ p ∈ tri2PosCol0 d, (p.1 : ℚ) * (p.2 : ℚ) = 0 := by
    rw [sum_col0]; simp
  rw [hrow, hcol]; ring

/-- Sums of `x^2 y` over `tri2Pos2` equal the full triangle sums. -/
lemma sum_tri2Pos2_x2y (d : ℕ) :
    ∑ p ∈ tri2Pos2 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) =
      ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) := by
  rw [sum_tri2Pos2_eq d (fun p => (p.1 : ℚ) ^ 2 * (p.2 : ℚ)),
    sum_tri2Pos_eq d (fun p => (p.1 : ℚ) ^ 2 * (p.2 : ℚ))]
  have hrow : ∑ p ∈ tri2Row0 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) = 0 := by
    rw [sum_row0]; simp
  have hcol : ∑ p ∈ tri2PosCol0 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) = 0 := by
    rw [sum_col0]; simp
  rw [hrow, hcol]; ring

/-- Sums of `x y^2` over `tri2Pos2` equal the full triangle sums. -/
lemma sum_tri2Pos2_xy2 (d : ℕ) :
    ∑ p ∈ tri2Pos2 d, (p.1 : ℚ) * (p.2 : ℚ) ^ 2 =
      ∑ p ∈ tri2 d, (p.1 : ℚ) * (p.2 : ℚ) ^ 2 := by
  rw [sum_tri2Pos2_eq d (fun p => (p.1 : ℚ) * (p.2 : ℚ) ^ 2),
    sum_tri2Pos_eq d (fun p => (p.1 : ℚ) * (p.2 : ℚ) ^ 2)]
  have hrow : ∑ p ∈ tri2Row0 d, (p.1 : ℚ) * (p.2 : ℚ) ^ 2 = 0 := by
    rw [sum_row0]; simp
  have hcol : ∑ p ∈ tri2PosCol0 d, (p.1 : ℚ) * (p.2 : ℚ) ^ 2 = 0 := by
    rw [sum_col0]; simp
  rw [hrow, hcol]; ring

/-! ## Moment identities over `B_d` in `ℚ` -/

/-- `S_1 = ∑_{B_d} x = d(d+1)(2d+1)/6`. -/
lemma moment_S1_rat (d : ℕ) :
    ∑ u ∈ bdry d, (u.x : ℚ) = (d : ℚ) * (d + 1) * (2 * d + 1) / 6 := by
  rw [sum_bdry_decomp, sum_bdryX, sum_bdryY, sum_bdryZ]
  have hX : ∑ p ∈ tri2 d, ((⟨0, p.1, p.2⟩ : P3).x : ℚ) = 0 := by simp
  have hY : ∑ p ∈ tri2Pos d, ((⟨p.1, 0, p.2⟩ : P3).x : ℚ) =
      ∑ p ∈ tri2 d, (p.1 : ℚ) := by
    have h := sum_tri2Pos_first_pow d 1 (by norm_num)
    simpa using h
  have hZ : ∑ p ∈ tri2Pos2 d, ((⟨p.1, p.2, 0⟩ : P3).x : ℚ) =
      (∑ p ∈ tri2 d, (p.1 : ℚ)) - (∑ i ∈ Finset.range (d + 1), (i : ℚ)) := by
    have h := sum_tri2Pos2_first_pow_eq d 1 (by norm_num)
    simpa [range_shift_one, range_sum_one] using h
  rw [hX, hY, hZ, tri_first_one, range_sum_one]
  push_cast
  ring

/-- `S_2 = ∑_{B_d} x^2 = d(d+1)(d^2+d+1)/6`. -/
lemma moment_S2_rat (d : ℕ) :
    ∑ u ∈ bdry d, (u.x : ℚ) ^ 2 =
      (d : ℚ) * (d + 1) * (d ^ 2 + d + 1) / 6 := by
  rw [sum_bdry_decomp, sum_bdryX, sum_bdryY, sum_bdryZ]
  have hX : ∑ p ∈ tri2 d, ((⟨0, p.1, p.2⟩ : P3).x : ℚ) ^ 2 = 0 := by simp
  have hY : ∑ p ∈ tri2Pos d, ((⟨p.1, 0, p.2⟩ : P3).x : ℚ) ^ 2 =
      ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 := by
    have h := sum_tri2Pos_first_pow d 2 (by norm_num)
    simpa using h
  have hZ : ∑ p ∈ tri2Pos2 d, ((⟨p.1, p.2, 0⟩ : P3).x : ℚ) ^ 2 =
      (∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2) -
        (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 2) := by
    have h := sum_tri2Pos2_first_pow_eq d 2 (by norm_num)
    simpa [range_shift_two, range_sum_two] using h
  rw [hX, hY, hZ, tri_first_two, range_sum_two]
  push_cast
  ring

/-- `S_3 = ∑_{B_d} x^3 = d(d+1)(2d+1)(3d^2+3d+4)/60`. -/
lemma moment_S3_rat (d : ℕ) :
    ∑ u ∈ bdry d, (u.x : ℚ) ^ 3 =
      (d : ℚ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 4) / 60 := by
  rw [sum_bdry_decomp, sum_bdryX, sum_bdryY, sum_bdryZ]
  have hX : ∑ p ∈ tri2 d, ((⟨0, p.1, p.2⟩ : P3).x : ℚ) ^ 3 = 0 := by simp
  have hY : ∑ p ∈ tri2Pos d, ((⟨p.1, 0, p.2⟩ : P3).x : ℚ) ^ 3 =
      ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 3 := by
    have h := sum_tri2Pos_first_pow d 3 (by norm_num)
    simpa using h
  have hZ : ∑ p ∈ tri2Pos2 d, ((⟨p.1, p.2, 0⟩ : P3).x : ℚ) ^ 3 =
      (∑ p ∈ tri2 d, (p.1 : ℚ) ^ 3) -
        (∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ 3) := by
    have h := sum_tri2Pos2_first_pow_eq d 3 (by norm_num)
    simpa [range_shift_three, range_sum_three] using h
  rw [hX, hY, hZ, tri_first_three, range_sum_three]
  push_cast
  ring

/-- `S_{xy} = ∑_{B_d} x y = d(d-1)(d+1)(d+2)/24`. -/
lemma moment_Sxy_rat (d : ℕ) :
    ∑ u ∈ bdry d, (u.x : ℚ) * (u.y : ℚ) =
      (d : ℚ) * (d - 1) * (d + 1) * (d + 2) / 24 := by
  rw [sum_bdry_decomp, sum_bdryX, sum_bdryY, sum_bdryZ]
  have hX : ∑ p ∈ tri2 d, ((⟨0, p.1, p.2⟩ : P3).x : ℚ) *
      ((⟨0, p.1, p.2⟩ : P3).y : ℚ) = 0 := by simp
  have hY : ∑ p ∈ tri2Pos d, ((⟨p.1, 0, p.2⟩ : P3).x : ℚ) *
      ((⟨p.1, 0, p.2⟩ : P3).y : ℚ) = 0 := by simp
  have hZ : ∑ p ∈ tri2Pos2 d, ((⟨p.1, p.2, 0⟩ : P3).x : ℚ) *
      ((⟨p.1, p.2, 0⟩ : P3).y : ℚ) =
      ∑ p ∈ tri2 d, (p.1 : ℚ) * (p.2 : ℚ) := by
    simpa using sum_tri2Pos2_xy d
  rw [hX, hY, hZ, tri_xy]
  ring

/-- `S_{21} = ∑_{B_d} x^2 y = d(d-1)(d+1)(d+2)(2d+1)/120`. -/
lemma moment_S21_rat (d : ℕ) :
    ∑ u ∈ bdry d, (u.x : ℚ) ^ 2 * (u.y : ℚ) =
      (d : ℚ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1) / 120 := by
  rw [sum_bdry_decomp, sum_bdryX, sum_bdryY, sum_bdryZ]
  have hX : ∑ p ∈ tri2 d, ((⟨0, p.1, p.2⟩ : P3).x : ℚ) ^ 2 *
      ((⟨0, p.1, p.2⟩ : P3).y : ℚ) = 0 := by simp
  have hY : ∑ p ∈ tri2Pos d, ((⟨p.1, 0, p.2⟩ : P3).x : ℚ) ^ 2 *
      ((⟨p.1, 0, p.2⟩ : P3).y : ℚ) = 0 := by simp
  have hZ : ∑ p ∈ tri2Pos2 d, ((⟨p.1, p.2, 0⟩ : P3).x : ℚ) ^ 2 *
      ((⟨p.1, p.2, 0⟩ : P3).y : ℚ) =
      ∑ p ∈ tri2 d, (p.1 : ℚ) ^ 2 * (p.2 : ℚ) := by
    simpa using sum_tri2Pos2_x2y d
  rw [hX, hY, hZ, tri_x2y]
  ring

/-- `∑_{B_d} x y z = 0`. -/
lemma moment_Sxyz_rat (d : ℕ) :
    ∑ u ∈ bdry d, (u.x : ℚ) * (u.y : ℚ) * (u.z : ℚ) = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  have hzero := (mem_bdry.mp hu).2
  rcases hzero with h | h | h <;> simp [h]

/-! ## Integer moments and scaled identities -/

/-- Integer first moment `S_1 = ∑_{B_d} x`. -/
def zMomentX1 (d : ℕ) : ℤ := ∑ u ∈ bdry d, (u.x : ℤ)

/-- Integer second moment `S_2 = ∑_{B_d} x^2`. -/
def zMomentX2 (d : ℕ) : ℤ := ∑ u ∈ bdry d, ((u.x : ℤ) ^ 2)

/-- Integer third moment `S_3 = ∑_{B_d} x^3`. -/
def zMomentX3 (d : ℕ) : ℤ := ∑ u ∈ bdry d, ((u.x : ℤ) ^ 3)

/-- Integer mixed moment `S_{xy} = ∑_{B_d} x y`. -/
def zMomentXY (d : ℕ) : ℤ := ∑ u ∈ bdry d, (u.x : ℤ) * (u.y : ℤ)

/-- Integer mixed moment `S_{21} = ∑_{B_d} x^2 y`. -/
def zMomentX2Y (d : ℕ) : ℤ := ∑ u ∈ bdry d, ((u.x : ℤ) ^ 2) * (u.y : ℤ)

/-- Integer `xyz` moment. -/
def zMomentXYZ (d : ℕ) : ℤ := ∑ u ∈ bdry d, (u.x : ℤ) * (u.y : ℤ) * (u.z : ℤ)

/-- Scaled integer identity `6 S_1 = d(d+1)(2d+1)`. -/
lemma zMomentX1_six (d : ℕ) :
    6 * zMomentX1 d = (d : ℤ) * (d + 1) * (2 * d + 1) := by
  have hq := moment_S1_rat d
  have hlift : ((zMomentX1 d : ℤ) : ℚ) = ∑ u ∈ bdry d, (u.x : ℚ) := by
    simp [zMomentX1]
  have hcast : ((6 * zMomentX1 d : ℤ) : ℚ) =
      ((d : ℤ) * (d + 1) * (2 * d + 1) : ℚ) := by
    push_cast
    rw [hlift, hq]
    ring
  exact_mod_cast hcast

/-- Scaled integer identity `6 S_2 = d(d+1)(d^2+d+1)`. -/
lemma zMomentX2_six (d : ℕ) :
    6 * zMomentX2 d = (d : ℤ) * (d + 1) * (d ^ 2 + d + 1) := by
  have hq := moment_S2_rat d
  have hlift : ((zMomentX2 d : ℤ) : ℚ) = ∑ u ∈ bdry d, (u.x : ℚ) ^ 2 := by
    simp [zMomentX2]
  have hcast : ((6 * zMomentX2 d : ℤ) : ℚ) =
      ((d : ℤ) * (d + 1) * (d ^ 2 + d + 1) : ℚ) := by
    push_cast
    rw [hlift, hq]
    ring
  exact_mod_cast hcast

/-- Scaled integer identity `60 S_3 = d(d+1)(2d+1)(3d^2+3d+4)`. -/
lemma zMomentX3_sixty (d : ℕ) :
    60 * zMomentX3 d = (d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 4) := by
  have hq := moment_S3_rat d
  have hlift : ((zMomentX3 d : ℤ) : ℚ) = ∑ u ∈ bdry d, (u.x : ℚ) ^ 3 := by
    simp [zMomentX3]
  have hcast : ((60 * zMomentX3 d : ℤ) : ℚ) =
      ((d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 4) : ℚ) := by
    push_cast
    rw [hlift, hq]
    ring
  exact_mod_cast hcast

/-- Scaled integer identity `24 S_{xy} = d(d-1)(d+1)(d+2)`. -/
lemma zMomentXY_24 (d : ℕ) :
    24 * zMomentXY d = (d : ℤ) * (d - 1) * (d + 1) * (d + 2) := by
  have hq := moment_Sxy_rat d
  have hlift : ((zMomentXY d : ℤ) : ℚ) = ∑ u ∈ bdry d, (u.x : ℚ) * (u.y : ℚ) := by
    simp [zMomentXY]
  have hcast : ((24 * zMomentXY d : ℤ) : ℚ) =
      ((d : ℤ) * (d - 1) * (d + 1) * (d + 2) : ℚ) := by
    push_cast
    rw [hlift, hq]
    ring
  exact_mod_cast hcast

/-- Scaled integer identity `120 S_{21} = d(d-1)(d+1)(d+2)(2d+1)`. -/
lemma zMomentX2Y_120 (d : ℕ) :
    120 * zMomentX2Y d = (d : ℤ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1) := by
  have hq := moment_S21_rat d
  have hlift : ((zMomentX2Y d : ℤ) : ℚ) =
      ∑ u ∈ bdry d, (u.x : ℚ) ^ 2 * (u.y : ℚ) := by
    simp [zMomentX2Y]
  have hcast : ((120 * zMomentX2Y d : ℤ) : ℚ) =
      ((d : ℤ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1) : ℚ) := by
    push_cast
    rw [hlift, hq]
    ring
  exact_mod_cast hcast

/-- `S_{xyz} = 0` in integers. -/
lemma zMomentXYZ_zero (d : ℕ) : zMomentXYZ d = 0 := by
  have hlift : ((zMomentXYZ d : ℤ) : ℚ) =
      ∑ u ∈ bdry d, (u.x : ℚ) * (u.y : ℚ) * (u.z : ℚ) := by
    simp [zMomentXYZ]
  have hq := moment_Sxyz_rat d
  have : ((zMomentXYZ d : ℤ) : ℚ) = 0 := by rw [hlift, hq]
  exact_mod_cast this

/-- The integer coefficient `C_2 = 2(S_{xy} - S_2)`. -/
def C2 (d : ℕ) : ℤ := 2 * (zMomentXY d - zMomentX2 d)

/-- The integer coefficient `C_3 = 3(S_{21} - S_3)`. -/
def C3 (d : ℕ) : ℤ := 3 * (zMomentX2Y d - zMomentX3 d)

/-- The integer coefficient `C_4 = 3(S_3 - 3 S_{21})`. -/
def C4 (d : ℕ) : ℤ := 3 * (zMomentX3 d - 3 * zMomentX2Y d)

/-- Scaled identity `4 C_2 = -d(d+1)(d^2+d+2)`. -/
lemma C2_four (d : ℕ) :
    4 * C2 d = -((d : ℤ) * (d + 1) * (d ^ 2 + d + 2)) := by
  unfold C2
  have h1 := zMomentXY_24 d
  have h2 := zMomentX2_six d
  -- multiply h2 by 4 to align denominators 24
  have h2' : 24 * zMomentX2 d = 4 * ((d : ℤ) * (d + 1) * (d ^ 2 + d + 1)) := by
    have := congrArg (fun z : ℤ => 4 * z) h2
    ring_nf at this ⊢
    exact this
  have hmain : 24 * C2 d = -6 * ((d : ℤ) * (d + 1) * (d ^ 2 + d + 2)) := by
    unfold C2
    rw [show 24 * (2 * (zMomentXY d - zMomentX2 d)) =
      2 * (24 * zMomentXY d - 24 * zMomentX2 d) by ring,
      h1, h2']
    ring
  -- divide by 6 in ℤ (the RHS is divisible by 6)
  have h6 : 6 * (4 * C2 d) = 6 * (-((d : ℤ) * (d + 1) * (d ^ 2 + d + 2))) := by
    calc 6 * (4 * C2 d) = 24 * C2 d := by ring
      _ = -6 * ((d : ℤ) * (d + 1) * (d ^ 2 + d + 2)) := hmain
      _ = 6 * (-((d : ℤ) * (d + 1) * (d ^ 2 + d + 2))) := by ring
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h6

/-- Scaled identity `40 C_4 = d(d+1)(2d+1)(3d^2+3d+14)`. -/
lemma C4_forty (d : ℕ) :
    40 * C4 d =
      (d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 14) := by
  unfold C4
  have h1 := zMomentX3_sixty d
  have h2 := zMomentX2Y_120 d
  have h2' : 360 * zMomentX2Y d =
      3 * ((d : ℤ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1)) := by
    have := congrArg (fun z : ℤ => 3 * z) h2
    ring_nf at this ⊢
    exact this
  have h1' : 120 * zMomentX3 d =
      2 * ((d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 4)) := by
    have := congrArg (fun z : ℤ => 2 * z) h1
    ring_nf at this ⊢
    exact this
  have hmain : 360 * C4 d =
      9 * ((d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 14)) := by
    unfold C4
    rw [show 360 * (3 * (zMomentX3 d - 3 * zMomentX2Y d)) =
      9 * (120 * zMomentX3 d) - 27 * (120 * zMomentX2Y d) by ring,
      h1', h2]
    ring
  have h9 : 9 * (40 * C4 d) =
      9 * ((d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 14)) := by
    calc 9 * (40 * C4 d) = 360 * C4 d := by ring
      _ = 9 * ((d : ℤ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 14)) := hmain
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) h9

end

end NumericalSemigroup.Paper33

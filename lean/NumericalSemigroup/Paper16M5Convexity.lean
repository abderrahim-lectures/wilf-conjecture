import Mathlib

open scoped BigOperators

namespace Paper16.Moments

noncomputable section

/-- First real binomial moment of a finite vector. -/
def realC1 {g : ℕ} (x : Fin g → ℝ) : ℝ := ∑ i, x i

/-- Second real binomial moment. -/
def realC2 {g : ℕ} (x : Fin g → ℝ) : ℝ := ∑ i, x i * (x i - 1) / 2

/-- Third real binomial moment. -/
def realC3 {g : ℕ} (x : Fin g → ℝ) : ℝ :=
  ∑ i, x i * (x i - 1) * (x i - 2) / 6

/-- The fourth-moment polynomial on the gap polytope. -/
def T4 {g : ℕ} (x : Fin g → ℝ) : ℝ :=
  realC2 x - 2 * g * realC1 x + (g : ℝ) ^ 3

/-- The fifth-moment polynomial on the gap polytope. -/
def T5 {g : ℕ} (x : Fin g → ℝ) : ℝ :=
  realC3 x - 2 * g * realC2 x - (realC1 x) ^ 2 +
    3 * (g : ℝ) ^ 2 * realC1 x - (g : ℝ) ^ 4

/-- `lem:convex4`: strict convexity of the fourth moment on all of `ℝ^g`.
The proof gives the exact secant defect `a*b/2 * Σ (x_i-y_i)^2`. -/
theorem strictConvexOn_T4 {g : ℕ} : StrictConvexOn ℝ Set.univ (@T4 g) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hab' : b = 1 - a := by linarith
  have hscalar (u v : ℝ) :
      a * (u * (u - 1) / 2 - 2 * g * u) +
          b * (v * (v - 1) / 2 - 2 * g * v) -
        ((a * u + b * v) * (a * u + b * v - 1) / 2 -
          2 * g * (a * u + b * v)) = a * b / 2 * (u - v) ^ 2 := by
    rw [hab']
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => hscalar (x i) (y i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hsq : 0 < ∑ j, (x j - y j) ^ 2 := by
    apply Finset.sum_pos' (fun j _ => sq_nonneg (x j - y j))
    exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have hpos : 0 < a * b / 2 * ∑ j, (x j - y j) ^ 2 := by positivity
  change T4 (a • x + b • y) < a • T4 x + b • T4 y
  simp only [T4, realC1, realC2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcombo : (∑ i, (a * x i + b * y i)) = a * (∑ i, x i) + b * (∑ i, y i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcombo]
  have hconst : a * (g : ℝ) ^ 3 + b * (g : ℝ) ^ 3 = (g : ℝ) ^ 3 := by
    rw [← add_mul, hab, one_mul]
  nlinarith


/-- The gap polytope, with the two initial/step constraints written without
requiring a predecessor operation on `Fin g`. -/
def gapPolytope (g : ℕ) : Set (Fin g → ℝ) :=
  {x | (∀ i, i.val = 0 → 1 ≤ x i) ∧
    (∀ i j, j.val = i.val + 1 → 1 ≤ x j - x i) ∧
    (∀ i, x i ≤ 2 * i.val + 1)}

lemma convex_gapPolytope (g : ℕ) : Convex ℝ (gapPolytope g) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [gapPolytope, Set.mem_setOf_eq] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    calc
      1 = a * 1 + b * 1 := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i := add_le_add
        (mul_le_mul_of_nonneg_left (hx.1 i hi) ha.le)
        (mul_le_mul_of_nonneg_left (hy.1 i hi) hb.le)
      _ = (a • x + b • y) i := by simp
  · intro i j hij
    calc
      1 = a * 1 + b * 1 := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (x j - x i) + b * (y j - y i) := add_le_add
        (mul_le_mul_of_nonneg_left (hx.2.1 i j hij) ha.le)
        (mul_le_mul_of_nonneg_left (hy.2.1 i j hij) hb.le)
      _ = (a • x + b • y) j - (a • x + b • y) i := by simp; ring
  · intro i
    calc
      (a • x + b • y) i = a * x i + b * y i := by simp
      _ ≤ a * (2 * i.val + 1) + b * (2 * i.val + 1) := add_le_add
        (mul_le_mul_of_nonneg_left (hx.2.2 i) ha.le)
        (mul_le_mul_of_nonneg_left (hy.2.2 i) hb.le)
      _ = 2 * i.val + 1 := by rw [← add_mul, hab, one_mul]

/-- Scalar secant bound behind `lem:concave5`. -/
lemma fifth_scalar_secant {g : ℕ} {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hu : u ≤ 2 * g - 1) (hv : v ≤ 2 * g - 1) :
    a * (u * (u - 1) * (u - 2) / 6 - g * u * (u - 1)) +
        b * (v * (v - 1) * (v - 2) / 6 - g * v * (v - 1)) -
      ((a * u + b * v) * (a * u + b * v - 1) * (a * u + b * v - 2) / 6 -
        g * (a * u + b * v) * (a * u + b * v - 1)) ≤
      -(a * b) * (u - v) ^ 2 := by
  have hw : a * u + b * v ≤ 2 * g - 1 := by
    calc
      a * u + b * v ≤ a * (2 * g - 1) + b * (2 * g - 1) := add_le_add
        (mul_le_mul_of_nonneg_left hu ha.le) (mul_le_mul_of_nonneg_left hv hb.le)
      _ = 2 * g - 1 := by rw [← add_mul, hab, one_mul]
  have hfactor : (a * u + b * v + u + v) / 6 - (g + 1 / 2) ≤ -1 := by
    linarith
  have hid :
      a * (u * (u - 1) * (u - 2) / 6 - g * u * (u - 1)) +
          b * (v * (v - 1) * (v - 2) / 6 - g * v * (v - 1)) -
        ((a * u + b * v) * (a * u + b * v - 1) * (a * u + b * v - 2) / 6 -
          g * (a * u + b * v) * (a * u + b * v - 1)) =
        (a * b * (u - v) ^ 2) *
          ((a * u + b * v + u + v) / 6 - (g + 1 / 2)) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  rw [hid]
  calc
    (a * b * (u - v) ^ 2) * ((a * u + b * v + u + v) / 6 - (g + 1 / 2)) ≤
        (a * b * (u - v) ^ 2) * (-1) := mul_le_mul_of_nonneg_left hfactor hnonneg
    _ = -(a * b) * (u - v) ^ 2 := by ring

/-- `lem:concave5`: strict concavity on the gap polytope.  The secant
argument also yields the stated Hessian's upper bound by `-2I-2*11^T`. -/
theorem strictConcaveOn_T5 {g : ℕ} : StrictConcaveOn ℝ (gapPolytope g) (@T5 g) := by
  refine ⟨convex_gapPolytope g, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hu (i : Fin g) : x i ≤ 2 * (g : ℝ) - 1 := by
    have h := hx.2.2 i
    have hi : (i.val : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    linarith
  have hv (i : Fin g) : y i ≤ 2 * (g : ℝ) - 1 := by
    have h := hy.2.2 i
    have hi : (i.val : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    fifth_scalar_secant ha hb hab (hu i) (hv i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib] at hsum
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hsq : 0 < ∑ j, (x j - y j) ^ 2 := by
    apply Finset.sum_pos' (fun j _ => sq_nonneg (x j - y j))
    exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have hpos : 0 < a * b * ∑ j, (x j - y j) ^ 2 := by positivity
  have hquad :
      a * (-(realC1 x) ^ 2) + b * (-(realC1 y) ^ 2) -
        (-(a * realC1 x + b * realC1 y) ^ 2) =
      -(a * b) * (realC1 x - realC1 y) ^ 2 := by
    have hab' : b = 1 - a := by linarith
    rw [hab']
    ring
  have hsecond (z : Fin g → ℝ) :
      (∑ i, (g : ℝ) * z i * (z i - 1)) =
        2 * (g : ℝ) * ∑ i, z i * (z i - 1) / 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsecond x, hsecond y, hsecond (fun i => a * x i + b * y i)] at hsum
  simp only [realC1] at hquad
  change a • T5 x + b • T5 y < T5 (a • x + b • y)
  simp only [T5, realC1, realC2, realC3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcombo : (∑ i, (a * x i + b * y i)) = a * (∑ i, x i) + b * (∑ i, y i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcombo]
  have hconst : a * (g : ℝ) ^ 4 + b * (g : ℝ) ^ 4 = (g : ℝ) ^ 4 := by
    rw [← add_mul, hab, one_mul]
  nlinarith [sq_nonneg (realC1 x - realC1 y)]


/-- The `2^(g-1)` candidate sequences in `lem:vertices`. -/
def IsVertexSequence {g : ℕ} (v : Fin g → ℝ) : Prop :=
  (∀ i, i.val = 0 → v i = 1) ∧
    ∀ i j, j.val = i.val + 1 → v j = v i + 1 ∨ v j = 2 * (j.val : ℝ) + 1

lemma IsVertexSequence.mem_gapPolytope {g : ℕ} {v : Fin g → ℝ}
    (hv : IsVertexSequence v) : v ∈ gapPolytope g := by
  have hub : ∀ n : ℕ, ∀ hn : n < g, v ⟨n, hn⟩ ≤ 2 * (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0, hn⟩ : Fin g).val = 0 := rfl
      rw [hv.1 ⟨0, hn⟩ h0]
      norm_num
    | succ n ih =>
      intro hn
      have hn' : n < g := by omega
      rcases hv.2 ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl with hstep | hupper
      · rw [hstep]
        have h := ih hn'
        push_cast
        linarith
      · exact le_of_eq hupper
  refine ⟨fun i hi => (hv.1 i hi).ge, ?_, ?_⟩
  · intro i j hij
    rcases hv.2 i j hij with hstep | hupper
    · rw [hstep]
      ring_nf
      exact le_rfl
    · rw [hupper]
      have h := hub i.val i.isLt
      have hij' : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
      linarith
  · intro i
    have h := hub i.val i.isLt
    exact h

lemma IsVertexSequence.eq_zero_of_add_sub_mem {g : ℕ} {v z : Fin g → ℝ}
    (hv : IsVertexSequence v) (hp : v + z ∈ gapPolytope g)
    (hm : v - z ∈ gapPolytope g) : z = 0 := by
  have hrec : ∀ n : ℕ, ∀ hn : n < g, z ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hp' := hp.1 ⟨0, hn⟩ rfl
      have hm' := hm.1 ⟨0, hn⟩ rfl
      have hv' := hv.1 ⟨0, hn⟩ rfl
      simp only [Pi.add_apply, Pi.sub_apply] at hp' hm'
      rw [hv'] at hp' hm'
      have hz1 : z ⟨0, hn⟩ = 0 := by linarith
      exact hz1
    | succ n ih =>
      intro hn
      have hn' : n < g := by omega
      rcases hv.2 ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl with hstep | hupper
      · have hp' := hp.2.1 ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl
        have hm' := hm.2.1 ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl
        simp only [Pi.add_apply, Pi.sub_apply] at hp' hm'
        rw [hstep] at hp' hm'
        have hzero := ih hn'
        rw [hzero] at hp' hm'
        linarith
      · have hp' := hp.2.2 ⟨n + 1, hn⟩
        have hm' := hm.2.2 ⟨n + 1, hn⟩
        simp only [Pi.add_apply, Pi.sub_apply] at hp' hm'
        rw [hupper] at hp' hm'
        linarith
  funext i
  exact hrec i.val i.isLt

/-- The converse inclusion of `lem:vertices`: every displayed candidate is an
extreme point.  This is the direction-free half of the paper's proof. -/
theorem IsVertexSequence.mem_extremePoints {g : ℕ} {v : Fin g → ℝ}
    (hv : IsVertexSequence v) : v ∈ (gapPolytope g).extremePoints ℝ :=
  (convex_gapPolytope g).mem_extremePoints_iff_forall_add_sub.mpr
    ⟨hv.mem_gapPolytope, fun z hp hm => hv.eq_zero_of_add_sub_mem hp hm⟩

end

end Paper16.Moments

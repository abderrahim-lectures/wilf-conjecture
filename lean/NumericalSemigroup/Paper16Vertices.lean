import NumericalSemigroup.Paper16M5VerticesBase

open scoped BigOperators

namespace Paper16.Moments

noncomputable section

/-- `x ∈ gapPolytope g` forces `x 0 = 1`. -/
lemma gapPolytope_first {g : ℕ} {x : Fin g → ℝ} (hx : x ∈ gapPolytope g) :
    ∀ (i : Fin g), i.val = 0 → x i = 1 := by
  intro i hi
  have hge := hx.1 i hi
  have hle := hx.2.2 i
  have hle' : x i ≤ 1 := by simpa [hi] using hle
  linarith

/-- At an extreme point of `gapPolytope g`, every adjacent step is either a
unit step or reaches the upper bound. -/
lemma extreme_step {g : ℕ} {x : Fin g → ℝ}
    (hx : x ∈ gapPolytope g) (hext : x ∈ (gapPolytope g).extremePoints ℝ)
    {i j : Fin g} (hij : j.val = i.val + 1) :
    x j = x i + 1 ∨ x j = 2 * (j.val : ℝ) + 1 := by
  have he := ((convex_gapPolytope g).mem_extremePoints_iff_forall_add_sub).mp hext
  -- he.2 : x+z in S → x-z in S → z=0
  by_contra hnot
  have hnot' : ¬ (x j = x i + 1) ∧ ¬ (x j = 2 * (j.val : ℝ) + 1) := by
    push_neg at hnot ⊢; exact hnot
  have hstep_ge : 1 ≤ x j - x i := by
    have := hx.2.1 i j hij
    linarith
  have hup_le : x j ≤ 2 * (j.val : ℝ) + 1 := hx.2.2 j
  have hxj : x j ≠ x i + 1 := hnot'.1
  have hxup : x j ≠ 2 * (j.val : ℝ) + 1 := hnot'.2
  have hstep_strict : x i + 1 < x j := lt_of_le_of_ne (by linarith) (Ne.symm hxj)
  have hbelow : x j < 2 * (j.val : ℝ) + 1 := lt_of_le_of_ne hup_le hxup
  -- in y coordinates
  have hy_step : yOf x i < yOf x j := by
    dsimp [yOf]
    have hijR : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
    linarith
  have hy_up : yOf x j < j.val := by
    dsimp [yOf]; linarith
  let z : Fin g → ℝ := fun k => if yOf x k = yOf x j then 1 else 0
  have hpert := perturb_constant_block hx (a := i) (b := j) hij hy_step hy_up
  let z' : Fin g → ℝ := slackEpsilon x • z
  have hplus : x + z' ∈ gapPolytope g := hpert.1
  have hminus : x - z' ∈ gapPolytope g := hpert.2
  have hz'0 : z' = 0 := he.2 z' hplus hminus
  have hzj : z' j = slackEpsilon x := by simp [z', z]
  have hpos : 0 < slackEpsilon x := slackEpsilon_pos x
  rw [hz'0] at hzj
  simp at hzj
  linarith

/-- **Paper 16, `lem:vertices`**: the extreme points of `gapPolytope g` are
exactly the vertex sequences. -/
theorem gapPolytope_extremePoints_eq_vertexSequences (g : ℕ) :
    (gapPolytope g).extremePoints ℝ = {v | IsVertexSequence v} := by
  ext v
  constructor
  · intro hv
    have hvS : v ∈ gapPolytope g := hv.1
    refine ⟨gapPolytope_first hvS, ?_⟩
    intro i j hij
    exact extreme_step hvS hv hij
  · intro hv
    exact IsVertexSequence.mem_extremePoints hv

end

end Paper16.Moments

import NumericalSemigroup.Paper16M5Convexity

open scoped BigOperators

namespace Paper16.Moments

noncomputable section

/-- `y_i = x_i-(i+1)`, the coordinates used in the vertex proof. -/
def yOf {g : ℕ} (x : Fin g → ℝ) (i : Fin g) : ℝ := x i - (i.val + 1)

def upperSlack {g : ℕ} (x : Fin g → ℝ) (i : Fin g) : ℝ := i.val - yOf x i

def stepSlack {g : ℕ} (x : Fin g → ℝ) (i j : Fin g) : ℝ := yOf x j - yOf x i

/-- All strict affine slacks, with `1` inserted to make the set nonempty. -/
def slackSet {g : ℕ} (x : Fin g → ℝ) : Finset ℝ := by
  classical
  exact insert 1 (((Finset.univ.image (upperSlack x)) ∪
    ((Finset.univ ×ˢ Finset.univ).image (fun p => stepSlack x p.1 p.2))).filter (0 < ·))

lemma slackSet_nonempty {g : ℕ} (x : Fin g → ℝ) : (slackSet x).Nonempty := by
  classical
  exact ⟨1, by simp [slackSet]⟩

/-- A positive lower bound for every strict slack. -/
def slackEpsilon {g : ℕ} (x : Fin g → ℝ) : ℝ := (slackSet x).min' (slackSet_nonempty x)

lemma slackEpsilon_pos {g : ℕ} (x : Fin g → ℝ) : 0 < slackEpsilon x := by
  classical
  unfold slackEpsilon
  have h := (slackSet x).min'_mem (slackSet_nonempty x)
  simp only [slackSet, Finset.mem_insert, Finset.mem_filter] at h
  rcases h with h | h
  · change (slackSet x).min' (slackSet_nonempty x) = 1 at h
    rw [h]
    norm_num
  · exact h.2

lemma slackEpsilon_le_upper {g : ℕ} (x : Fin g → ℝ) {i : Fin g}
    (hi : 0 < upperSlack x i) : slackEpsilon x ≤ upperSlack x i := by
  classical
  apply Finset.min'_le
  simp only [slackSet, Finset.mem_insert, Finset.mem_filter]
  right
  refine ⟨?_, hi⟩
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma slackEpsilon_le_step {g : ℕ} (x : Fin g → ℝ) {i j : Fin g}
    (hij : 0 < stepSlack x i j) : slackEpsilon x ≤ stepSlack x i j := by
  classical
  apply Finset.min'_le
  simp only [slackSet, Finset.mem_insert, Finset.mem_filter]
  right
  refine ⟨?_, hij⟩
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_univ _⟩, rfl⟩

lemma monotone_yOf {g : ℕ} {x : Fin g → ℝ} (hx : x ∈ gapPolytope g) :
    Monotone (yOf x) := by
  cases g with
  | zero => intro i j; exact Fin.elim0 i
  | succ g =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have h := hx.2.1 i.castSucc i.succ (by simp)
    simp only [yOf]
    norm_num at h ⊢
    linarith

/-- The maximum-constant-block perturbation is feasible in both directions. -/
lemma perturb_constant_block {g : ℕ} {x : Fin g → ℝ} (hx : x ∈ gapPolytope g)
    {a b : Fin g} (hab : b.val = a.val + 1)
    (hstep : yOf x a < yOf x b) (hupper : yOf x b < b.val) :
    let z : Fin g → ℝ := fun i => if yOf x i = yOf x b then 1 else 0
    x + slackEpsilon x • z ∈ gapPolytope g ∧ x - slackEpsilon x • z ∈ gapPolytope g := by
  dsimp only
  let z : Fin g → ℝ := fun i => if yOf x i = yOf x b then 1 else 0
  have hy := monotone_yOf hx
  have heps : 0 ≤ slackEpsilon x := (slackEpsilon_pos x).le
  have hzero {i : Fin g} (hi : i.val = 0) : z i = 0 := by
    have hia : i ≤ a := by
      apply Fin.le_iff_val_le_val.mpr
      omega
    have hlt : yOf x i < yOf x b := lt_of_le_of_lt (hy hia) hstep
    simp [z, ne_of_lt hlt]
  have hups {i : Fin g} (hi : yOf x i = yOf x b) :
      slackEpsilon x ≤ upperSlack x i := by
    apply slackEpsilon_le_upper
    have hbi : b ≤ i := by
      apply Fin.le_iff_val_le_val.mpr
      by_contra hnot
      have hia : i ≤ a := by
        apply Fin.le_iff_val_le_val.mpr
        omega
      have hle := hy hia
      rw [hi] at hle
      exact (not_lt_of_ge hle) hstep
    have hbival : (b.val : ℝ) ≤ i.val := by exact_mod_cast hbi
    dsimp [upperSlack]
    rw [hi]
    exact sub_pos.mpr (lt_of_lt_of_le hupper hbival)
  have hsteps {i j : Fin g} (hij : j.val = i.val + 1)
      (hne : yOf x i ≠ yOf x j) : slackEpsilon x ≤ stepSlack x i j := by
    apply slackEpsilon_le_step
    have hijle : i ≤ j := by apply Fin.le_iff_val_le_val.mpr; omega
    exact sub_pos.mpr (lt_of_le_of_ne (hy hijle) hne)
  have hnonneg (i : Fin g) : 0 ≤ slackEpsilon x * z i := by
    apply mul_nonneg heps
    dsimp [z]
    split_ifs <;> norm_num
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hz : (if yOf x i = yOf x b then (1 : ℝ) else 0) = 0 := hzero hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, add_zero]
      exact hx.1 i hi
    · intro i j hij
      have hbase := hx.2.1 i j hij
      have hijR : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
      by_cases hi : yOf x i = yOf x b <;> by_cases hj : yOf x j = yOf x b
      · simpa [z, hi, hj] using hbase
      · have hne : yOf x i ≠ yOf x j := by rw [hi]; exact Ne.symm hj
        have he := hsteps hij hne
        dsimp [stepSlack, yOf] at he
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, hi, hj, if_true,
          if_false, mul_one, mul_zero, add_zero]
        nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, hi, hj, if_true,
          if_false, mul_one, mul_zero, add_zero]
        nlinarith [hnonneg i]
      · simpa [z, hi, hj] using hbase
    · intro i
      by_cases hi : yOf x i = yOf x b
      · have he := hups hi
        dsimp [upperSlack, yOf] at he
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, hi, if_true, mul_one]
        nlinarith
      · simpa [z, hi] using hx.2.2 i
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hz : (if yOf x i = yOf x b then (1 : ℝ) else 0) = 0 := hzero hi
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, sub_zero]
      exact hx.1 i hi
    · intro i j hij
      have hbase := hx.2.1 i j hij
      have hijR : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
      by_cases hi : yOf x i = yOf x b <;> by_cases hj : yOf x j = yOf x b
      · simpa [z, hi, hj] using hbase
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, hi, hj, if_true,
          if_false, mul_one, mul_zero, sub_zero]
        nlinarith [hnonneg j]
      · have hne : yOf x i ≠ yOf x j := by rw [hj]; exact hi
        have he := hsteps hij hne
        dsimp [stepSlack, yOf] at he
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, hi, hj, if_true,
          if_false, mul_one, mul_zero, sub_zero]
        nlinarith
      · simpa [z, hi, hj] using hbase
    · intro i
      have hle : x i - slackEpsilon x * z i ≤ x i := sub_le_self _ (hnonneg i)
      exact le_trans (by simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hle)
        (hx.2.2 i)

end

end Paper16.Moments

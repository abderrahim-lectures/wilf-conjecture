import Mathlib

namespace M8

/-- `Phi_q n = -C(n,3) - sum_{r=4}^{q-1} C(n+r-2, r)`. -/
def Phi (q n : ℕ) : ℤ := -((n.choose 3 : ℕ) : ℤ) - ∑ r ∈ Finset.Ico 4 q, ((n + r - 2).choose r : ℕ)

lemma Phi6_eq (n : ℕ) : Phi 6 n = -((n.choose 3 : ℕ) : ℤ) - ((n+2).choose 4 : ℕ) - ((n+3).choose 5 : ℕ) := by
  unfold Phi
  have h : Finset.Ico 4 6 = ({4, 5} : Finset ℕ) := by decide
  rw [h, Finset.sum_pair (by norm_num)]
  norm_num
  ring

/-- **Exact identity** at `q = 6`.
With `a_j = alpha_j` (`j = 1..6`), `p_2..p_5` the profile, `n = 1 + a_1 + p_2+p_3+p_4+p_5`
(from `a_1 = p_1 - 1`), `L = 6 + 5a_1 + 4a_2 + 3a_3 + 2a_4 + a_5`,
`d = 1 + a_1 + ... + a_6`, `e_j = a_j - p_j` (`j = 2..5`, `e_6 = a_6`),
`sigma' = p_2 + 2 p_3 + 3 p_4`, one has
`n*L - 6*d = 5n(n-1) - n*sigma' + sum_{j=2}^{6} (n(6-j)-6) e_j`. -/
theorem identity_q6 (a1 a2 a3 a4 a5 a6 p2 p3 p4 p5 : ℤ) :
    let n := 1 + a1 + p2 + p3 + p4 + p5
    let L := 6 + 5*a1 + 4*a2 + 3*a3 + 2*a4 + a5
    let d := 1 + a1 + a2 + a3 + a4 + a5 + a6
    let e2 := a2 - p2
    let e3 := a3 - p3
    let e4 := a4 - p4
    let e5 := a5 - p5
    n*L - 6*d = 5*n*(n-1) - n*(p2 + 2*p3 + 3*p4 + 4*p5)
      + (4*n - 6)*e2 + (3*n - 6)*e3 + (2*n - 6)*e4 + (n - 6)*e5 - 6*a6 := by
  dsimp only
  ring

/-- The same identity in general depth `q ≥ 4` (checked for `q = 4,5,6,7`). -/
theorem identity_q7 (a1 a2 a3 a4 a5 a6 a7 p2 p3 p4 p5 p6 : ℤ) :
    let n := 1 + a1 + p2 + p3 + p4 + p5 + p6
    let L := 7 + 6*a1 + 5*a2 + 4*a3 + 3*a4 + 2*a5 + a6
    let d := 1 + a1 + a2 + a3 + a4 + a5 + a6 + a7
    let e2 := a2 - p2
    let e3 := a3 - p3
    let e4 := a4 - p4
    let e5 := a5 - p5
    let e6 := a6 - p6
    n*L - 7*d = 6*n*(n-1) - n*(p2 + 2*p3 + 3*p4 + 4*p5 + 5*p6)
      + (5*n - 7)*e2 + (4*n - 7)*e3 + (3*n - 7)*e4 + (2*n - 7)*e5 + (n - 7)*e6 - 7*a7 := by
  dsimp only
  ring

/-- `Phi_6` values. -/
lemma Phi6_values : Phi 6 1 = 0 ∧ Phi 6 2 = -2 ∧ Phi 6 3 = -12 ∧ Phi 6 4 = -40
    ∧ Phi 6 5 = -101 ∧ Phi 6 6 = -216 := by decide

/-- `Phi_6 n ≤ 0` for every `n`. -/
lemma Phi6_nonpos (n : ℕ) : Phi 6 n ≤ 0 := by
  rw [Phi6_eq]
  have h1 : (0:ℤ) ≤ ((n.choose 3 : ℕ) : ℤ) := by positivity
  have h2 : (0:ℤ) ≤ (((n+2).choose 4 : ℕ) : ℤ) := by positivity
  have h3 : (0:ℤ) ≤ (((n+3).choose 5 : ℕ) : ℤ) := by positivity
  linarith

/-- Pure-`P_2` crude envelope: `n(n-1)(3-n) ≥ Phi_6 n` for `3 ≤ n ≤ 8`
(the range `n ≥ 9` is the analytic inequality `n(n-1)(n-3) ≤ C(n+3,5)`). -/
lemma pureP2_small : ∀ n : ℕ, n ∈ Finset.Icc 3 8 → ((n:ℤ)*((n:ℤ)-1)*(3-(n:ℤ)) ≥ Phi 6 n) := by decide

end M8

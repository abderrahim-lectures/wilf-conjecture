import Mathlib

/-!
# Paper 16: the finite depth-two dictionary

This file isolates the part of `thm:depth2dict`, `thm:depth2formulas`,
`cor:depth2sum`, `cor:depth2nonneg`, `prop:c1false`, and
`prop:c4strongfalse` which is independent of the Apéry-poset bridge.
Everything is computable except for the classical proofs of cardinality
bounds. No `native_decide` is used.
-/

open scoped BigOperators

namespace Paper16

/-- The addition map on an unordered pair. -/
def symSum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => a + b, by intro a b; exact Nat.add_comm a b⟩

/-- `U + U`, represented as the image of the unordered pairs in `U`. -/
def sumset (U : Finset ℕ) : Finset ℕ := U.sym2.image symSum

lemma mem_sumset {U : Finset ℕ} {x : ℕ} :
    x ∈ sumset U ↔ ∃ u ∈ U, ∃ v ∈ U, u + v = x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    induction p using Sym2.ind with
    | _ u v =>
      rw [Finset.mk_mem_sym2_iff] at hp
      exact ⟨u, hp.1, v, hp.2, by simp [symSum]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨s(u, v), Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩, by simp [symSum]⟩

/-- The two-level residue set `V = [1,N] \ U`. -/
def V (N : ℕ) (U : Finset ℕ) : Finset ℕ := Finset.Icc 1 N \ U

/-- Number of decomposable second-level residues. -/
def alphaCount (N : ℕ) (U : Finset ℕ) : ℕ := (V N U ∩ sumset U).card

/-- Number of ordered representations with sum in `V`. -/
def orderedReps (N : ℕ) (U : Finset ℕ) : ℕ :=
  ((U ×ˢ U).filter (fun p => p.1 + p.2 ∈ V N U)).card

/-- The integer formula asserted for the reduced Möbius value at depth two. -/
def muFormula (m N : ℕ) (U : Finset ℕ) : ℤ :=
  (m : ℤ) - 2 - (orderedReps N U : ℤ)

/-- The integer formula asserted for `W₀` at depth two. -/
def w0Formula (N ρ : ℕ) (U : Finset ℕ) : ℤ :=
  (U.card : ℤ) ^ 2 + (U.card : ℤ) - 2 * (alphaCount N U : ℤ) + (ρ : ℤ)

/-- The defect `G` in `cor:depth2sum`. -/
def defectG (N : ℕ) (U : Finset ℕ) : ℤ :=
  (orderedReps N U : ℤ) + 2 * (alphaCount N U : ℤ) -
    ((U.card : ℤ) ^ 2 + (U.card : ℤ) + (N : ℤ) - 1)

/-- The unordered-pair bound used in the proof of `cor:depth2nonneg`. -/
lemma alpha_le_choose (N : ℕ) (U : Finset ℕ) :
    alphaCount N U ≤ Nat.choose (U.card + 1) 2 := by
  calc
    alphaCount N U ≤ (sumset U).card := by
      unfold alphaCount
      exact Finset.card_le_card Finset.inter_subset_right
    _ ≤ U.sym2.card := by
      unfold sumset
      exact Finset.card_image_le
    _ = Nat.choose (U.card + 1) 2 := Finset.card_sym2 U

lemma two_mul_alpha_le (N : ℕ) (U : Finset ℕ) :
    2 * alphaCount N U ≤ U.card * (U.card + 1) := by
  have h := Nat.mul_le_mul_left 2 (alpha_le_choose N U)
  rw [Nat.two_mul_choose_two] at h
  simpa [Nat.add_sub_cancel, Nat.mul_comm] using h

/-- `cor:depth2nonneg`, in the exact arithmetic form of the dictionary. -/
theorem depthTwo_w0_ge_rho (N ρ : ℕ) (U : Finset ℕ) :
    (ρ : ℤ) ≤ w0Formula N ρ U := by
  have h := two_mul_alpha_le N U
  have hz : 2 * (alphaCount N U : ℤ) ≤ (U.card : ℤ) * ((U.card : ℤ) + 1) := by
    exact_mod_cast h
  unfold w0Formula
  nlinarith [sq_nonneg (U.card : ℤ)]

/-- In particular the formula for `W₀` is nonnegative. -/
theorem depthTwo_w0_nonneg (N ρ : ℕ) (U : Finset ℕ) :
    0 ≤ w0Formula N ρ U := by
  exact le_trans (by positivity) (depthTwo_w0_ge_rho N ρ U)

/-- `cor:depth2sum`: `W₀ + μhat = 2ρ - G`, with `m = N + ρ + 1`. -/
theorem depthTwo_sum (N ρ : ℕ) (U : Finset ℕ) :
    w0Formula N ρ U + muFormula (N + ρ + 1) N U =
      2 * (ρ : ℤ) - defectG N U := by
  unfold w0Formula muFormula defectG
  push_cast
  ring

/-- The vector `x` in the converse direction of `thm:depth2dict`.
The indices are `0,…,m-1`; the definition is total for convenience. -/
def depthTwoX (N : ℕ) (U : Finset ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ∈ U ∨ N < i then 1 else 2

@[simp] lemma depthTwoX_zero (N : ℕ) (U : Finset ℕ) : depthTwoX N U 0 = 0 := by
  simp [depthTwoX]

lemma depthTwoX_pos {N i : ℕ} (U : Finset ℕ) (hi : i ≠ 0) :
    0 < depthTwoX N U i := by
  rw [depthTwoX, if_neg hi]
  split_ifs <;> norm_num

lemma depthTwoX_le_two (N : ℕ) (U : Finset ℕ) (i : ℕ) :
    depthTwoX N U i ≤ 2 := by
  simp [depthTwoX]
  split_ifs <;> omega

lemma depthTwoX_eq_one_or_two {N i : ℕ} (U : Finset ℕ) (hi : i ≠ 0) :
    depthTwoX N U i = 1 ∨ depthTwoX N U i = 2 := by
  rw [depthTwoX, if_neg hi]
  split_ifs <;> simp

/-- Non-carry Kunz inequalities for every vector in the dictionary. -/
lemma depthTwoX_nonwrap (N : ℕ) (U : Finset ℕ) {m a b : ℕ}
    (ha : a < m) (hb : b < m) (hab : a + b < m) :
    depthTwoX N U (a + b) ≤ depthTwoX N U a + depthTwoX N U b := by
  by_cases ha0 : a = 0
  · subst a; simp
  by_cases hb0 : b = 0
  · subst b; simp
  have ha1 := depthTwoX_pos (N := N) U ha0
  have hb1 := depthTwoX_pos (N := N) U hb0
  have hsum2 := depthTwoX_le_two N U (a + b)
  omega

/-- Carry Kunz inequalities for every vector in the dictionary. -/
lemma depthTwoX_wrap (N : ℕ) (U : Finset ℕ) {m a b : ℕ}
    (ha : a < m) (hb : b < m) (hab : m < a + b) :
    depthTwoX N U (a + b - m) ≤ depthTwoX N U a + depthTwoX N U b + 1 := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 := depthTwoX_pos (N := N) U ha0
  have hb1 := depthTwoX_pos (N := N) U hb0
  have hsum2 := depthTwoX_le_two N U (a + b - m)
  omega

/-- The forward shape assumptions on a depth-two Kunz vector. -/
structure DepthTwoVector (m N : ℕ) (x : ℕ → ℕ) : Prop where
  zero : x 0 = 0
  one_or_two : ∀ i, 0 < i → i < m → x i = 1 ∨ x i = 2
  N_lt : N < m
  at_N : x N = 2
  suffix : ∀ i, N < i → i < m → x i = 1

/-- The set of level-one residues below `N`, as in `thm:depth2dict`. -/
def levelOneResidues (N : ℕ) (x : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun i => x i = 1)

lemma levelOneResidues_subset (N : ℕ) (x : ℕ → ℕ) :
    levelOneResidues N x ⊆ Finset.Icc 1 (N - 1) := by
  exact Finset.filter_subset _ _

/-- Forward direction of `thm:depth2dict`, at the Kunz-vector level. -/
theorem depthTwoVector_eq_depthTwoX {m N : ℕ} {x : ℕ → ℕ}
    (hx : DepthTwoVector m N x) :
    let U := levelOneResidues N x
    U ⊆ Finset.Icc 1 (N - 1) ∧
      ∀ i, i < m → x i = depthTwoX N U i := by
  dsimp only
  refine ⟨levelOneResidues_subset N x, ?_⟩
  intro i hi
  by_cases hi0 : i = 0
  · subst i; simp [hx.zero]
  by_cases hNi : N < i
  · simp [depthTwoX, hi0, hNi, hx.suffix i hNi hi]
  have hiN : i ≤ N := by omega
  have hx12 := hx.one_or_two i (by omega) hi
  by_cases hiN' : i = N
  · subst i
    simp [depthTwoX, hi0, hx.at_N, levelOneResidues]
  have hiLt : i < N := by omega
  have hmem : i ∈ levelOneResidues N x ↔ x i = 1 := by
    simp [levelOneResidues, show 1 ≤ i by omega, show i ≤ N - 1 by omega]
  by_cases hxi : x i = 1
  · simp [depthTwoX, hi0, hxi, hmem.mpr hxi]
  · have hxi2 : x i = 2 := hx12.resolve_left hxi
    simp [depthTwoX, hi0, hxi2, hmem, hxi, show ¬N < i by omega]

/-- Converse shape direction of `thm:depth2dict`. -/
theorem depthTwoVector_depthTwoX {m N : ℕ} (U : Finset ℕ)
    (hN : N < m) (hN0 : N ≠ 0) (hNU : N ∉ U) :
    DepthTwoVector m N (depthTwoX N U) := by
  refine ⟨depthTwoX_zero N U, ?_, hN, ?_, ?_⟩
  · intro i hi _; exact depthTwoX_eq_one_or_two U (by omega)
  · simp [depthTwoX, hN0, hNU]
  · intro i hi _; simp [depthTwoX, hi, show i ≠ 0 by omega]

/-- The first explicit counterexample, `prop:c1false`. -/
def c1U : Finset ℕ := {4, 5, 7, 13, 15, 16}

lemma c1_alpha : alphaCount 32 c1U = 19 := by decide
lemma c1_T : orderedReps 32 c1U = 36 := by decide
lemma c1_card : c1U.card = 6 := by decide
lemma c1_sumset : sumset c1U =
    {8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32} := by
  decide

/-- Arithmetic content of `prop:c1false`: the potential is `-1`. -/
theorem c1false_arithmetic :
    w0Formula 32 0 c1U = 4 ∧
    muFormula 33 32 c1U = -5 ∧
    w0Formula 32 0 c1U + muFormula 33 32 c1U = -1 := by
  rw [w0Formula, muFormula, c1_alpha, c1_T, c1_card]
  norm_num

/-- The strong-equality witness, `prop:c4strongfalse`. -/
def c4U : Finset ℕ := {2, 3, 7, 8, 12, 13, 15}

lemma c4_alpha : alphaCount 30 c4U = 21 := by decide
lemma c4_T : orderedReps 30 c4U = 43 := by decide
lemma c4_card : c4U.card = 7 := by decide

/-- Arithmetic content of `prop:c4strongfalse`: equality with nonzero terms. -/
theorem c4strongfalse_arithmetic :
    w0Formula 30 0 c4U = 14 ∧
    muFormula 31 30 c4U = -14 ∧
    w0Formula 30 0 c4U + muFormula 31 30 c4U = 0 := by
  rw [w0Formula, muFormula, c4_alpha, c4_T, c4_card]
  norm_num

/-- The second strong-equality witness in the paper. -/
def c4SecondU : Finset ℕ := {1, 3, 7, 10, 12, 16, 18}

lemma c4Second_alpha : alphaCount 36 c4SecondU = 22 := by decide
lemma c4Second_T : orderedReps 36 c4SecondU = 47 := by decide
lemma c4Second_card : c4SecondU.card = 7 := by decide

theorem c4second_arithmetic :
    w0Formula 36 0 c4SecondU = 12 ∧
    muFormula 37 36 c4SecondU = -12 := by
  rw [w0Formula, muFormula, c4Second_alpha, c4Second_T, c4Second_card]
  norm_num

end Paper16

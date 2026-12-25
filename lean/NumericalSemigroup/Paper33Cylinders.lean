import NumericalSemigroup.Paper33CylindersE

/-!
# Paper 33, Wave-2 workstream `cylinders`: root module

This is the root module for the `cylinders` workstream of Paper 33 v4.
It collects (via imports) the proofs of:

* `thm:sumgraphmatching` — the 2D bipartite sum-graph matching bound
  `β(Y) ≥ ⌊n/2⌋ + 1` (`NumericalSemigroup.Paper33.thm_sumgraphmatching`);
* the boundary corollary `ν(B'(Y)) ≥ β(Y) - 1`
  (`NumericalSemigroup.Paper33.cor_sumgraphmatching_boundary`);
* `thm:oddcylinders` — odd cylinders `Y × [0,2h+1]`
  (`NumericalSemigroup.Paper33.thm_oddcylinders`);
* `prop:evencylinders` — the even-cylinder reduction
  `vm(G(Y × [0,2h])) ≥ 2h β(Y) - 2 + γ(Y)` and the finite exact clause
  (explicit `EvenCylindersBridge` hypothesis);
* `thm:strongL2` — the middle-layer bound `γ(Y) ≥ ⌊n/2⌋ + 1`
  (conditional on the explicit `StrongL2Input` hypothesis, as permitted by
  the wave-2 brief);
* `thm:evencylinders` — injection-free RIT and the explicit margins for
  even cylinders `Y × [0,2h]` (conditional on `StrongL2Input`).

There are no forbidden proof tokens and no new axioms; all arithmetic is
exact natural/integer arithmetic.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

open FiniteClaims2 Cyl

/-! ## Middle-layer bound interface `thm:strongL2` -/

/-- Explicit bridge hypothesis for Theorem `thm:strongL2`: for every
nonempty finite 2D downset `Y` of size `n`, `γ(Y) ≥ ⌊n/2⌋ + 1`.
This is exactly the statement of the paper's Theorem `thm:strongL2`; the
wave-2 brief allows exposing it as an explicit hypothesis when the wave-1
`Paper33TwoD` module is not available as an import. -/
def StrongL2Input : Prop :=
  ∀ Y : Finset FCP2, IsDivset2 Y → Y.card / 2 + 1 ≤ gamma2 Y

/-- **Theorem `thm:strongL2`** (Paper 33 v4), conditional on
`StrongL2Input`: for every nonempty finite 2D downset `Y` of size `n`,
`γ(Y) ≥ ⌊n/2⌋ + 1`. -/
theorem thm_strongL2_input (h : StrongL2Input) (Y : Finset FCP2) (hY : IsDivset2 Y) :
    Y.card / 2 + 1 ≤ gamma2 Y :=
  h Y hY

/-! ## Odd cylinders re-export -/

/-- **Theorem `thm:oddcylinders`** (Paper 33 v4), root-namespace alias. -/
theorem thm_oddcylinders (Y : Finset Cyl.P2) (hY : IsDivset2 Y) (h : ℕ)
    (hn1 : n1 (cyl Y (2 * h + 1)) = 3) :
    (2 * (h + 1) * beta Y - 2 ≤ vm (cyl Y (2 * h + 1))) ∧
    ((4 : ℤ) * ((h : ℤ) + 1) * (2 * (beta Y : ℤ) - (Y.card : ℤ)) ≤
      margin (cyl Y (2 * h + 1))) ∧
    (Y.card % 2 = 0 → (8 : ℤ) * ((h : ℤ) + 1) ≤ margin (cyl Y (2 * h + 1))) ∧
    (Y.card % 2 = 1 → (4 : ℤ) * ((h : ℤ) + 1) ≤ margin (cyl Y (2 * h + 1))) :=
  Cyl.thm_oddcylinders Y hY h hn1

/-! ## `prop:evencylinders` -/

/-- **Proposition `prop:evencylinders` (reduction)**: for `X = Y × [0,2h]`
with `h ≥ 1`, `vm(G(X)) ≥ 2h β(Y) - 2 + γ(Y)`. -/
theorem prop_evencylinders_reduction (Y : Finset Cyl.P2) (hY : IsDivset2 Y)
    (h : ℕ) (hh : 1 ≤ h) :
    2 * h * beta Y - 2 + gamma2 Y ≤ vm (cyl Y (2 * h)) :=
  vm_cyl_even_reduction Y hY h hh

/-- **Proposition `prop:evencylinders`** (Paper 33 v4), packaged: the
general reduction holds unconditionally and the finite exact clause is the
explicit bridge `EvenCylindersBridge` (all `1,596` 2D downsets of size at
most `18` satisfy `2γ - |Y| ≥ 1`, with equality attained, plus the
unlooped-triangle obstruction at `Y = (6,6,4,3)`). -/
theorem prop_evencylinders (hB : EvenCylindersBridge) :
    (∀ (Y : Finset Cyl.P2) (h : ℕ), IsDivset2 Y → 1 ≤ h →
      2 * h * beta Y - 2 + gamma2 Y ≤ vm (cyl Y (2 * h))) ∧
    EvenCylindersBridge :=
  ⟨fun Y h hY hh => prop_evencylinders_reduction Y hY h hh, hB⟩

/-! ## `thm:evencylinders` -/

/-- A divset `X` with `|X₁| = 3` and nonnegative margin satisfies the RIT
inequality `(n1 X + 1) vm(G(X)) ≥ 2 |D(X)|`. -/
lemma faRITHolds_of_margin_nonneg {X : Finset P3} (hn1 : n1 X = 3)
    (hm : 0 ≤ margin X) : faRITHolds X := by
  unfold margin at hm
  rw [hn1] at hm
  norm_num at hm
  have hZm : (4 : ℤ) * (vm X : ℤ) ≥ 2 * (Dcount X : ℤ) := by
    omega
  unfold faRITHolds
  have hN : 4 * vm X ≥ 2 * Dcount X := by exact_mod_cast hZm
  rw [hn1]
  simpa using hN

/-- **Theorem `thm:evencylinders`** (Paper 33 v4): for a 2D downset `Y` of
size `n` and `X = Y × [0,2h]` with `h ≥ 1` and `|X₁| = 3`, the cylinder
satisfies RIT without any residue-injection hypothesis, and its margin
satisfies `M(X) ≥ 4(2h+1)` for even `n` and `M(X) ≥ 2(2h+1)` for odd `n`. -/
theorem thm_evencylinders (hStrong : StrongL2Input)
    (Y : Finset Cyl.P2) (hY : IsDivset2 Y) (h : ℕ) (hh : 1 ≤ h)
    (hn1 : n1 (cyl Y (2 * h)) = 3) :
    faRITHolds (cyl Y (2 * h)) ∧
    (Y.card % 2 = 0 →
      (4 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin (cyl Y (2 * h))) ∧
    (Y.card % 2 = 1 →
      (2 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin (cyl Y (2 * h))) := by
  classical
  set c := 2 * h with hcdef
  set X := cyl Y c with hXdef
  have hX : IsDivset X := isDivset_cyl hY c
  have hβ := thm_sumgraphmatching Y hY
  have hγ := hStrong Y hY
  let q := Y.card / 2 + 1
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hred := vm_cyl_even_reduction Y hY h hh
  -- matching bound `(2h+1) q - 2`
  have hvmq : (2 * h + 1) * q - 2 ≤ vm X := by
    have hmult : 2 * h * q ≤ 2 * h * beta Y := Nat.mul_le_mul_left (2 * h) hβ
    have hsub : 2 * h * q - 2 ≤ 2 * h * beta Y - 2 := Nat.sub_le_sub_right hmult 2
    have hadd : 2 * h * q - 2 + q ≤ 2 * h * beta Y - 2 + gamma2 Y := by
      omega
    have hprod : 2 ≤ 2 * h * q := by
      have h2h : 2 ≤ 2 * h := by omega
      calc 2 = 2 * 1 := by norm_num
        _ ≤ 2 * h * q := Nat.mul_le_mul h2h hq1
    have hform : (2 * h + 1) * q - 2 = 2 * h * q - 2 + q := by
      have hmulq : (2 * h + 1) * q = 2 * h * q + q := by
        rw [Nat.add_mul, one_mul]
      omega
    rw [hform]
    exact le_trans hadd hred
  -- margin lower bound
  have hm := margin_ge_of_vm hX hn1 hvmq
  have hprod2 : 2 ≤ (2 * h + 1) * q := by
    have h2h : 2 ≤ 2 * h + 1 := by omega
    calc 2 = 2 * 1 := by norm_num
      _ ≤ (2 * h + 1) * q := Nat.mul_le_mul h2h hq1
  have hcast_v : (((2 * h + 1) * q - 2 : ℕ) : ℤ) =
      (2 * (h : ℤ) + 1) * (q : ℤ) - 2 := by
    rw [Nat.cast_sub hprod2]
    push_cast
    ring
  have hcardX : ((X.card : ℕ) : ℤ) = (Y.card : ℤ) * (2 * (h : ℤ) + 1) := by
    have hc := card_cyl Y c
    have hceq : c + 1 = 2 * h + 1 := by dsimp [c]
    calc ((X.card : ℕ) : ℤ) = ((Y.card * (c + 1) : ℕ) : ℤ) := by
          rw [show X.card = Y.card * (c + 1) from hc]
      _ = (Y.card : ℤ) * ((c + 1 : ℕ) : ℤ) := by push_cast; ring
      _ = (Y.card : ℤ) * (2 * (h : ℤ) + 1) := by
          rw [hceq]; push_cast; ring
  have hmain : (2 : ℤ) * (2 * (h : ℤ) + 1) * (2 * (q : ℤ) - (Y.card : ℤ)) ≤
      margin X := by
    have hm2 := hm
    rw [hcast_v, hcardX] at hm2
    have heq : (2 : ℤ) * (2 * (h : ℤ) + 1) * (2 * (q : ℤ) - (Y.card : ℤ)) =
        4 * ((2 * (h : ℤ) + 1) * (q : ℤ) - 2) -
          2 * ((Y.card : ℤ) * (2 * (h : ℤ) + 1) - 4) := by ring
    rw [← heq] at hm2
    exact hm2
  -- `2q - n = 2` for even `n`, `1` for odd `n`
  have hdiff_even : Y.card % 2 = 0 →
      (2 : ℤ) * (q : ℤ) - (Y.card : ℤ) = 2 := by
    intro hp
    have hnat : Y.card = 2 * (Y.card / 2) := by
      have hdiv := Nat.div_add_mod Y.card 2
      have hmod := Nat.mod_lt Y.card (by norm_num : 0 < 2)
      omega
    have hn2 : (Y.card : ℤ) = 2 * ((Y.card / 2 : ℕ) : ℤ) := by exact_mod_cast hnat
    have hqcast : (q : ℤ) = ((Y.card / 2 : ℕ) : ℤ) + 1 := by
      simp [q]
    nlinarith
  have hdiff_odd : Y.card % 2 = 1 →
      (2 : ℤ) * (q : ℤ) - (Y.card : ℤ) = 1 := by
    intro hp
    have hnat : Y.card = 2 * (Y.card / 2) + 1 := by
      have hdiv := Nat.div_add_mod Y.card 2
      have hmod := Nat.mod_lt Y.card (by norm_num : 0 < 2)
      omega
    have hn2 : (Y.card : ℤ) = 2 * ((Y.card / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hnat
    have hqcast : (q : ℤ) = ((Y.card / 2 : ℕ) : ℤ) + 1 := by
      simp [q]
    nlinarith
  have hpar := Nat.mod_two_eq_zero_or_one Y.card
  refine ⟨?_, ?_, ?_⟩
  · -- RIT without injection: the margin is strictly positive
    have hdiff1 : (1 : ℤ) ≤ 2 * (q : ℤ) - (Y.card : ℤ) := by
      rcases hpar with hp | hp
      · rw [hdiff_even hp]; norm_num
      · rw [hdiff_odd hp]
    have hhpos : (1 : ℤ) ≤ 2 * (h : ℤ) + 1 := by omega
    have hmnonneg : 0 ≤ margin X := by nlinarith [hmain, hdiff1, hhpos]
    exact faRITHolds_of_margin_nonneg hn1 hmnonneg
  · intro hp
    have hde := hdiff_even hp
    have hhpos : (0 : ℤ) ≤ 2 * (h : ℤ) + 1 := by positivity
    show (4 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin (cyl Y (2 * h))
    change (4 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin X
    nlinarith [hmain, hde, hhpos]
  · intro hp
    have hdo := hdiff_odd hp
    have hhpos : (0 : ℤ) ≤ 2 * (h : ℤ) + 1 := by positivity
    show (2 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin (cyl Y (2 * h))
    change (2 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin X
    nlinarith [hmain, hdo, hhpos]

end NumericalSemigroup.Paper33

/-! ## Axiom audit (all headline declarations) -/

#print axioms NumericalSemigroup.Paper33.thm_sumgraphmatching
#print axioms NumericalSemigroup.Paper33.cor_sumgraphmatching_boundary
#print axioms NumericalSemigroup.Paper33.thm_oddcylinders
#print axioms NumericalSemigroup.Paper33.thm_strongL2_input
#print axioms NumericalSemigroup.Paper33.prop_evencylinders_reduction
#print axioms NumericalSemigroup.Paper33.prop_evencylinders
#print axioms NumericalSemigroup.Paper33.thm_evencylinders
#print axioms NumericalSemigroup.Paper33.faRITHolds_of_margin_nonneg

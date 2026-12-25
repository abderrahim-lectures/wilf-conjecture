import NumericalSemigroup.Paper33SimplexMinkowski
import NumericalSemigroup.Paper33WildFamily

/-!
# Paper 33 v4 — `thm:simplex` and `thm:ritmsimplices`

This root module formalizes the two labelled results of the `simplex-ritm`
workstream:

* `thm:simplex`: for every `d ≥ 2`, the simplex
  `S_d = {u ∈ ℕ³ : |u| ≤ d}` has no injective linear map
  `ℤ³ → ℤ/|S_d|` (i.e. no injective `u ↦ a·u mod m_d` on `S_d`).
  The cases `d ≥ 6` are proved unconditionally by the Minkowski
  convex-body theorem in `Paper33SimplexMinkowski.lean`.  The four small
  cases `d = 2,3,4,5` enter as the named explicit bridge
  `SimplexSmallNonInjective` (the paper's exact residue search).
* `thm:ritmsimplices`: for every `D ≥ 2` the simplex `Δ_D` satisfies
  `RIT_m` at every `M ≥ m_D = binom(D+3,3)`, and for every odd `d ≥ 3`
  the wild family `Y_d = B_{d+1} ∪ {(1,1,0)}` satisfies `RIT_m` at every
  `M ≥ |Y_d|`.
  For `D ≥ 6` the window `m_D ≤ M ≤ m_D+3` is excluded by the generalized
  Minkowski obstruction; for `M ≥ m_D+4` the coefficient is at least `8`
  and the exact `vm(Δ_D)` formula of `Paper33MarginExact` gives
  `4 vm > m_D`.  The small windows `D=3,4,5` at `M=m_D+1` enter as the
  named explicit bridge `SimplexWindowNonInjective` (the moduli
  `M=m_D` are already covered by `SimplexSmallNonInjective`).  The `Y_d`
  clause uses `thm_wildfamily` (non-injectivity mod `|Y_d|`) and its
  margin `-2`, conditional on the arithmetic bridge `FivePowNoSolution`
  for that non-injectivity.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators ENNReal

noncomputable section

/-! ## The `RIT_m` inequality and the finite bridge predicates -/

/-- The `RIT_m` inequality at modulus `M ≥ |X|`:
`(|X₁| + 1 + (M - |X|)) · vm(G(X)) ≥ 2 |D(X)|`. -/
def RitmInequality (X : Finset P3) (M : ℕ) : Prop :=
  (n1 X + 1 + (M - X.card)) * vm X ≥ 2 * Dcount X

/-- `X` satisfies `RIT_m` at modulus `M` when every injective linear residue
map `u ↦ a·u mod M` on `X` obeys the `RIT_m` inequality. -/
def RitmHolds (X : Finset P3) (M : ℕ) : Prop :=
  ∀ a : PtZ, Set.InjOn (fun u : P3 => linModZ M a u) (X : Set P3) →
    RitmInequality X M

/-- Explicit finite bridge for `thm:simplex`: the simplex `S_d` has no injective linear residue map modulo `m_d = binom(d+3,3)` for `d = 2,3,4,5`.
This is the paper's exact residue search (Section `sec:checks`). -/
def SimplexSmallNonInjective : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 5 → ∀ a : PtZ,
    ¬ Set.InjOn (fun u : P3 => linModZ (simplexCard d) a u) (simplex d : Set P3)

/-- Explicit finite bridge for `thm:ritmsimplices`: the simplex `Δ_D`
has no injective linear residue map modulo `m_D + 1` for `D = 3,4,5`
(the only failing non-injectivity window entries beyond `M = m_D`). -/
def SimplexWindowNonInjective : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 5 → ∀ a : PtZ,
    ¬ Set.InjOn (fun u : P3 => linModZ (simplexCard d + 1) a u) (simplex d : Set P3)

/-- Agreement of the linear residue map `linModZ` of `Paper33SimplexMinkowski`
with `linMod3` of `Paper33WildFamily`. -/
lemma linModZ_eq_linMod3 (m : ℕ) (a : PtZ) (u : P3) :
    linModZ m a u = linMod3 m a u := by
  unfold linModZ phiMod linFin3 zOfP3 linMod3 linI
  simp

/-! ## Exact matching number of the simplex: arithmetic consequences -/

-- Closed forms and the exact `vm(Δ_D)` formula from `Paper33MarginExact`
-- imply `4 vm(Δ_D) > m_D` for every `D ≥ 6`.  The proof below is pure
-- integer/rational polynomial arithmetic; no finite sampling is used.
lemma four_mul_vm_simplex_gt_card (D : ℕ) (hD : 6 ≤ D) :
    4 * vm (simplex D) > Nat.choose (D + 3) 3 := by
  rcases Nat.even_or_odd D with ⟨h, hD_eq⟩ | ⟨h, hD_eq⟩
  · -- Even case: D = h + h = 2h.
    have hD2 : D = 2 * h := by omega
    rw [hD2] at hD ⊢
    have hh : 3 ≤ h := by omega
    have hvm := prop_exact_simplex_vm (2 * h)
    have heven : Even (2 * h) := ⟨h, by omega⟩
    rw [if_pos heven] at hvm
    have hhalf : (2 * h) / 2 = h := by omega
    rw [hhalf] at hvm
    rw [hvm]
    let A : ℕ := Nat.choose (h + 3) 3
    let B : ℕ := Nat.choose (h + 2) 2
    let M : ℕ := Nat.choose (2 * h + 3) 3
    have hA : 6 * A = (h + 3) * (h + 2) * (h + 1) := by
      dsimp [A]
      have := six_mul_choose3 (h + 3) (by omega)
      simpa [show h + 3 - 1 = h + 2 by omega, show h + 3 - 2 = h + 1 by omega] using this
    have hB : 2 * B = (h + 2) * (h + 1) := by
      dsimp [B]
      simpa using two_mul_choose2 (h + 2)
    have hM : 6 * M = (2 * h + 3) * (2 * h + 2) * (2 * h + 1) := by
      dsimp [M]
      have := six_mul_choose3 (2 * h + 3) (by omega)
      simpa [show 2 * h + 3 - 1 = 2 * h + 2 by omega,
        show 2 * h + 3 - 2 = 2 * h + 1 by omega] using this
    have hAz : (6 : ℤ) * (A : ℤ) =
        ((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hA
      push_cast at this
      exact this
    have hBz : (2 : ℤ) * (B : ℤ) =
        ((h : ℤ) + 2) * ((h : ℤ) + 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hB
      push_cast at this
      exact this
    have hMz : (6 : ℤ) * (M : ℤ) =
        (2 * (h : ℤ) + 3) * (2 * (h : ℤ) + 2) * (2 * (h : ℤ) + 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hM
      push_cast at this
      exact this
    have hApos : 1 ≤ A := by dsimp [A]; exact Nat.choose_pos (by omega)
    have hsub : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by
      rw [Nat.cast_sub hApos]; norm_num
    -- Bound `B ≤ 2(A-1)`, so the natural subtraction has the expected integer value.
    have hB_le : B ≤ 2 * (A - 1) := by
      have hBz_le : (B : ℤ) ≤ 2 * ((A : ℤ) - 1) := by
        have hE : (6 : ℤ) * (2 * ((A : ℤ) - 1) - (B : ℤ)) =
            2 * (((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1))
              - 12 - 3 * (((h : ℤ) + 2) * ((h : ℤ) + 1)) := by
          calc (6 : ℤ) * (2 * ((A : ℤ) - 1) - (B : ℤ))
              = 12 * (A : ℤ) - 12 - 6 * (B : ℤ) := by ring
            _ = 2 * (6 * (A : ℤ)) - 12 - 3 * (2 * (B : ℤ)) := by ring
            _ = 2 * (((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1))
                  - 12 - 3 * (((h : ℤ) + 2) * ((h : ℤ) + 1)) := by rw [hAz, hBz]
        have hEpoly : 2 * (((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1))
              - 12 - 3 * (((h : ℤ) + 2) * ((h : ℤ) + 1))
            = 2 * (h : ℤ) ^ 3 + 9 * (h : ℤ) ^ 2 + 13 * (h : ℤ) - 6 := by ring
        have hEpos : 0 < 2 * (((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1))
              - 12 - 3 * (((h : ℤ) + 2) * ((h : ℤ) + 1)) := by
          rw [hEpoly]
          have hh3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
          nlinarith [hh3]
        have hXpos : 0 < 2 * ((A : ℤ) - 1) - (B : ℤ) := by
          nlinarith [hE, hEpos]
        linarith
      have h2A_le : (B : ℤ) ≤ ((2 * (A - 1) : ℕ) : ℤ) := by
        have h2A : ((2 * (A - 1) : ℕ) : ℤ) = 2 * ((A : ℤ) - 1) := by
          rw [Nat.cast_mul]
          have h2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
          rw [h2, hsub]
        rw [h2A]
        exact hBz_le
      exact_mod_cast h2A_le
    have hKcast : ((2 * (A - 1) - B : ℕ) : ℤ) =
        2 * ((A : ℤ) - 1) - (B : ℤ) := by
      rw [Nat.cast_sub hB_le]
      have h2A : ((2 * (A - 1) : ℕ) : ℤ) = 2 * ((A : ℤ) - 1) := by
        rw [Nat.cast_mul]
        have h2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
        rw [h2, hsub]
      rw [h2A]
    -- The key integer identity.
    have hEgoal : (6 : ℤ) * (4 * (((2 * (A - 1) - B : ℕ)) : ℤ) - (M : ℤ)) =
        12 * (h : ℤ) ^ 2 + 30 * (h : ℤ) - 30 := by
      rw [hKcast]
      calc (6 : ℤ) * (4 * (2 * ((A : ℤ) - 1) - (B : ℤ)) - (M : ℤ))
          = 8 * (6 * (A : ℤ)) - 48 - 12 * (2 * (B : ℤ)) - (6 * (M : ℤ)) := by ring
        _ = 8 * (((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1))
              - 48 - 12 * (((h : ℤ) + 2) * ((h : ℤ) + 1))
              - ((2 * (h : ℤ) + 3) * (2 * (h : ℤ) + 2) * (2 * (h : ℤ) + 1)) := by
              rw [hAz, hBz, hMz]
        _ = 12 * (h : ℤ) ^ 2 + 30 * (h : ℤ) - 30 := by ring
    have hpolypos : 0 < 12 * (h : ℤ) ^ 2 + 30 * (h : ℤ) - 30 := by
      have hh3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
      nlinarith [hh3]
    have hgoalz : 4 * (((2 * (A - 1) - B : ℕ)) : ℤ) > (M : ℤ) := by
      have hpos : 0 < 4 * (((2 * (A - 1) - B : ℕ)) : ℤ) - (M : ℤ) := by
        nlinarith [hEgoal, hpolypos]
      linarith
    -- Transport back to `ℕ`.
    change 4 * (2 * (A - 1) - B) > M
    exact_mod_cast hgoalz
  · -- Odd case: D = 2h + 1.
    have hD2 : D = 2 * h + 1 := by omega
    rw [hD2] at hD ⊢
    rw [show 2 * h + 1 + 3 = 2 * h + 4 by omega]
    have hh : 3 ≤ h := by omega
    have hvm := prop_exact_simplex_vm (2 * h + 1)
    have hodd : ¬ Even (2 * h + 1) := by
      rintro ⟨k, hk⟩; omega
    rw [if_neg hodd] at hvm
    have hhalf : (2 * h + 1) / 2 = h := by omega
    rw [hhalf] at hvm
    rw [hvm]
    let A : ℕ := Nat.choose (h + 3) 3
    let M : ℕ := Nat.choose (2 * h + 4) 3
    have hA : 6 * A = (h + 3) * (h + 2) * (h + 1) := by
      dsimp [A]
      have := six_mul_choose3 (h + 3) (by omega)
      simpa [show h + 3 - 1 = h + 2 by omega, show h + 3 - 2 = h + 1 by omega] using this
    have hM : 6 * M = (2 * h + 4) * (2 * h + 3) * (2 * h + 2) := by
      dsimp [M]
      have := six_mul_choose3 (2 * h + 4) (by omega)
      simpa [show 2 * h + 4 - 1 = 2 * h + 3 by omega,
        show 2 * h + 4 - 2 = 2 * h + 2 by omega] using this
    have hAz : (6 : ℤ) * (A : ℤ) =
        ((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hA
      push_cast at this
      exact this
    have hMz : (6 : ℤ) * (M : ℤ) =
        (2 * (h : ℤ) + 4) * (2 * (h : ℤ) + 3) * (2 * (h : ℤ) + 2) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hM
      push_cast at this
      exact this
    have hApos : 1 ≤ A := by dsimp [A]; exact Nat.choose_pos (by omega)
    have hsub : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by
      rw [Nat.cast_sub hApos]; norm_num
    have hKcast : ((2 * (A - 1) : ℕ) : ℤ) = 2 * ((A : ℤ) - 1) := by
      rw [Nat.cast_mul]
      have h2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
      rw [h2, hsub]
    have hEgoal : (6 : ℤ) * (4 * ((2 * (A - 1) : ℕ) : ℤ) - (M : ℤ)) =
        12 * (h : ℤ) ^ 2 + 36 * (h : ℤ) - 24 := by
      rw [hKcast]
      calc (6 : ℤ) * (4 * (2 * ((A : ℤ) - 1)) - (M : ℤ))
          = 8 * (6 * (A : ℤ)) - 48 - (6 * (M : ℤ)) := by ring
        _ = 8 * (((h : ℤ) + 3) * ((h : ℤ) + 2) * ((h : ℤ) + 1))
              - 48 - ((2 * (h : ℤ) + 4) * (2 * (h : ℤ) + 3) * (2 * (h : ℤ) + 2)) := by
              rw [hAz, hMz]
        _ = 12 * (h : ℤ) ^ 2 + 36 * (h : ℤ) - 24 := by ring
    have hpolypos : 0 < 12 * (h : ℤ) ^ 2 + 36 * (h : ℤ) - 24 := by
      have hh3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
      nlinarith [hh3]
    have hgoalz : 4 * ((2 * (A - 1) : ℕ) : ℤ) > (M : ℤ) := by
      have hpos : 0 < 4 * ((2 * (A - 1) : ℕ) : ℤ) - (M : ℤ) := by
        nlinarith [hEgoal, hpolypos]
      linarith
    change 4 * (2 * (A - 1)) > M
    exact_mod_cast hgoalz


/-! ## Small simplex matching numbers (from `prop:exact-simplex`) -/

/-- `vm(Δ_2) = 3` (the three loops at the degree-one points). -/
lemma vm_simplex_two : vm (simplex 2) = 3 := by
  have h := prop_exact_simplex_vm 2
  rw [if_pos (show Even 2 from ⟨1, by omega⟩)] at h
  norm_num at h ⊢
  exact h

/-- `vm(Δ_3) = 6` (three loops paired with three degree-two points). -/
lemma vm_simplex_three : vm (simplex 3) = 6 := by
  have h := prop_exact_simplex_vm 3
  rw [if_neg (show ¬ Even 3 by decide)] at h
  norm_num at h ⊢
  exact h

/-- `vm(Δ_4) = 12`. -/
lemma vm_simplex_four : vm (simplex 4) = 12 := by
  have h := prop_exact_simplex_vm 4
  rw [if_pos (show Even 4 from ⟨2, by omega⟩)] at h
  norm_num at h ⊢
  exact h

/-- `vm(Δ_5) = 18`. -/
lemma vm_simplex_five : vm (simplex 5) = 18 := by
  have h := prop_exact_simplex_vm 5
  rw [if_neg (show ¬ Even 5 by decide)] at h
  norm_num at h ⊢
  exact h

/-! ## `thm:simplex` -/

/-- **Theorem `thm:simplex`** of Paper 33 v4.  For every `d ≥ 2`, the
simplex `S_d = {u ∈ ℕ³ : |u| ≤ d}` has no injective linear map
`ℤ³ → ℤ/|S_d|`, written as absence of an injective linear residue map
`u ↦ a·u mod m_d` on `S_d` with `m_d = binom(d+3,3)`.

The proof dispatches `d ≥ 6` to the Minkowski obstruction
`simplex_no_injection_window` and `d = 2,3,4,5` to the explicit finite
bridge `SimplexSmallNonInjective`. -/
theorem thm_simplex (hsmall : SimplexSmallNonInjective) (d : ℕ) (hd : 2 ≤ d) :
    ∀ a : PtZ,
      ¬ Set.InjOn (fun u : P3 => linModZ (simplexCard d) a u) (simplex d : Set P3) := by
  intro a hinj
  by_cases h6 : 6 ≤ d
  · -- Large degrees: apply the Minkowski obstruction at `M = m_d`.
    exact simplex_no_injection_window d (simplexCard d) h6 le_rfl (by omega) a hinj
  · -- Small degrees `2 ≤ d ≤ 5`: the exact residue-search bridge.
    exact hsmall d hd (by omega) a hinj

/-! ## `thm:ritmsimplices`, simplex clause -/

/-- **Theorem `thm:ritmsimplices`, simplex clause.**  For every `D ≥ 2`,
the simplex `Δ_D` satisfies `RIT_m` at every modulus
`M ≥ m_D = binom(D+3,3)`.

The proof uses:
* `D ≥ 6`, `m_D ≤ M ≤ m_D+3`: the generalized Minkowski obstruction
  `simplex_no_injection_window` makes the implication vacuous;
* `D ≥ 6`, `M ≥ m_D+4`: the coefficient is at least `8` and
  `4 vm(Δ_D) > m_D` gives `8 vm ≥ 2(m_D-4) = 2|D(Δ_D)|`;
* `D = 2`: `vm(Δ_2)=3` and the inequality holds for all `M ≥ 10`;
* `D = 3,4,5`: `M = m_D` is excluded by `SimplexSmallNonInjective`,
  `M = m_D+1` by `SimplexWindowNonInjective`, and `M ≥ m_D+2` follows
  from `vm(Δ_D) ∈ {6,12,18}` by elementary arithmetic. -/
theorem thm_ritmsimplices_simplex
    (hSmall : SimplexSmallNonInjective) (hWindow : SimplexWindowNonInjective)
    (D : ℕ) (hD : 2 ≤ D) :
    ∀ M : ℕ, simplexCard D ≤ M → RitmHolds (simplex D) M := by
  intro M hM a hinj
  -- Unfold the target inequality and record the basic simplex invariants.
  unfold RitmInequality
  have hcard : (simplex D).card = simplexCard D := card_simplex_eq_simplexCard D
  have hD1 : 1 ≤ D := by omega
  have hn1 : n1 (simplex D) = 3 := simplex_n1 D hD1
  have hDcount : Dcount (simplex D) = simplexCard D - 4 := by
    simpa [simplexCard] using simplex_Dcount D hD1
  rw [hcard, hn1, hDcount]
  by_cases h6 : 6 ≤ D
  · -- Large degree `D ≥ 6`.
    by_cases hwin : M ≤ simplexCard D + 3
    · -- Window range: no injection exists by Minkowski.
      exfalso
      exact simplex_no_injection_window D M h6 hM hwin a hinj
    · -- `M ≥ simplexCard D + 4`: coefficient at least `8`.
      have hMge4 : simplexCard D + 4 ≤ M := by omega
      have hcoeff : 8 ≤ 3 + 1 + (M - simplexCard D) := by omega
      -- From `4 vm > m_D` we get `8 vm ≥ 2 (m_D - 4)`.
      have hvm8 : 2 * (simplexCard D - 4) ≤ 8 * vm (simplex D) := by
        have hsc : simplexCard D = Nat.choose (D + 3) 3 := rfl
        rw [hsc]
        have hlt : Nat.choose (D + 3) 3 < 4 * vm (simplex D) :=
          four_mul_vm_simplex_gt_card D h6
        have h1 : 2 * (Nat.choose (D + 3) 3 - 4) ≤ 2 * Nat.choose (D + 3) 3 :=
          Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
        have h2 : 2 * Nat.choose (D + 3) 3 ≤ 8 * vm (simplex D) := by omega
        exact le_trans h1 h2
      calc 2 * (simplexCard D - 4) ≤ 8 * vm (simplex D) := hvm8
        _ ≤ (3 + 1 + (M - simplexCard D)) * vm (simplex D) :=
            Nat.mul_le_mul_right (vm (simplex D)) hcoeff
  · -- Small degrees `2 ≤ D ≤ 5`.
    have hDle5 : D ≤ 5 := by omega
    interval_cases D
    · -- `D = 2`: `m_2 = 10`, `vm = 3`; inequality holds for all `M ≥ 10`.
      have hcard2 : simplexCard 2 = 10 := by decide
      have hvm2 : vm (simplex 2) = 3 := vm_simplex_two
      rw [hcard2] at hM ⊢
      rw [hvm2]
      omega
    · -- `D = 3`: `m_3 = 20`, `vm = 6`; exclude `M = 20, 21`.
      have hcard3 : simplexCard 3 = 20 := by decide
      have hvm3 : vm (simplex 3) = 6 := vm_simplex_three
      rw [hcard3] at hM ⊢
      rw [hvm3]
      by_cases hM20 : M = 20
      · exfalso
        apply hSmall 3 (by omega) (by omega) a
        have hmod : Set.InjOn (fun u : P3 => linModZ 20 a u) (simplex 3 : Set P3) := by
          have h' := hinj
          rw [hM20] at h'
          exact h'
        rw [hcard3]
        exact hmod
      · by_cases hM21 : M = 21
        · exfalso
          apply hWindow 3 (by omega) (by omega) a
          have hmod : Set.InjOn (fun u : P3 => linModZ 21 a u) (simplex 3 : Set P3) := by
            have h' := hinj
            rw [hM21] at h'
            exact h'
          rw [hcard3]
          exact hmod
        · omega
    · -- `D = 4`: `m_4 = 35`, `vm = 12`; exclude `M = 35, 36`.
      have hcard4 : simplexCard 4 = 35 := by decide
      have hvm4 : vm (simplex 4) = 12 := vm_simplex_four
      rw [hcard4] at hM ⊢
      rw [hvm4]
      by_cases hM35 : M = 35
      · exfalso
        apply hSmall 4 (by omega) (by omega) a
        have hmod : Set.InjOn (fun u : P3 => linModZ 35 a u) (simplex 4 : Set P3) := by
          have h' := hinj
          rw [hM35] at h'
          exact h'
        rw [hcard4]
        exact hmod
      · by_cases hM36 : M = 36
        · exfalso
          apply hWindow 4 (by omega) (by omega) a
          have hmod : Set.InjOn (fun u : P3 => linModZ 36 a u) (simplex 4 : Set P3) := by
            have h' := hinj
            rw [hM36] at h'
            exact h'
          rw [hcard4]
          exact hmod
        · omega
    · -- `D = 5`: `m_5 = 56`, `vm = 18`; exclude `M = 56, 57`.
      have hcard5 : simplexCard 5 = 56 := by decide
      have hvm5 : vm (simplex 5) = 18 := vm_simplex_five
      rw [hcard5] at hM ⊢
      rw [hvm5]
      by_cases hM56 : M = 56
      · exfalso
        apply hSmall 5 (by omega) (by omega) a
        have hmod : Set.InjOn (fun u : P3 => linModZ 56 a u) (simplex 5 : Set P3) := by
          have h' := hinj
          rw [hM56] at h'
          exact h'
        rw [hcard5]
        exact hmod
      · by_cases hM57 : M = 57
        · exfalso
          apply hWindow 5 (by omega) (by omega) a
          have hmod : Set.InjOn (fun u : P3 => linModZ 57 a u) (simplex 5 : Set P3) := by
            have h' := hinj
            rw [hM57] at h'
            exact h'
          rw [hcard5]
          exact hmod
        · omega

/-! ## `thm:ritmsimplices`, wild-family `Y_d` clause -/

/-- **Theorem `thm:ritmsimplices`, `Y_d` clause.**  For every odd `d ≥ 3`
(with `q = d+1` and `m = q²+1`) and every `M ≥ |Y_d|`, the wild family
`Y_d = B_q ∪ {(1,1,0)}` satisfies `RIT_m` at modulus `M`.

At `M = |Y_d|` an injection would contradict non-injectivity of `Y_d` modulo
`q²+1` (`Yd_no_residue_injection`, conditional on `FivePowNoSolution`).
For `M ≥ |Y_d|+1` the coefficient is at least `5`; the margin identity
`4 vm - 2|D| = -2` and `vm ≥ 2` give `5 vm ≥ 2|D|`. -/
theorem thm_ritmsimplices_Yd (hfive : FivePowNoSolution) (d : ℕ)
    (hd : Odd d) (hd3 : 3 ≤ d) :
    ∀ M : ℕ, (Yd (d + 1)).card ≤ M → RitmHolds (Yd (d + 1)) M := by
  -- Write `d = 2k+1`, so `q = d+1 = 2(k+1)` is even and at least `4`.
  obtain ⟨k, hk⟩ := hd
  let q : ℕ := d + 1
  let kk : ℕ := k + 1
  have hq_eq : q = 2 * kk := by dsimp [q, kk]; omega
  have hkk2 : 2 ≤ kk := by omega
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hq4 : 4 ≤ q := by dsimp [q]; omega
  have hq_even : Even q := ⟨kk, by dsimp [q, kk]; omega⟩
  have hcard : (Yd q).card = q * q + 1 := Yd_card q
  have hn1 : n1 (Yd q) = 3 := Yd_n1 q hq2
  have hD : Dcount (Yd q) = q * q - 3 := Yd_Dcount q hq2
  have hmargin : margin (Yd q) = -2 := Yd_margin q kk hq_eq hkk2
  intro M hM a hinj
  unfold RitmInequality
  change (n1 (Yd q) + 1 + (M - (Yd q).card)) * vm (Yd q) ≥
    2 * Dcount (Yd q)
  rw [hn1]
  by_cases hMeq : M = (Yd q).card
  · -- At `M = |Y_d| = q²+1`, non-injectivity gives a contradiction.
    exfalso
    have hMval : M = q * q + 1 := by rw [← hcard]; exact hMeq
    apply Yd_no_residue_injection hfive q hq_even hq4
    refine ⟨a, ?_⟩
    have hinj' : Set.InjOn (fun u : P3 => linModZ M a u) (Yd q : Set P3) := hinj
    rw [hMval] at hinj'
    intro u hu v hv huv
    apply hinj' hu hv
    simpa only [linModZ_eq_linMod3] using huv
  · -- For `M ≥ |Y_d| + 1`, the coefficient is at least `5`.
    have hMq : (Yd q).card ≤ M := hM
    have hlt : (Yd q).card < M :=
      lt_of_le_of_ne hMq (fun h => hMeq h.symm)
    have hgt : (Yd q).card + 1 ≤ M := Nat.succ_le_of_lt hlt
    -- Margin identity in integer arithmetic: `4 vm - 2 D = -2`.
    have hmarg : (4 : ℤ) * (vm (Yd q) : ℤ) - 2 * (Dcount (Yd q) : ℤ) = -2 := by
      have h := hmargin
      unfold margin at h
      rw [hn1] at h
      simpa using h
    -- `Dcount = q² - 3 ≥ 13` for `q ≥ 4`.
    have hqsq : 16 ≤ q * q := by
      have := Nat.mul_le_mul hq4 hq4
      norm_num at this ⊢
      exact this
    have hDge : 13 ≤ Dcount (Yd q) := by rw [hD]; omega
    -- Hence `vm ≥ 2`.
    have hvm_ge : 2 ≤ vm (Yd q) := by
      by_contra hnot
      have hvmle : (vm (Yd q) : ℤ) ≤ 1 := by omega
      have hDgeZ : (13 : ℤ) ≤ (Dcount (Yd q) : ℤ) := by exact_mod_cast hDge
      nlinarith [hmarg, hvmle, hDgeZ]
    -- Therefore `5 vm ≥ 2 D`.
    have hfive_int : 2 * (Dcount (Yd q) : ℤ) ≤ 5 * (vm (Yd q) : ℤ) := by
      have hvm2 : (2 : ℤ) ≤ (vm (Yd q) : ℤ) := by exact_mod_cast hvm_ge
      nlinarith [hmarg, hvm2]
    have hfive_nat : 2 * Dcount (Yd q) ≤ 5 * vm (Yd q) := by exact_mod_cast hfive_int
    have hcoeff : 5 ≤ 3 + 1 + (M - (Yd q).card) := by omega
    calc 2 * Dcount (Yd q) ≤ 5 * vm (Yd q) := hfive_nat
      _ ≤ (3 + 1 + (M - (Yd q).card)) * vm (Yd q) :=
          Nat.mul_le_mul_right (vm (Yd q)) hcoeff

/-! ## Bundled form of `thm:ritmsimplices` -/

/-- **Theorem `thm:ritmsimplices`** of Paper 33 v4, bundled as the
conjunction of its simplex clause and its `Y_d` clause. -/
theorem thm_ritmsimplices
    (hSmall : SimplexSmallNonInjective) (hWindow : SimplexWindowNonInjective)
    (hfive : FivePowNoSolution) :
    (∀ D : ℕ, 2 ≤ D → ∀ M : ℕ, simplexCard D ≤ M →
      RitmHolds (simplex D) M) ∧
    (∀ d : ℕ, Odd d → 3 ≤ d → ∀ M : ℕ, (Yd (d + 1)).card ≤ M →
      RitmHolds (Yd (d + 1)) M) := by
  constructor
  · intro D hD M hM
    exact thm_ritmsimplices_simplex hSmall hWindow D hD M hM
  · intro d hd hd3 M hM
    exact thm_ritmsimplices_Yd hfive d hd hd3 M hM

end

end NumericalSemigroup.Paper33

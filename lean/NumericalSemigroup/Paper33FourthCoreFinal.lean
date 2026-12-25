import NumericalSemigroup.Paper33FourthCoreBox
import NumericalSemigroup.Paper33FourthCoreMoments
import NumericalSemigroup.Paper33FourthCoreSimplex
import NumericalSemigroup.Paper33FourthCorePell

/-!
# Paper 33 v4 — fourth-core labelled statements

Packages the fourth-core workstream (originally the abandoned wave-2 member
`fourth-core`) into the four paper-labelled declarations:

* `lem:boxengine`     — `lem_boxengine`
* `lem:saturation`    — `lem_saturation`
* `thm:primeobstruction` — `thm_primeobstruction`
* `prop:momentreduction` — `prop_momentreduction`

The finite checks `NonInjB2`, `NonInjB6` and `BZeroSearchProp` remain explicit
named `Prop` hypotheses of `prop_momentreduction`; they are checked by the exact
Python verifier `research/formalization-paper33/verify_fourthcore33.py`.
-/

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-- Paper 33 v4, Lemma `lem:boxengine`.  On a divset `X`, the sequential
multi-box matching engine over an ordering `l` of corners covers exactly
`LBS(l)` vertices (equivalently `|L| + #{U-endpoints}`), and when `l` starts
with corners `wi, wj` its coverage dominates the two-box bound `LB2(wi,wj)`. -/
theorem lem_boxengine (X : Finset P3) (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) :
    (∃ M : LoopyMatching X,
      M.S.card = LBS X l ∧
      LBS X l = (loopSet X).card + ((engineRun X l).1 ∩ fcUnlooped X).card) ∧
    (∀ wi wj : P3, ∀ rest : List P3,
      l = wi :: wj :: rest → wi ∈ corners X → wj ∈ corners X →
      LB2Value X wi wj ≤ LBS X l) := by
  constructor
  · exact ⟨boxEngineMatching X hX l hl, boxEngineMatching_card X hX l hl,
      LBS_eq_loop_add_unlooped X hX l hl⟩
  · intro wi wj rest hstart hwi hwj
    exact boxEngine_ge_LB2 X hX l hl wi wj rest hstart hwi hwj

/-- Paper 33 v4, Lemma `lem:saturation`: if `a+b+c ≡ 0 (mod M)` and
`φ(u) = a u_x + b u_y + c u_z mod M` is injective on the boundary simplex
`B_d`, then every interior point of `S_d` has a boundary point with the same
image under `φ`. -/
theorem lem_saturation (d M : ℕ) (hd : 2 ≤ d) (hM : (bdry d).card ≤ M)
    (a b c : ℤ)
    (hinj : Set.InjOn (fun u : P3 => linZMod M a b c u) (bdry d : Set P3))
    (hsum : (a : ZMod M) + (b : ZMod M) + (c : ZMod M) = 0)
    (u : P3) (huS : u ∈ simplexS d) (huNotB : u ∉ bdry d) :
    ∃ w ∈ bdry d, linZMod M a b c w = linZMod M a b c u :=
  saturation d M hd hM a b c hinj hsum u huS huNotB

/-- Paper 33 v4, Theorem `thm:primeobstruction`: if a prime `p ≥ 7` divides
`m_d = |B_d|`, then `B_d` admits no injective linear map modulo `m_d`. -/
theorem thm_primeobstruction (d : ℕ) (hd : 2 ≤ d) (p : ℕ) (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hpd : p ∣ m_d d) : ¬ HasInjBd d :=
  prime_obstruction d hd p hp hp7 hpd

/-- Paper 33 v4, Proposition `prop:momentreduction` (statement bundle).

The six exact moment identities over `B_d` are unconditional.  The reduction
of an injection modulo `m_d` to `m_d = 2^a 5^b` and the exponential equation
is unconditional.  The Pell branch `B ≥ 1` is unconditional.  The remaining
finite checks on `B = 0` (`3 ≤ A ≤ 300`) and on `B_2`, `B_6` are explicit
named hypotheses `BZeroSearchProp`, `NonInjB2`, `NonInjB6`. -/
theorem prop_momentreduction (hB2 : NonInjB2) (hB6 : NonInjB6)
    (hsearch : BZeroSearchProp) :
    (∀ d : ℕ, 1 ≤ d →
      (∑ u ∈ bdry d, (u.x : ℚ)) =
          (d : ℚ) * (d + 1) * (2 * d + 1) / 6 ∧
      (∑ u ∈ bdry d, (u.x : ℚ) ^ 2) =
          (d : ℚ) * (d + 1) * (d ^ 2 + d + 1) / 6 ∧
      (∑ u ∈ bdry d, (u.x : ℚ) * (u.y : ℚ)) =
          (d : ℚ) * (d - 1) * (d + 1) * (d + 2) / 24 ∧
      (∑ u ∈ bdry d, (u.x : ℚ) ^ 3) =
          (d : ℚ) * (d + 1) * (2 * d + 1) * (3 * d ^ 2 + 3 * d + 4) / 60 ∧
      (∑ u ∈ bdry d, (u.x : ℚ) ^ 2 * (u.y : ℚ)) =
          (d : ℚ) * (d - 1) * (d + 1) * (d + 2) * (2 * d + 1) / 120 ∧
      (∑ u ∈ bdry d, (u.x : ℚ) * (u.y : ℚ) * (u.z : ℚ)) = 0) ∧
    (∀ d : ℕ, 2 ≤ d → HasInjBd d →
      ∃ a b : ℕ, m_d d = 2 ^ a * 5 ^ b ∧
        3 * (2 * d + 1) ^ 2 + 5 = 2 ^ (a + 3) * 5 ^ b ∧ 3 ≤ a + 3) ∧
    (∀ d A B : ℕ, 2 ≤ d → 3 ≤ A → 1 ≤ B →
      3 * (2 * d + 1) ^ 2 + 5 = 2 ^ A * 5 ^ B →
      d = 2 ∧ ¬ HasInjBd d) ∧
    (∀ A d : ℕ, 3 ≤ A → A ≤ 300 →
      3 * (2 * d + 1) ^ 2 + 5 = 2 ^ A →
      (A = 3 ∧ d = 0) ∨ (A = 5 ∧ d = 1) ∨ (A = 9 ∧ d = 6)) ∧
    (∀ d : ℕ, 2 ≤ d → HasInjBd d →
      ∃ a : ℕ, 301 ≤ a + 3 ∧ m_d d = 2 ^ a ∧
        3 * (2 * d + 1) ^ 2 + 5 = 2 ^ (a + 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d _hd
    exact ⟨moment_S1_rat d, moment_S2_rat d, moment_Sxy_rat d, moment_S3_rat d,
      moment_S21_rat d, moment_Sxyz_rat d⟩
  · intro d hd h
    exact hasInjBd_exp_eq d hd h
  · intro d A B hd hA hB heq
    have hd2 : d = 2 := branch_B_pos_eq_two hd hA hB heq
    refine ⟨hd2, ?_⟩
    intro h
    rw [hd2] at h
    exact hB2 h
  · intro A d hA hA300 heq
    exact hsearch A d hA hA300 heq
  · intro d hd h
    exact hasInjBd_reduction hB2 hB6 hsearch d hd h

#print axioms NumericalSemigroup.Paper33.lem_boxengine
#print axioms NumericalSemigroup.Paper33.lem_saturation
#print axioms NumericalSemigroup.Paper33.thm_primeobstruction
#print axioms NumericalSemigroup.Paper33.prop_momentreduction

end

end NumericalSemigroup.Paper33

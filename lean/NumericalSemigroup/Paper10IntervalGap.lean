import NumericalSemigroup.Paper7GapJ

set_option maxRecDepth 100000

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

/-- The cubic top-level decomposable count in the Region B family. -/
def regionBD4 (K : ℕ) : ℕ := (K + 1) * (K + 6) * (K - 1) / 6

/-- The primitive top-level count `p₄ = 4w - d₄` in the Region B family. -/
def regionBP4 (K w : ℕ) : ℕ := 4 * w - regionBD4 K

/-- The all-ordered-pairs representation of the two-fold sumset. -/
def pairSums (X : Finset ℕ) : Finset ℕ :=
  (X ×ˢ X).image fun xy => xy.1 + xy.2

/-- The finite shifted cover computed in the proof of `thm:regionb`.
Its pieces are `{0}`, `Δ`, `2X \ {0,2w}`, and the shifted `X₄ ∩ D` set. -/
def regionBShiftedCover (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
  let X := insert w A
  let Δ := X.image fun x => 2 * w + x
  let sigma3 := pairSums X \ {0, 2 * w}
  let T := ((X ×ˢ sigma3).image fun xs => xs.1 + xs.2).filter fun t =>
    t < 2 * w ∧ t ∉ X
  let B4 := T.image fun t => 2 * w + t
  insert 0 (Δ ∪ sigma3 ∪ B4)

/-- The greedy six-element `B₃` multiset set used in the paper. -/
def regionBWitnessA : Finset ℕ := {0, 1, 4, 13, 32, 71}

/-- The shifted cover at `K = 7`, `w = 214`. -/
def regionBWitnessC : Finset ℕ := regionBShiftedCover regionBWitnessA 214

/-- The reported gap, as a closed interval of natural numbers. -/
def regionBWitnessJ : Finset ℕ := Finset.Icc 286 427

/-- The cover has `104 = d₄` elements. -/
theorem regionBWitnessC_card : regionBWitnessC.card = 104 := by
  decide

/-- The reported gap has `142` elements. -/
theorem regionBWitnessJ_card : regionBWitnessJ.card = 142 := by
  decide

/-- Every integer of the reported gap avoids the shifted cover. -/
theorem regionBWitnessJ_disjoint : Disjoint regionBWitnessJ regionBWitnessC := by
  decide

/-- The reported gap lies in the top box `[0,856)`. -/
theorem regionBWitnessJ_in_box : ∀ z ∈ regionBWitnessJ, z < 856 := by
  intro z hz
  have hz' := Finset.mem_Icc.mp hz
  omega

/-- The claimed general bound `|J| ≤ |C| = d₄` fails at the paper's own witness. -/
theorem intervalgap_claimed_d4_bound_false :
    ∃ C J : Finset ℕ, C.card = 104 ∧ J.card = 142 ∧
      Disjoint J C ∧ (∀ z ∈ J, z < 856) ∧ C.card < J.card := by
  refine ⟨regionBWitnessC, regionBWitnessJ, regionBWitnessC_card,
    regionBWitnessJ_card, regionBWitnessJ_disjoint, regionBWitnessJ_in_box, ?_⟩
  rw [regionBWitnessC_card, regionBWitnessJ_card]
  decide

/-- Valid form of Gap–J for a depth-four semigroup: an avoiding interval in
`W₀^box` has at most `p₄` elements; no bound by `d₄` is asserted. -/
theorem intervalgap_corrected (S : NS) (hq : S.q = 4) (a b : ℤ)
    (hbox : ∀ z, a ≤ z → z ≤ b → z ∈ Paper7.W0box S)
    (hdisj : ∀ z, a ≤ z → z ≤ b → z ∉ Paper7.Cset S) :
    (∀ z, a ≤ z → z ≤ b → z ∈ Paper7.Pqshift S) ∧
      (Finset.Icc a b).card ≤ S.p 4 := by
  rw [← hq]
  exact Paper7.cor_gapj_interval S (by omega) a b hbox hdisj

/-- The Region B `d₄` formula does not depend on `w`. -/
theorem regionBD4_independent_of_w (K w : ℕ) :
    regionBD4 K = (K + 1) * (K + 6) * (K - 1) / 6 := rfl

/-- The Region B `p₄` formula is linear in `w` with constant cubic offset. -/
theorem regionBP4_eq (K w : ℕ) : regionBP4 K w = 4 * w - regionBD4 K := rfl

/-- The cubic binomial coefficient as an exact integer polynomial. -/
theorem six_mul_choose_three (K : ℕ) :
    6 * (K + 1).choose 3 = (K + 1) * K * (K - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (K + 1) 3
  norm_num [Nat.descFactorial] at h
  calc
    6 * (K + 1).choose 3 = (K - 1) * (K * (K + 1)) := h.symm
    _ = (K + 1) * K * (K - 1) := by ring

/-- For `K ≥ 6`, the Region B cubic count is at most twice `C(K+1,3)`. -/
theorem regionBD4_le_two_mul_choose (K : ℕ) (hK : 6 ≤ K) :
    regionBD4 K ≤ 2 * (K + 1).choose 3 := by
  have hlin : K + 6 ≤ 2 * K := by omega
  have hmul : (K + 1) * (K + 6) * (K - 1) ≤
      (K + 1) * (2 * K) * (K - 1) := by
    exact Nat.mul_le_mul_right (K - 1) (Nat.mul_le_mul_left (K + 1) hlin)
  have hchoose := six_mul_choose_three K
  have hnum : (K + 1) * (K + 6) * (K - 1) ≤
      12 * (K + 1).choose 3 := by
    calc
      (K + 1) * (K + 6) * (K - 1) ≤
          (K + 1) * (2 * K) * (K - 1) := hmul
      _ = 2 * ((K + 1) * K * (K - 1)) := by ring
      _ = 2 * (6 * (K + 1).choose 3) := by rw [hchoose]
      _ = 12 * (K + 1).choose 3 := by ring
  unfold regionBD4
  omega

/-- The displayed Region B family satisfies the uniform linear bound
`p₄ ≥ m/2` (written without division as `2p₄ ≥ 4w`).  This refutes the use of
that family to prove that no positive linear-in-`m` lower bound can exist. -/
theorem regionBP4_half_multiplicity (K w : ℕ) (hK : 6 ≤ K)
    (hw : (K + 1).choose 3 ≤ w) :
    4 * w ≤ 2 * regionBP4 K w := by
  have hd := regionBD4_le_two_mul_choose K hK
  have hw' : 2 * (K + 1).choose 3 ≤ 2 * w := Nat.mul_le_mul_left 2 hw
  have hd' : regionBD4 K ≤ 2 * w := hd.trans hw'
  unfold regionBP4
  omega

/-- Exact numerical data at the paper's displayed Region B witness. -/
theorem regionBWitness_invariants :
    regionBD4 7 = 104 ∧ regionBP4 7 214 = 752 ∧ 4 * 214 = 856 := by
  norm_num [regionBD4, regionBP4]


end Paper10
end NumericalSemigroup

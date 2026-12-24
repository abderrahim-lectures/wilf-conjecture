import NumericalSemigroup.TauCetiPath
import Mathlib

/-!
# Conductor truncation for concentrated profiles

The first section proves the exact Apéry/decomposability comparison at the
new top interval.  It uses TauCeti's `AddSubmonoid.aperySet` directly.
The second section checks the arithmetic depth recurrence for the shifted
`Phi_q` bound.  All declarations are proved; finite native examples have their
own generated audit axioms.
-/

open scoped BigOperators

namespace ConcentratedTruncation

open AddSubmonoid

/-- A decomposition with both nonzero summands bounded below by `m`. -/
def IsDecomposable (S : AddSubmonoid ℕ) (m x : ℕ) : Prop :=
  ∃ a b : ℕ, m ≤ a ∧ m ≤ b ∧ a + b = x ∧ a ∈ S ∧ b ∈ S

/-- Decomposable Apéry membership, using TauCeti's Apéry set. -/
def IsDecomposableApery (S : AddSubmonoid ℕ) (m x : ℕ) : Prop :=
  x ∈ S.aperySet m ∧ IsDecomposable S m x

variable {S T : AddSubmonoid ℕ} {m cp w : ℕ}

/-- Decompositions below the truncation conductor are unchanged. -/
lemma decomposable_below
    (hlower : ∀ y < cp, (y ∈ T ↔ y ∈ S)) (hw : w < cp) :
    IsDecomposable T m w ↔ IsDecomposable S m w := by
  constructor
  · rintro ⟨a, b, hma, hmb, hab, ha, hb⟩
    have ha' : a < cp := by omega
    have hb' : b < cp := by omega
    exact ⟨a, b, hma, hmb, hab, (hlower a ha').1 ha, (hlower b hb').1 hb⟩
  · rintro ⟨a, b, hma, hmb, hab, ha, hb⟩
    have ha' : a < cp := by omega
    have hb' : b < cp := by omega
    exact ⟨a, b, hma, hmb, hab, (hlower a ha').2 ha, (hlower b hb').2 hb⟩

/-- In the new top strip, every decomposition already lies below the old
conductor in the truncation's source semigroup. -/
lemma decomposable_top
    (hlower : ∀ y < cp, (y ∈ T ↔ y ∈ S)) (hw : w < cp + m) :
    IsDecomposable T m w ↔ IsDecomposable S m w := by
  constructor
  · rintro ⟨a, b, hma, hmb, hab, ha, hb⟩
    have ha' : a < cp := by omega
    have hb' : b < cp := by omega
    exact ⟨a, b, hma, hmb, hab, (hlower a ha').1 ha, (hlower b hb').1 hb⟩
  · rintro ⟨a, b, hma, hmb, hab, ha, hb⟩
    have ha' : a < cp := by omega
    have hb' : b < cp := by omega
    exact ⟨a, b, hma, hmb, hab, (hlower a ha').2 ha, (hlower b hb').2 hb⟩

/-- Apéry/decomposable membership is unchanged below the new conductor. -/
lemma decomposableApery_below
    (hlower : ∀ y < cp, (y ∈ T ↔ y ∈ S)) (hw : w < cp) :
    IsDecomposableApery T m w ↔ IsDecomposableApery S m w := by
  rw [IsDecomposableApery, IsDecomposableApery,
    AddSubmonoid.mem_aperySet_iff_sub_notMem,
    AddSubmonoid.mem_aperySet_iff_sub_notMem,
    decomposable_below hlower hw, hlower w hw]
  have hsub : w - m < cp := by omega
  rw [hlower (w - m) hsub]

/-- The key top-strip comparison.  Here `cp = c-m`.  The old semigroup's
nonzero summands and the truncation's nonzero summands are both at least `m`.
The equivalence says that the new top decomposable Apéry elements are exactly
the old decomposable Apéry elements at the *same* positions. -/
lemma decomposableApery_top
    (hlower : ∀ y < cp, (y ∈ T ↔ y ∈ S))
    (htail : ∀ y ≥ cp, y ∈ T) (hmc : m ≤ cp)
    (hw0 : cp ≤ w) (hw1 : w < cp + m) :
    IsDecomposableApery T m w ↔ IsDecomposableApery S m w := by
  have hsub : w - m < cp := by omega
  have hsdec : IsDecomposable T m w ↔ IsDecomposable S m w :=
    decomposable_top hlower hw1
  constructor
  · rintro ⟨hap, hdec⟩
    have hsdec' : IsDecomposable S m w := hsdec.1 hdec
    have hwS : w ∈ S := by
      obtain ⟨a, b, _, _, hab, ha, hb⟩ := hsdec'
      exact hab ▸ S.add_mem ha hb
    refine ⟨?_, hsdec'⟩
    rw [AddSubmonoid.mem_aperySet_iff_sub_notMem] at hap ⊢
    refine ⟨hwS, fun hm => ?_⟩
    have hnotT : w - m ∉ T := hap.2 hm
    exact fun hmem => hnotT ((hlower (w - m) hsub).2 hmem)
  · rintro ⟨hap, hdec⟩
    have htdec : IsDecomposable T m w := hsdec.2 hdec
    refine ⟨?_, htdec⟩
    rw [AddSubmonoid.mem_aperySet_iff_sub_notMem] at hap ⊢
    refine ⟨htail w hw0, fun hm => ?_⟩
    have hnotS : w - m ∉ S := hap.2 hm
    exact fun hmem => hnotS ((hlower (w - m) hsub).1 hmem)

/-- Consequently an old top Apéry element `w+m` cannot supply a decomposable
Apéry element `w` of the truncation: the comparison would force `w ∈ S`,
contradicting Apéry membership of `w+m`. -/
lemma old_top_not_source
    (hlower : ∀ y < cp, (y ∈ T ↔ y ∈ S))
    (htail : ∀ y ≥ cp, y ∈ T) (hmc : m ≤ cp)
    (hw0 : cp ≤ w) (hw1 : w < cp + m)
    (hnew : IsDecomposableApery T m w) :
    ¬ IsDecomposableApery S m (w + m) := by
  intro hold
  have hsame := (decomposableApery_top hlower htail hmc hw0 hw1).1 hnew
  have hwS : w ∈ S := by
    obtain ⟨a, b, _, _, hab, ha, hb⟩ := hsame.2
    exact hab ▸ S.add_mem ha hb
  rw [IsDecomposableApery, AddSubmonoid.mem_aperySet_iff_sub_notMem] at hold
  have hnot := hold.1.2 (Nat.le_add_left m w)
  simp at hnot
  exact hnot hwS

/-! ## Arithmetic recurrence -/

/-- The mass below the top, `n + sum_{j=2}^{q-1} a_j`. -/
def mass (q n : ℕ) (a : ℕ → ℤ) : ℤ :=
  (n : ℤ) + ∑ j ∈ Finset.range q, if 2 ≤ j then a j else 0

/-- Concentrated `F_q = W_0-rho` written using `a_j = alpha_j`. -/
def value (q n : ℕ) (a : ℕ → ℤ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1) +
    (∑ j ∈ Finset.range q,
      if 2 ≤ j then ((n : ℤ) * ((q : ℤ) - j) - q) * a j else 0) -
    (q : ℤ) * a q

/-- `Phi_q(n) = -C(n,3) - sum_{r=4}^{q-1} C(n+r-2,r)`. -/
def phi (q n : ℕ) : ℤ :=
  -(Nat.choose n 3 : ℤ) -
    ∑ r ∈ Finset.range q,
      if 4 ≤ r then (Nat.choose (n + r - 2) r : ℤ) else 0

/-- The exact effect of dropping the last Apéry count and lowering depth. -/
lemma value_succ_sub (k n : ℕ) (a : ℕ → ℤ) (hk : 2 ≤ k) :
    value (k + 1) n a - value k n a =
      ((n : ℤ) - 1) * mass (k + 1) n a - ((k + 1 : ℕ) : ℤ) * a (k + 1) := by
  have hc : ∀ j ∈ Finset.range k,
      (if 2 ≤ j then
          ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - j) - (k + 1 : ℕ)) * a j else 0) -
        (if 2 ≤ j then ((n : ℤ) * ((k : ℤ) - j) - k) * a j else 0) =
        if 2 ≤ j then ((n : ℤ) - 1) * a j else 0 := by
    intro j hj
    by_cases h : 2 ≤ j
    · simp [h]
      ring
    · simp [h]
  have hsum :
      (∑ j ∈ Finset.range k,
        if 2 ≤ j then
          ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - j) - (k + 1 : ℕ)) * a j else 0) -
      (∑ j ∈ Finset.range k,
        if 2 ≤ j then ((n : ℤ) * ((k : ℤ) - j) - k) * a j else 0) =
      ((n : ℤ) - 1) *
        (∑ j ∈ Finset.range k, if 2 ≤ j then a j else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : 2 ≤ j
    · simpa [h] using hc j hj
    · simp [h]
  simp only [value, mass, Finset.sum_range_succ]
  simp [hk]
  push_cast at hsum ⊢
  linear_combination hsum

/-- Depth recurrence `Phi_{k+1} = Phi_k - C(n+k-2,k)` for `k >= 4`. -/
lemma phi_succ (k n : ℕ) (hk : 4 ≤ k) :
    phi (k + 1) n = phi k n - (Nat.choose (n + k - 2) k : ℤ) := by
  simp [phi, Finset.sum_range_succ, hk]
  ring

/-- The Key-Lemma gap after conductor truncation. -/
lemma gap_succ (k n : ℕ) (a : ℕ → ℤ) (hk : 4 ≤ k) :
    (value (k + 1) n a - phi (k + 1) n) =
      (value k n a - phi k n) +
        (((n : ℤ) - 1) * mass (k + 1) n a - ((k + 1 : ℕ) : ℤ) * a (k + 1) +
          (Nat.choose (n + k - 2) k : ℤ)) := by
  have hv := value_succ_sub k n a (by omega : 2 ≤ k)
  rw [phi_succ k n hk]
  linear_combination hv

/-- If the preceding-depth bound holds and the defect is nonnegative, the
next-depth bound follows. -/
lemma key_step_of_nonneg_defect {k n : ℕ} {a : ℕ → ℤ} {G : ℤ}
    (hk : 4 ≤ k)
    (hprev : 0 ≤ value k n a - phi k n)
    (hdef : G = ((n : ℤ) - 1) * mass (k + 1) n a -
      ((k + 1 : ℕ) : ℤ) * a (k + 1) + (Nat.choose (n + k - 2) k : ℤ))
    (hnonneg : 0 ≤ G) :
    phi (k + 1) n ≤ value (k + 1) n a := by
  have hg := gap_succ k n a hk
  rw [← hdef] at hg
  omega

/-- A violation after a proved predecessor forces the top-heavy inequality. -/
lemma top_heavy_of_violation {k n : ℕ} {a : ℕ → ℤ}
    (hk : 4 ≤ k)
    (hprev : 0 ≤ value k n a - phi k n)
    (hbad : value (k + 1) n a < phi (k + 1) n) :
    ((k + 1 : ℕ) : ℤ) * a (k + 1) >
      ((n : ℤ) - 1) * mass (k + 1) n a + (Nat.choose (n + k - 2) k : ℤ) := by
  have hg := gap_succ k n a hk
  omega

/-- The predecessor's slack is bounded by the negative defect. -/
lemma predecessor_slack_bound {k n : ℕ} {a : ℕ → ℤ}
    (hk : 4 ≤ k) (hbad : value (k + 1) n a < phi (k + 1) n) :
    value k n a - phi k n <
      ((k + 1 : ℕ) : ℤ) * a (k + 1) -
        ((n : ℤ) - 1) * mass (k + 1) n a - (Nat.choose (n + k - 2) k : ℤ) := by
  have hg := gap_succ k n a hk
  omega

/-! Kernel/native checked numerical instances. -/

/-- The `q=5, n=2` obstruction to nonnegative one-step defect. -/
def counterexampleAlpha : ℕ → ℤ
  | 3 => 1
  | 5 => 1
  | _ => 0

example : value 5 2 counterexampleAlpha = 2 := by native_decide
example : value 4 2 counterexampleAlpha = 4 := by native_decide
example : phi 5 2 = -1 := by native_decide
example : phi 4 2 = 0 := by native_decide
example : value 5 2 counterexampleAlpha - value 4 2 counterexampleAlpha +
    (Nat.choose (2 + 4 - 2) 4 : ℤ) = -1 := by native_decide
example : phi 8 3 = -27 := by native_decide
example : phi 7 3 = -19 := by native_decide

/-- The shifted `q=8, n=3` equality table. -/
def shiftedAlpha : ℕ → ℤ
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | _ => 0

example : value 8 3 shiftedAlpha = -27 := by native_decide
example : value 7 3 shiftedAlpha = -19 := by native_decide
example : value 8 3 shiftedAlpha - value 7 3 shiftedAlpha +
    (Nat.choose (3 + 7 - 2) 7 : ℤ) = 0 := by native_decide

#print axioms decomposableApery_below
#print axioms decomposableApery_top
#print axioms old_top_not_source
#print axioms value_succ_sub
#print axioms phi_succ
#print axioms gap_succ
#print axioms key_step_of_nonneg_defect
#print axioms top_heavy_of_violation
#print axioms predecessor_slack_bound

end ConcentratedTruncation

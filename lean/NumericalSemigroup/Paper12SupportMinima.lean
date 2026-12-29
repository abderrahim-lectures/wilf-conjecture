import NumericalSemigroup.Paper12SupportRecycledWitnesses

/-! # Paper 12: exact support-minimum statements and certificate bridges

The bounded predicates in this file are semantic propositions checked by the
exact enumeration programs cited in `REPORT.md`.  Tail predicates are the
separate CAD/LP/companion-paper inputs.  No such proposition is proved here.
-/

open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.Paper12

namespace NumericalSemigroup.Paper12.Support

/-! ## Exact `B_q(3)` values used at depths four through seven -/

theorem Bq4_three : Bq 4 3 = -1 := by
  apply Paper11.LP.Bq_eq_of_min (k := 3) (-1) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Paper6Corrected.bTerm, Nat.choose]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hjq⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

theorem Bq5_three : Bq 5 3 = -6 := by
  apply Paper11.LP.Bq_eq_of_min (k := 4) (-6) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Paper6Corrected.bTerm, Nat.choose]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hjq⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

theorem Bq6_three : Bq 6 3 = -12 := by
  apply Paper11.LP.Bq_eq_of_min (k := 4) (-12) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Paper6Corrected.bTerm, Nat.choose]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hjq⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

theorem Bq7_three : Bq 7 3 = -24 := by
  apply Paper11.LP.Bq_eq_of_min (k := 5) (-24) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Paper6Corrected.bTerm, Nat.choose]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hjq⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-! ## `thm:supportmin`: bounded minima and the depth-six all-`m` extension -/

/-- The twelve exact finite-box minima.  The three profiles are always in the
order `(3,0)`, `(2,1)`, `(1,2)`. -/
def SupportMinBoxCertificate : Prop :=
  BoundedMin 4 3 3 0 18 (-1) ∧ BoundedMin 4 3 2 1 18 2 ∧
  BoundedMin 4 3 1 2 18 0 ∧
  BoundedMin 5 3 3 0 49 (-1) ∧ BoundedMin 5 3 2 1 49 3 ∧
  BoundedMin 5 3 1 2 49 0 ∧
  BoundedMin 6 3 3 0 47 (-3) ∧ BoundedMin 6 3 2 1 47 2 ∧
  BoundedMin 6 3 1 2 47 (-1) ∧
  BoundedMin 7 3 3 0 90 (-3) ∧ BoundedMin 7 3 2 1 90 5 ∧
  BoundedMin 7 3 1 2 90 (-1)

/-- The separate companion-paper depth-six tail input. -/
def SupportMinQ6TailCertificate : Prop :=
  TailBound 6 3 3 0 47 (-3) ∧ TailBound 6 3 2 1 47 2 ∧
  TailBound 6 3 1 2 47 (-1)

/-- **Candidate `thm:supportmin`.**  No all-multiplicity extrapolation is
made at depths four, five or seven. -/
theorem thm_supportmin (hbox : SupportMinBoxCertificate)
    (htail : SupportMinQ6TailCertificate) :
    SupportMinBoxCertificate ∧
    (Bq 4 3 = -1 ∧ Bq 4 3 < 2 ∧ Bq 4 3 < 0 ∧
      Bq 5 3 < -1 ∧ Bq 5 3 < 3 ∧ Bq 5 3 < 0 ∧
      Bq 6 3 < -3 ∧ Bq 6 3 < 2 ∧ Bq 6 3 < -1 ∧
      Bq 7 3 < -3 ∧ Bq 7 3 < 5 ∧ Bq 7 3 < -1) ∧
    (GlobalMin 6 3 3 0 (-3) ∧ GlobalMin 6 3 2 1 2 ∧
      GlobalMin 6 3 1 2 (-1)) := by
  refine ⟨hbox, ?_, ?_⟩
  · rw [Bq4_three, Bq5_three, Bq6_three, Bq7_three]
    norm_num
  · rcases hbox with ⟨_, _, _, _, _, _, h60, h61, h62, _⟩
    rcases htail with ⟨ht0, ht1, ht2⟩
    exact ⟨globalMin_of_boundedMin_tail h60 ht0,
      globalMin_of_boundedMin_tail h61 ht1,
      globalMin_of_boundedMin_tail h62 ht2⟩

/-! ## Depth nine, including `thm:supportmin9p2` -/

/-- Exact exhaustive boxes `m ≤ 182` for the three depth-nine profiles. -/
def Q9BoxCertificate : Prop :=
  BoundedMin 9 3 3 0 182 (-9) ∧ BoundedMin 9 3 2 1 182 0 ∧
  BoundedMin 9 3 1 2 182 (-1)

/-- Exact CAD, closure-stratum, cell and cell-free tail inputs above `m=182`. -/
def Q9TailCertificate : Prop :=
  TailBound 9 3 3 0 182 (-9) ∧ TailBound 9 3 2 1 182 0 ∧
  TailBound 9 3 1 2 182 (-1)

/-- **Candidate `thm:supportmin9p2`.** -/
theorem thm_supportmin9p2
    (hbox : BoundedMin 9 3 1 2 182 (-1))
    (htail : TailBound 9 3 1 2 182 (-1)) :
    GlobalMin 9 3 1 2 (-1) := by
  exact globalMin_of_boundedMin_tail hbox htail

/-- **Candidate `thm:supportmin89`.** -/
theorem thm_supportmin89 (hbox : Q9BoxCertificate) (htail : Q9TailCertificate) :
    GlobalMin 9 3 3 0 (-9) ∧ GlobalMin 9 3 2 1 0 ∧
      GlobalMin 9 3 1 2 (-1) := by
  rcases hbox with ⟨h30, h21, h12⟩
  rcases htail with ⟨ht30, ht21, ht12⟩
  exact ⟨globalMin_of_boundedMin_tail h30 ht30,
    globalMin_of_boundedMin_tail h21 ht21,
    thm_supportmin9p2 h12 ht12⟩

/-! ## `thm:supportmin810` -/

/-- Six exhaustive finite boxes with their individual multiplicity limits. -/
def Support810BoxCertificate : Prop :=
  BoundedMin 8 3 3 0 266 (-6) ∧ BoundedMin 8 3 2 1 224 1 ∧
  BoundedMin 8 3 1 2 152 (-3) ∧
  BoundedMin 10 3 3 0 105 (-10) ∧ BoundedMin 10 3 2 1 147 (-1) ∧
  BoundedMin 10 3 1 2 160 (-6)

/-- The six corresponding CAD/LP tail certificates. -/
def Support810TailCertificate : Prop :=
  TailBound 8 3 3 0 266 (-6) ∧ TailBound 8 3 2 1 224 1 ∧
  TailBound 8 3 1 2 152 (-3) ∧
  TailBound 10 3 3 0 105 (-10) ∧ TailBound 10 3 2 1 147 (-1) ∧
  TailBound 10 3 1 2 160 (-6)

/-- **Candidate `thm:supportmin810`.**  The displayed witnesses are already
proved unconditionally in `Paper12SupportRecycledWitnesses`. -/
theorem thm_supportmin810 (hbox : Support810BoxCertificate)
    (htail : Support810TailCertificate) :
    (GlobalMin 8 3 3 0 (-6) ∧ GlobalMin 8 3 2 1 1 ∧
      GlobalMin 8 3 1 2 (-3) ∧ GlobalMin 10 3 3 0 (-10) ∧
      GlobalMin 10 3 2 1 (-1) ∧ GlobalMin 10 3 1 2 (-6)) ∧
    (Witness 8 3 3 0 (-6) ∧ Witness 8 3 2 1 1 ∧
      Witness 8 3 1 2 (-3) ∧ Witness 10 3 3 0 (-10) ∧
      Witness 10 3 2 1 (-1) ∧ Witness 10 3 1 2 (-6)) := by
  rcases hbox with ⟨h80, h81, h82, h100, h101, h102⟩
  rcases htail with ⟨ht80, ht81, ht82, ht100, ht101, ht102⟩
  refine ⟨⟨globalMin_of_boundedMin_tail h80 ht80,
    globalMin_of_boundedMin_tail h81 ht81,
    globalMin_of_boundedMin_tail h82 ht82,
    globalMin_of_boundedMin_tail h100 ht100,
    globalMin_of_boundedMin_tail h101 ht101,
    globalMin_of_boundedMin_tail h102 ht102⟩,
    Witnesses.supportmin810_witnesses⟩

/-! ## `thm:supportn4q4` -/

/-- Exact finite enumeration at `m ≤ 50`, shared by all four profiles. -/
def SupportN4Q4BoxCertificate : Prop :=
  BoundedMin 4 4 2 2 50 4 ∧ BoundedMin 4 4 1 3 50 0 ∧
  BoundedMin 4 4 4 0 50 (-4) ∧ BoundedMin 4 4 3 1 50 4

/-- LP/indicator/concentrated/window tail inputs for the four profiles. -/
def SupportN4Q4TailCertificate : Prop :=
  TailBound 4 4 2 2 50 4 ∧ TailBound 4 4 1 3 50 0 ∧
  TailBound 4 4 4 0 50 (-4) ∧ TailBound 4 4 3 1 50 4

/-- **Candidate `thm:supportn4q4`.** -/
theorem thm_supportn4q4 (hbox : SupportN4Q4BoxCertificate)
    (htail : SupportN4Q4TailCertificate) :
    (GlobalMin 4 4 2 2 4 ∧ GlobalMin 4 4 1 3 0 ∧
      GlobalMin 4 4 4 0 (-4) ∧ GlobalMin 4 4 3 1 4) ∧
    (Witness 4 4 2 2 4 ∧ Witness 4 4 1 3 0 ∧
      Witness 4 4 4 0 (-4) ∧ Witness 4 4 3 1 4) := by
  rcases hbox with ⟨h22, h13, h40, h31⟩
  rcases htail with ⟨ht22, ht13, ht40, ht31⟩
  exact ⟨⟨globalMin_of_boundedMin_tail h22 ht22,
    globalMin_of_boundedMin_tail h13 ht13,
    globalMin_of_boundedMin_tail h40 ht40,
    globalMin_of_boundedMin_tail h31 ht31⟩,
    Witnesses.supportn4q4_witnesses⟩

/-! ## `thm:supportq3` -/

/-- Valid `(n,p₁)` pairs at depth three, with `p₂=n-p₁`. -/
def Depth3Profile (n p₁ : ℕ) : Prop :=
  (n = 4 ∧ 1 ≤ p₁ ∧ p₁ ≤ 4) ∨
  (n = 5 ∧ 1 ≤ p₁ ∧ p₁ ≤ 5) ∨
  (n = 6 ∧ 1 ≤ p₁ ∧ p₁ ≤ 6)

/-- The exact table in `thm:supportq3`; zero is only a default off the table. -/
def depth3Min (n p₁ : ℕ) : ℤ :=
  match n, p₁ with
  | 4, 4 => 0 | 4, 3 => 3 | 4, 2 => 1 | 4, 1 => 1
  | 5, 5 => 0 | 5, 4 => 6 | 5, 3 => 3 | 5, 2 => 2 | 5, 1 => 2
  | 6, 6 => 0 | 6, 5 => 10 | 6, 4 => 6 | 6, 3 => 4 | 6, 2 => 3 | 6, 1 => 4
  | _, _ => 0

/-- Cellwise LP and finite small-`rho` combinatorial lower-bound tables. -/
def Depth3LowerCertificate : Prop :=
  ∀ n p₁, Depth3Profile n p₁ →
    LowerBound 3 n p₁ (n - p₁) (depth3Min n p₁)

/-- Explicit witness invariants for every row of the depth-three table. -/
def Depth3WitnessCertificate : Prop :=
  ∀ n p₁, Depth3Profile n p₁ →
    Witness 3 n p₁ (n - p₁) (depth3Min n p₁)

/-- **Candidate `thm:supportq3`.** -/
theorem thm_supportq3 (hlower : Depth3LowerCertificate)
    (hwit : Depth3WitnessCertificate) {n p₁ : ℕ} (h : Depth3Profile n p₁) :
    GlobalMin 3 n p₁ (n - p₁) (depth3Min n p₁) := by
  exact globalMin_iff_lowerBound_and_witness.mpr ⟨hlower n p₁ h, hwit n p₁ h⟩

end NumericalSemigroup.Paper12.Support

#print axioms NumericalSemigroup.Paper12.Support.Bq4_three
#print axioms NumericalSemigroup.Paper12.Support.thm_supportmin
#print axioms NumericalSemigroup.Paper12.Support.thm_supportmin89
#print axioms NumericalSemigroup.Paper12.Support.thm_supportmin810
#print axioms NumericalSemigroup.Paper12.Support.thm_supportn4q4
#print axioms NumericalSemigroup.Paper12.Support.thm_supportq3

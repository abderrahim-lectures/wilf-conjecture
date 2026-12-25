import Mathlib

/-!
# Two-level rational faces of the relaxed Kunz polyhedron

This file formalizes Section "Rational faces of the relaxed Kunz polyhedron"
of `papers/wilf-cross-domain-obstructions.tex` (Paper 28 of the Wilf programme).

The definitions are minimal and faithful:
* `InRelaxedKunz m x` is the relaxed Kunz polyhedron `P'_m` of
  Bruns--García-Sánchez--O'Neill--Wilburne, written with coordinates on `ℕ`
  (only indices `1 ≤ i < m` are constrained).
* `kunzSlack m x i j` is the slack of the defining inequality for the pair
  `(i,j)` (with `i+j ≠ m`).
* `eOf m x` and `tOf m x` are the face invariants read off from the active
  (tight) inequalities, as in BGOW Corollary 3.11.
* `FaceOf m A` is the face cut out by the tight equalities associated to a
  nonempty proper subset `A ⊂ {1,...,m-1}`, and `RelIntFaceOf m A x` says
  that `x` lies in its relative interior (no additional tight equality).
* `MOf`, `cOf`, `gOf`, `WOf` are the face-point invariants used in the paper.
-/

namespace WilfCrossDomain

open Finset

/-! ## Basic relaxed Kunz polyhedron -/

/-- The slack of the defining relaxed-Kunz inequality for `(i,j)`.
For indices in `1..m-1` with `i+j ≠ m`, this is
`x_i + x_j - x_{i+j}` if `i+j < m`, and
`x_i + x_j + 1 - x_{i+j-m}` if `i+j > m`.
The formula below unifies both cases via `(i+j) % m`. -/
noncomputable def kunzSlack (m : ℕ) (x : ℕ → ℚ) (i j : ℕ) : ℚ :=
  x i + x j + (if m < i + j then (1 : ℚ) else 0) - x ((i + j) % m)

/-- Membership in the relaxed Kunz polyhedron `P'_m`. -/
def InRelaxedKunz (m : ℕ) (x : ℕ → ℚ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < m → 1 ≤ j → j < m → i + j ≠ m →
    0 ≤ kunzSlack m x i j

/-- The active (tight) right-hand-side residues of the point `x`. -/
noncomputable def tightRhs (m : ℕ) (x : ℕ → ℚ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (m - 1)).filter fun k =>
    ∃ i j : ℕ,
      1 ≤ i ∧ i < m ∧ 1 ≤ j ∧ j < m ∧ i + j ≠ m ∧
        kunzSlack m x i j = 0 ∧ (i + j) % m = k

/-- The active (tight) left-hand-side residue indices of the point `x`. -/
noncomputable def tightLhs (m : ℕ) (x : ℕ → ℚ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (m - 1)).filter fun a =>
    ∃ i j : ℕ,
      1 ≤ i ∧ i < m ∧ 1 ≤ j ∧ j < m ∧ i + j ≠ m ∧
        kunzSlack m x i j = 0 ∧ (i = a ∨ j = a)

/-- Face invariant `e` (BGOW Corollary 3.11), read from the active equalities:
`e - 1` variables do not occur on a right-hand side. -/
noncomputable def eOf (m : ℕ) (x : ℕ → ℚ) : ℕ :=
  m - (tightRhs m x).card

/-- Face invariant `t` (BGOW Corollary 3.11), read from the active equalities:
`t` variables do not occur on a left-hand side. -/
noncomputable def tOf (m : ℕ) (x : ℕ → ℚ) : ℕ :=
  (m - 1) - (tightLhs m x).card

/-- The face `F_A` cut out by the tight equalities attached to `A`. -/
def FaceOf (m : ℕ) (A : Finset ℕ) : Set (ℕ → ℚ) :=
  {y | InRelaxedKunz m y ∧
    ∀ i j : ℕ, 1 ≤ i → i < m → 1 ≤ j → j < m → i + j ≠ m →
      i ∈ A → j ∈ A → (i + j) % m ∉ A → kunzSlack m y i j = 0}

/-- `y` lies in the relative interior of the face `F_A`: it is in `F_A` and
has no active equality outside the defining tight set of `F_A`. -/
def RelIntFaceOf (m : ℕ) (A : Finset ℕ) (y : ℕ → ℚ) : Prop :=
  y ∈ FaceOf m A ∧
    ∀ i j : ℕ, 1 ≤ i → i < m → 1 ≤ j → j < m → i + j ≠ m →
      kunzSlack m y i j = 0 → i ∈ A ∧ j ∈ A ∧ (i + j) % m ∉ A

/-- The complement of `A` inside the nonzero residues `{1,...,m-1}`. -/
def complementResidues (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m - 1)) \ A

/-- `R(A)`: residues in `B` which are sums of two elements of `A` modulo `m`. -/
def RSet (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (complementResidues m A).filter fun k =>
    ∃ a ∈ A, ∃ b ∈ A, (a + b) % m = k

/-- `U(A)`: elements of `A` occurring as a summand in a tight equality. -/
def USet (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a =>
    ∃ b ∈ A, (a + b) % m ∈ complementResidues m A

/-- Analytic `s(A) = |R(A)|`. -/
noncomputable def sOf (m : ℕ) (A : Finset ℕ) : ℕ := (RSet m A).card

/-! ## The two-level point -/

/-- `ε_i = 1` on `A`, `2` on its complement, as a rational number. -/
noncomputable def epsVal (A : Finset ℕ) (i : ℕ) : ℚ :=
  if i ∈ A then 1 else 2

/-- The two-level rational point `x_i = (h-i)/m` on `A` and
`x_i = (2h-i)/m` on the complement. -/
noncomputable def twoLevelPoint (m : ℕ) (A : Finset ℕ) (h : ℕ) (i : ℕ) : ℚ :=
  (epsVal A i * (h : ℚ) - (i : ℚ)) / (m : ℚ)

lemma epsVal_mem {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) : epsVal A i = 1 := by
  simp [epsVal, hi]

lemma epsVal_not_mem {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) : epsVal A i = 2 := by
  simp [epsVal, hi]

lemma epsVal_pos (A : Finset ℕ) (i : ℕ) : 0 < epsVal A i := by
  unfold epsVal; split_ifs <;> norm_num

lemma epsVal_ge_one (A : Finset ℕ) (i : ℕ) : (1 : ℚ) ≤ epsVal A i := by
  unfold epsVal; split_ifs <;> norm_num

lemma epsVal_le_two (A : Finset ℕ) (i : ℕ) : epsVal A i ≤ 2 := by
  unfold epsVal; split_ifs <;> norm_num

lemma epsVal_eq_cases (A : Finset ℕ) (i : ℕ) :
    epsVal A i = 1 ∨ epsVal A i = 2 := by
  unfold epsVal; split_ifs <;> simp

lemma epsVal_zero_iff (A : Finset ℕ) (i j k : ℕ) :
    epsVal A i + epsVal A j - epsVal A k = 0 ↔
      i ∈ A ∧ j ∈ A ∧ k ∉ A := by
  unfold epsVal
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;>
    simp [hi, hj, hk] <;> norm_num

/-- The basic identity `m x_i + i = ε_i h`. -/
lemma mul_twoLevelPoint_add {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h i : ℕ) :
    (m : ℚ) * twoLevelPoint m A h i + (i : ℚ) = epsVal A i * (h : ℚ) := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold twoLevelPoint
  field_simp [hmq]
  ring

/-- Carry identity for residues modulo `m` in the range `1..m-1`. -/
lemma mod_add_carry {m i j : ℕ} (_hm : 0 < m) (him : i < m) (hjm : j < m)
    (hij : i + j ≠ m) :
    ((i + j) % m) + (if m < i + j then m else 0) = i + j := by
  by_cases hlt : i + j < m
  · have hmod : (i + j) % m = i + j := Nat.mod_eq_of_lt hlt
    have hnot : ¬ m < i + j := by omega
    simp [hmod, hnot]
  · have hgt : m < i + j := by omega
    have hle : i + j - m < m := by omega
    have hmod : (i + j) % m = i + j - m := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hgt), Nat.mod_eq_of_lt hle]
    simp [hmod, hgt]
    omega

/-- Sign and tightness of the two-level slack. -/
lemma mul_kunzSlack_twoLevelPoint {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m)
    (hij : i + j ≠ m) :
    (m : ℚ) * kunzSlack m (twoLevelPoint m A h) i j =
      (epsVal A i + epsVal A j - epsVal A ((i + j) % m)) * (h : ℚ) := by
  have hxi := mul_twoLevelPoint_add hm A h i
  have hxj := mul_twoLevelPoint_add hm A h j
  have hxk := mul_twoLevelPoint_add hm A h ((i + j) % m)
  have hcarry_nat := mod_add_carry hm him hjm hij
  have hcarry_q : (((i + j) % m : ℕ) : ℚ) - (i : ℚ) - (j : ℚ) +
      (if m < i + j then (1 : ℚ) else 0) * (m : ℚ) = 0 := by
    have hc := congrArg (fun n : ℕ => (n : ℚ)) hcarry_nat
    push_cast at hc
    by_cases hgt : m < i + j
    · simp only [hgt, ite_true, one_mul] at hc ⊢
      linarith
    · simp only [hgt, ite_false, mul_zero, add_zero] at hc ⊢
      linarith
  unfold kunzSlack
  calc
    (m : ℚ) * (twoLevelPoint m A h i + twoLevelPoint m A h j +
        (if m < i + j then (1 : ℚ) else 0) -
        twoLevelPoint m A h ((i + j) % m))
        = ((m : ℚ) * twoLevelPoint m A h i + (i : ℚ)) +
          ((m : ℚ) * twoLevelPoint m A h j + (j : ℚ)) -
          ((m : ℚ) * twoLevelPoint m A h ((i + j) % m) + (((i + j) % m : ℕ) : ℚ)) +
          ((((i + j) % m : ℕ) : ℚ) - (i : ℚ) - (j : ℚ) +
            (if m < i + j then (1 : ℚ) else 0) * (m : ℚ)) := by ring
    _ = (epsVal A i + epsVal A j - epsVal A ((i + j) % m)) * (h : ℚ) := by
      rw [hxi, hxj, hxk, hcarry_q, add_zero]
      ring

/-- Nonnegativity of the two-level slack. -/
lemma twoLevel_slack_nonneg {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m)
    (hij : i + j ≠ m) :
    0 ≤ kunzSlack m (twoLevelPoint m A h) i j := by
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hmul := mul_kunzSlack_twoLevelPoint hm A h hi1 him hj1 hjm hij
  have hh : (0 : ℚ) ≤ (h : ℚ) := by positivity
  have hcoef : 0 ≤ epsVal A i + epsVal A j - epsVal A ((i + j) % m) := by
    have hi := epsVal_ge_one A i
    have hj := epsVal_ge_one A j
    have hk := epsVal_le_two A ((i + j) % m)
    linarith
  have hnonneg : 0 ≤ (epsVal A i + epsVal A j - epsVal A ((i + j) % m)) * (h : ℚ) :=
    mul_nonneg hcoef hh
  rw [← hmul] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg hmq

/-- Tightness criterion for the two-level point. -/
lemma twoLevel_slack_eq_zero_iff {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    (_hA : ∀ a ∈ A, 1 ≤ a ∧ a < m) (hh : 0 < h)
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m)
    (hij : i + j ≠ m) :
    kunzSlack m (twoLevelPoint m A h) i j = 0 ↔
      i ∈ A ∧ j ∈ A ∧ (i + j) % m ∉ A := by
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hhq : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hmul := mul_kunzSlack_twoLevelPoint hm A h hi1 him hj1 hjm hij
  have hiff : (epsVal A i + epsVal A j - epsVal A ((i + j) % m)) * (h : ℚ) = 0 ↔
      epsVal A i + epsVal A j - epsVal A ((i + j) % m) = 0 := by
    constructor
    · intro h0; exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hhq)
    · intro h0; rw [h0, zero_mul]
  constructor
  · intro h0
    have hcoef : epsVal A i + epsVal A j - epsVal A ((i + j) % m) = 0 := by
      apply hiff.mp
      rw [← hmul, h0, mul_zero]
    exact (epsVal_zero_iff A i j ((i + j) % m)).mp hcoef
  · intro ht
    have hcoef : epsVal A i + epsVal A j - epsVal A ((i + j) % m) = 0 :=
      (epsVal_zero_iff A i j ((i + j) % m)).mpr ht
    have hmulzero : (m : ℚ) * kunzSlack m (twoLevelPoint m A h) i j = 0 := by
      rw [hmul, hcoef, zero_mul]
    exact (mul_eq_zero.mp hmulzero).resolve_left (ne_of_gt hmq)


/-! ## General two-level lemma -/

/-- `(i+j) mod m` lies in the nonzero residue range when `i,j ∈ 1..m-1`
and `i+j ≠ m`. -/
lemma mod_mem_Icc {m i j : ℕ} (hm : 0 < m)
    (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m)
    (hij : i + j ≠ m) :
    (i + j) % m ∈ Finset.Icc 1 (m - 1) := by
  rw [Finset.mem_Icc]
  constructor
  · rcases Nat.lt_trichotomy (i + j) m with hlt | heq | hgt
    · have hmod : (i + j) % m = i + j := Nat.mod_eq_of_lt hlt
      omega
    · exact (hij heq).elim
    · have hmod : (i + j) % m = i + j - m := by
        rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hgt), Nat.mod_eq_of_lt (by omega)]
      omega
  · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ hm)

/-- Positivity of the two-level point. -/
lemma twoLevelPoint_ge_one {m : ℕ} (hm : 3 ≤ m) (A : Finset ℕ) (hne : A.Nonempty)
    (hA : A ⊆ Finset.Icc 1 (m - 1)) (h : ℕ) (hh : m + A.max' hne ≤ h) :
    ∀ i : ℕ, 1 ≤ i → i < m → (1 : ℚ) ≤ twoLevelPoint m A h i := by
  intro i hi1 him
  have hm0 : 0 < m := by omega
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm0
  have hle_div : ∀ a : ℚ, (1 : ℚ) ≤ a / (m : ℚ) ↔ (m : ℚ) ≤ a := by
    intro a
    rw [le_div_iff₀ hmq]
    ring_nf
  rw [twoLevelPoint, hle_div]
  by_cases hiA : i ∈ A
  · rw [epsVal_mem hiA]
    have hleL : i ≤ A.max' hne := Finset.le_max' A i hiA
    have hnat : m + i ≤ h := by omega
    have hq : (m : ℚ) + (i : ℚ) ≤ (h : ℚ) := by exact_mod_cast hnat
    linarith
  · rw [epsVal_not_mem hiA]
    have hne' := hne
    rcases hne' with ⟨a, haA⟩
    have haIcc := hA haA
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haIcc).1
    have hleL : a ≤ A.max' hne := Finset.le_max' A a haA
    have hL1 : 1 ≤ A.max' hne := by omega
    have hnat : m + i ≤ 2 * h := by omega
    have hq : (m : ℚ) + (i : ℚ) ≤ 2 * (h : ℚ) := by exact_mod_cast hnat
    linarith

/-- Membership of the two-level point in `P'_m`. -/
lemma twoLevelPoint_mem_relaxedKunz {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ) :
    InRelaxedKunz m (twoLevelPoint m A h) := by
  intro i j hi1 him hj1 hjm hij
  exact twoLevel_slack_nonneg hm A h hi1 him hj1 hjm hij

/-- Membership characterization for `tightRhs`. -/
lemma mem_tightRhs {m : ℕ} {x : ℕ → ℚ} {k : ℕ} :
    k ∈ tightRhs m x ↔
      (1 ≤ k ∧ k ≤ m - 1) ∧
        ∃ i j : ℕ, 1 ≤ i ∧ i < m ∧ 1 ≤ j ∧ j < m ∧ i + j ≠ m ∧
          kunzSlack m x i j = 0 ∧ (i + j) % m = k := by
  classical
  simp [tightRhs, Finset.mem_filter, Finset.mem_Icc]

/-- Membership characterization for `RSet`. -/
lemma mem_RSet {m : ℕ} {A : Finset ℕ} {k : ℕ} :
    k ∈ RSet m A ↔
      (1 ≤ k ∧ k ≤ m - 1) ∧ k ∉ A ∧
        ∃ a ∈ A, ∃ b ∈ A, (a + b) % m = k := by
  classical
  simp [RSet, complementResidues, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, and_assoc]

/-- Membership characterization for `tightLhs`. -/
lemma mem_tightLhs {m : ℕ} {x : ℕ → ℚ} {a : ℕ} :
    a ∈ tightLhs m x ↔
      (1 ≤ a ∧ a ≤ m - 1) ∧
        ∃ i j : ℕ, 1 ≤ i ∧ i < m ∧ 1 ≤ j ∧ j < m ∧ i + j ≠ m ∧
          kunzSlack m x i j = 0 ∧ (i = a ∨ j = a) := by
  classical
  simp [tightLhs, Finset.mem_filter, Finset.mem_Icc]

/-- Membership characterization for `USet`. -/
lemma mem_USet {m : ℕ} {A : Finset ℕ} {a : ℕ} :
    a ∈ USet m A ↔
      a ∈ A ∧ ∃ b ∈ A, (a + b) % m ∈ complementResidues m A := by
  simp [USet]

/-- The active right-hand sides of the two-level point are `R(A)`. -/
lemma tightRhs_twoLevelPoint {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    (hh : 0 < h) (hA : ∀ a ∈ A, 1 ≤ a ∧ a < m) :
    tightRhs m (twoLevelPoint m A h) = RSet m A := by
  classical
  ext k
  rw [mem_tightRhs, mem_RSet]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, i, j, hi1, him, hj1, hjm, hij, hslack, hmod⟩
    have ht := (twoLevel_slack_eq_zero_iff hm A h hA hh hi1 him hj1 hjm hij).mp hslack
    exact ⟨⟨hk1, hk2⟩, by rw [← hmod]; exact ht.2.2, i, ht.1, j, ht.2.1, hmod⟩
  · rintro ⟨⟨hk1, hk2⟩, hknotA, i, hiA, j, hjA, hmod⟩
    have hi := hA i hiA
    have hj := hA j hjA
    have hij : i + j ≠ m := by
      intro heq
      have h0 : (i + j) % m = 0 := by rw [heq, Nat.mod_self]
      have hk0 : k = 0 := by rw [← hmod, h0]
      omega
    have hslack := (twoLevel_slack_eq_zero_iff hm A h hA hh hi.1 hi.2 hj.1 hj.2 hij).mpr
      ⟨hiA, hjA, by rw [hmod]; exact hknotA⟩
    exact ⟨⟨hk1, hk2⟩, i, j, hi.1, hi.2, hj.1, hj.2, hij, hslack, hmod⟩

/-- The active left-hand sides of the two-level point are `U(A)`. -/
lemma tightLhs_twoLevelPoint {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    (hh : 0 < h) (hA : ∀ a ∈ A, 1 ≤ a ∧ a < m) :
    tightLhs m (twoLevelPoint m A h) = USet m A := by
  classical
  ext a
  rw [mem_tightLhs, mem_USet]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, i, j, hi1, him, hj1, hjm, hij, hslack, hsum⟩
    have ht := (twoLevel_slack_eq_zero_iff hm A h hA hh hi1 him hj1 hjm hij).mp hslack
    have hk_mem : (i + j) % m ∈ Finset.Icc 1 (m - 1) :=
      mod_mem_Icc hm hi1 him hj1 hjm hij
    have hk_notA : (i + j) % m ∉ A := ht.2.2
    rcases hsum with hia | hja
    · have haA : a ∈ A := by rw [← hia]; exact ht.1
      refine ⟨haA, j, ht.2.1, ?_⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · have hmod : (a + j) % m = (i + j) % m := by rw [← hia]
        rw [hmod]; exact hk_mem
      · have hmod : (a + j) % m = (i + j) % m := by rw [← hia]
        rw [hmod]; exact hk_notA
    · have haA : a ∈ A := by rw [← hja]; exact ht.2.1
      refine ⟨haA, i, ht.1, ?_⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · have hmod : (a + i) % m = (i + j) % m := by
          rw [← hja, Nat.add_comm]
        rw [hmod]; exact hk_mem
      · have hmod : (a + i) % m = (i + j) % m := by
          rw [← hja, Nat.add_comm]
        rw [hmod]; exact hk_notA
  · rintro ⟨haA, b, hbA, hkcomp⟩
    have ha := hA a haA
    have hb := hA b hbA
    have hkIcc := (Finset.mem_sdiff.mp hkcomp).1
    have hknotA := (Finset.mem_sdiff.mp hkcomp).2
    have hkpos : 1 ≤ (a + b) % m := (Finset.mem_Icc.mp hkIcc).1
    have hab_ne_m : a + b ≠ m := by
      intro heq
      rw [heq, Nat.mod_self] at hkpos
      omega
    have hslack := (twoLevel_slack_eq_zero_iff hm A h hA hh ha.1 ha.2 hb.1 hb.2 hab_ne_m).mpr
      ⟨haA, hbA, hknotA⟩
    exact ⟨⟨ha.1, Nat.le_sub_one_of_lt ha.2⟩, a, b, ha.1, ha.2, hb.1, hb.2,
      hab_ne_m, hslack, Or.inl rfl⟩

lemma eOf_twoLevelPoint {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    (hh : 0 < h) (hA : ∀ a ∈ A, 1 ≤ a ∧ a < m) :
    eOf m (twoLevelPoint m A h) = m - (RSet m A).card := by
  unfold eOf
  rw [tightRhs_twoLevelPoint hm A h hh hA]

lemma tOf_twoLevelPoint {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    (hh : 0 < h) (hA : ∀ a ∈ A, 1 ≤ a ∧ a < m) :
    tOf m (twoLevelPoint m A h) = (m - 1) - (USet m A).card := by
  unfold tOf
  rw [tightLhs_twoLevelPoint hm A h hh hA]

/-- The two-level point lies in the relative interior of `F_A`. -/
lemma twoLevelPoint_relIntFace {m : ℕ} (hm : 0 < m) (A : Finset ℕ) (h : ℕ)
    (hh : 0 < h) (hA : ∀ a ∈ A, 1 ≤ a ∧ a < m) :
    RelIntFaceOf m A (twoLevelPoint m A h) := by
  constructor
  · refine ⟨twoLevelPoint_mem_relaxedKunz hm A h, ?_⟩
    intro i j hi1 him hj1 hjm hij hiA hjA hknotA
    exact (twoLevel_slack_eq_zero_iff hm A h hA hh hi1 him hj1 hjm hij).mpr
      ⟨hiA, hjA, hknotA⟩
  · intro i j hi1 him hj1 hjm hij hslack
    exact (twoLevel_slack_eq_zero_iff hm A h hA hh hi1 him hj1 hjm hij).mp hslack

/-! ## Point invariants `M, c, g, W` -/

/-- `M = max_i (m x_i + i)`. -/
noncomputable def MOf (m : ℕ) (x : ℕ → ℚ) : ℚ :=
  if h : (Finset.Icc 1 (m - 1)).Nonempty then
    ((Finset.Icc 1 (m - 1)).image (fun i => (m : ℚ) * x i + (i : ℚ))).max'
      (Finset.Nonempty.image h _)
  else 0

/-- `c = M - m + 1`. -/
noncomputable def cOf (m : ℕ) (x : ℕ → ℚ) : ℚ :=
  MOf m x - (m : ℚ) + 1

/-- `g = ∑_{i=1}^{m-1} x_i`. -/
noncomputable def gOf (m : ℕ) (x : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 (m - 1), x i

/-- `W(x) = e(F) (c - g) - c`. -/
noncomputable def WOf (m : ℕ) (e : ℕ) (x : ℕ → ℚ) : ℚ :=
  (e : ℚ) * (cOf m x - gOf m x) - cOf m x

lemma sum_Icc_one_eq (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 (m - 1), (i : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m; simp
      · have hm1 : 1 ≤ m := by omega
        have htop : m + 1 - 1 = m := by omega
        rw [htop]
        have hstep : ∑ i ∈ Finset.Icc 1 m, (i : ℚ) =
            (∑ i ∈ Finset.Icc 1 (m - 1), (i : ℚ)) + (m : ℚ) := by
          have hm : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm]
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1)]
          rw [show m - 1 + 1 = m by omega]
        rw [hstep, ih]
        push_cast
        ring

/-- Sum of `ε_i` over the coordinates. -/
lemma sum_epsVal {m : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (m - 1)) :
    (∑ i ∈ Finset.Icc 1 (m - 1), epsVal A i) =
      ((2 * (m - 1) - A.card : ℕ) : ℚ) := by
  classical
  let s := Finset.Icc 1 (m - 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => i ∈ A) (fun i => epsVal A i)
  have hfilter_eq : s.filter (fun i => i ∈ A) = A := by
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hx⟩; exact hx
    · intro hx
      exact ⟨Finset.mem_Icc.mp (hA hx), hx⟩
  have hsum1 : (∑ i ∈ s.filter (fun i => i ∈ A), epsVal A i) = (A.card : ℚ) := by
    rw [hfilter_eq]
    calc
      (∑ i ∈ A, epsVal A i) = ∑ i ∈ A, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi; exact epsVal_mem hi
      _ = (A.card : ℚ) := by simp
  have hsum2 : (∑ i ∈ s.filter (fun i => ¬ i ∈ A), epsVal A i) =
      (2 * (s.filter (fun i => ¬ i ∈ A)).card : ℕ) := by
    calc
      (∑ i ∈ s.filter (fun i => ¬ i ∈ A), epsVal A i) =
          ∑ i ∈ s.filter (fun i => ¬ i ∈ A), (2 : ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi; rw [epsVal_not_mem (Finset.mem_filter.mp hi).2]
      _ = ((s.filter (fun i => ¬ i ∈ A)).card : ℚ) * 2 := by simp
      _ = (2 * (s.filter (fun i => ¬ i ∈ A)).card : ℕ) := by push_cast; ring
  have hcard_s : s.card = m - 1 := by simp [s]
  have hcard_split := Finset.card_filter_add_card_filter_not (s := s) (p := fun i => i ∈ A)
  have hcard_not : (s.filter (fun i => ¬ i ∈ A)).card = m - 1 - A.card := by
    have h1 : (s.filter (fun i => i ∈ A)).card = A.card := by rw [hfilter_eq]
    omega
  rw [← hsplit, hsum1, hsum2, hcard_not]
  have hle : A.card ≤ m - 1 := by
    rw [← hcard_s]
    exact Finset.card_le_card hA
  have hmcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub hm]
    push_cast
    ring
  have hsub1 : ((2 * (m - 1 - A.card) : ℕ) : ℚ) =
      2 * ((m : ℚ) - 1 - (A.card : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hle, hmcast]
    push_cast
    ring
  have hsub2 : ((2 * (m - 1) - A.card : ℕ) : ℚ) =
      2 * ((m : ℚ) - 1) - (A.card : ℚ) := by
    rw [Nat.cast_sub (by omega : A.card ≤ 2 * (m - 1))]
    push_cast
    rw [hmcast]
  rw [hsub1, hsub2]
  ring

lemma gOf_twoLevelPoint {m : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (m - 1)) (h : ℕ) :
    gOf m (twoLevelPoint m A h) =
      ((((2 * (m - 1) - A.card : ℕ) : ℚ) * (h : ℚ) -
        (m : ℚ) * ((m : ℚ) - 1) / 2) / (m : ℚ)) := by
  let s := Finset.Icc 1 (m - 1)
  unfold gOf
  have hterm : ∀ i ∈ s,
      twoLevelPoint m A h i = (epsVal A i * (h : ℚ) - (i : ℚ)) / (m : ℚ) := by
    intro i hi; rfl
  calc
    (∑ i ∈ s, twoLevelPoint m A h i)
        = ∑ i ∈ s, (epsVal A i * (h : ℚ) - (i : ℚ)) / (m : ℚ) := by
          exact Finset.sum_congr rfl hterm
    _ = (∑ i ∈ s, (epsVal A i * (h : ℚ) - (i : ℚ))) / (m : ℚ) := by
          rw [Finset.sum_div]
    _ = (((∑ i ∈ s, epsVal A i) * (h : ℚ) - (∑ i ∈ s, (i : ℚ)))) / (m : ℚ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ = ((((2 * (m - 1) - A.card : ℕ) : ℚ) * (h : ℚ) -
          (∑ i ∈ s, (i : ℚ))) / (m : ℚ)) := by
          rw [sum_epsVal hm hA]
    _ = ((((2 * (m - 1) - A.card : ℕ) : ℚ) * (h : ℚ) -
          (m : ℚ) * ((m : ℚ) - 1) / 2) / (m : ℚ)) := by
          rw [sum_Icc_one_eq]

lemma MOf_twoLevelPoint {m : ℕ} (hm : 2 ≤ m) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 (m - 1))
    (hB : (complementResidues m A).Nonempty) (h : ℕ) :
    MOf m (twoLevelPoint m A h) = 2 * (h : ℚ) := by
  let s := Finset.Icc 1 (m - 1)
  have hs : s.Nonempty := ⟨1, by simp [s]; omega⟩
  unfold MOf
  rw [dif_pos hs]
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [mul_twoLevelPoint_add (by omega : 0 < m) A h i]
    have hle := epsVal_le_two A i
    have hh0 : (0 : ℚ) ≤ (h : ℚ) := by positivity
    nlinarith
  · rcases hB with ⟨b, hb⟩
    have hbIcc : b ∈ s := (Finset.mem_sdiff.mp hb).1
    have hbnotA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    refine Finset.le_max' _ (2 * (h : ℚ)) ?_
    refine Finset.mem_image.mpr ⟨b, hbIcc, ?_⟩
    rw [mul_twoLevelPoint_add (by omega : 0 < m) A h b]
    rw [epsVal_not_mem hbnotA]

lemma cOf_twoLevelPoint {m : ℕ} (hm : 2 ≤ m) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 (m - 1))
    (hB : (complementResidues m A).Nonempty) (h : ℕ) :
    cOf m (twoLevelPoint m A h) = 2 * (h : ℚ) - (m : ℚ) + 1 := by
  unfold cOf
  rw [MOf_twoLevelPoint hm A hA hB h]

/-! ## The explicit family `A_r` -/

/-- `A_r = {1,3,...,2r-1} ∪ {2r}`. -/
def Ar (r : ℕ) : Finset ℕ :=
  (Finset.range r).image (fun t => 2 * t + 1) ∪ {2 * r}

lemma mem_Ar {r x : ℕ} :
    x ∈ Ar r ↔ (∃ t, t < r ∧ x = 2 * t + 1) ∨ x = 2 * r := by
  simp only [Ar, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro (⟨t, ht, h⟩ | h)
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr h
  · rintro (⟨t, ht, h⟩ | h)
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr h

lemma Ar_nonempty (r : ℕ) : (Ar r).Nonempty := by
  refine ⟨2 * r, ?_⟩
  rw [mem_Ar]
  right; rfl

lemma max_Ar {r : ℕ} (hr : 1 ≤ r) : (Ar r).max' (Ar_nonempty r) = 2 * r := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rw [mem_Ar] at hx
    rcases hx with ⟨t, ht, rfl⟩ | rfl <;> omega
  · exact Finset.le_max' _ _ (by rw [mem_Ar]; right; rfl)

lemma Ar_subset {r : ℕ} (hr : 1 ≤ r) :
    Ar r ⊆ Finset.Icc 1 (4 * r - 1) := by
  intro x hx
  rw [mem_Ar] at hx
  rw [Finset.mem_Icc]
  rcases hx with ⟨t, ht, rfl⟩ | rfl <;> omega

lemma Ar_card (r : ℕ) : (Ar r).card = r + 1 := by
  have hdisj : Disjoint ((Finset.range r).image (fun t => 2 * t + 1)) ({2 * r}) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro ⟨t, ht, heq⟩
    omega
  rw [Ar, Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_range]
    simp
  · intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega

lemma Ar_add_lt {r i j : ℕ} (hi : i ∈ Ar r) (hj : j ∈ Ar r)
    (hij : i + j ≠ 4 * r) : i + j < 4 * r := by
  rw [mem_Ar] at hi hj
  rcases hi with ⟨a, ha, rfl⟩ | rfl <;> rcases hj with ⟨b, hb, rfl⟩ | rfl <;> omega

/-- The residue set `E` of sums of two elements of `A_r`. -/
def Eset (r : ℕ) : Finset ℕ :=
  ((Finset.range (2 * r - 1)).image (fun t => 2 * (t + 1))) ∪
    ((Finset.range r).image (fun t => 2 * r + 1 + 2 * t))

lemma mem_Eset {r x : ℕ} :
    x ∈ Eset r ↔
      (∃ t, t < 2 * r - 1 ∧ x = 2 * (t + 1)) ∨
      (∃ t, t < r ∧ x = 2 * r + 1 + 2 * t) := by
  simp only [Eset, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr ⟨t, ht, h.symm⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr ⟨t, ht, h.symm⟩

lemma Eset_card (r : ℕ) : (Eset r).card = 3 * r - 1 := by
  have hdisj : Disjoint
      ((Finset.range (2 * r - 1)).image (fun t => 2 * (t + 1)))
      ((Finset.range r).image (fun t => 2 * r + 1 + 2 * t)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    rcases hx with ⟨a, ha, rfl⟩
    rcases hx' with ⟨b, hb, heq⟩
    omega
  rw [Eset, Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_range, Finset.card_range]
      omega
    · intro a b h
      change 2 * r + 1 + 2 * a = 2 * r + 1 + 2 * b at h
      omega
  · intro a b h
    change 2 * (a + 1) = 2 * (b + 1) at h
    omega

/-- `R(A_r)` is `E \ {2r}`. -/
lemma RSet_Ar_eq {r : ℕ} (hr : 3 ≤ r) :
    RSet (4 * r) (Ar r) = (Eset r).erase (2 * r) := by
  classical
  ext k
  rw [mem_RSet, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hknotA, a, haA, b, hbA, hmod⟩
    have h2rA : (2 * r) ∈ Ar r := by rw [mem_Ar]; right; rfl
    have hkE : k ∈ Eset r := by
      rw [mem_Eset]
      rw [mem_Ar] at haA hbA
      rcases haA with ⟨ta, hta, rfl⟩ | rfl <;> rcases hbA with ⟨tb, htb, rfl⟩ | rfl
      · left
        have hsumlt : 2 * ta + 1 + (2 * tb + 1) < 4 * r := by omega
        have hmod' : (2 * ta + 1 + (2 * tb + 1)) % (4 * r) = 2 * ta + 1 + (2 * tb + 1) :=
          Nat.mod_eq_of_lt hsumlt
        have hk_eq : k = 2 * ((ta + tb) + 1) := by
          rw [← hmod, hmod']
          omega
        refine ⟨ta + tb, by omega, hk_eq⟩
      · right
        have hsumlt : 2 * ta + 1 + 2 * r < 4 * r := by omega
        have hmod' : (2 * ta + 1 + 2 * r) % (4 * r) = 2 * ta + 1 + 2 * r :=
          Nat.mod_eq_of_lt hsumlt
        have hk_eq : k = 2 * r + 1 + 2 * ta := by
          rw [← hmod, hmod']
          omega
        exact ⟨ta, hta, hk_eq⟩
      · right
        have hsumlt : 2 * r + (2 * tb + 1) < 4 * r := by omega
        have hmod' : (2 * r + (2 * tb + 1)) % (4 * r) = 2 * r + (2 * tb + 1) :=
          Nat.mod_eq_of_lt hsumlt
        have hk_eq : k = 2 * r + 1 + 2 * tb := by
          rw [← hmod, hmod']
          omega
        exact ⟨tb, htb, hk_eq⟩
      · exfalso
        have hsum0 : (2 * r + 2 * r) % (4 * r) = 0 := by
          have hh : 2 * r + 2 * r = 4 * r := by omega
          rw [hh, Nat.mod_self]
        have hk0 : k = 0 := by rw [← hmod, hsum0]
        omega
    refine ⟨?_, hkE⟩
    intro hk2
    apply hknotA
    rw [hk2]
    exact h2rA
  · rintro ⟨hkne, hkE⟩
    rw [mem_Eset] at hkE
    rcases hkE with ⟨t, ht, hk⟩ | ⟨t, ht, hk⟩
    · -- even branch
      have hrange : 1 ≤ k ∧ k ≤ 4 * r - 1 := by omega
      have hknotA : k ∉ Ar r := by
        rw [mem_Ar]
        rintro (⟨s, hs, heq⟩ | heq)
        · omega
        · exact hkne heq
      let s := if t < r then t else r - 1
      let u := t - s
      have hs : s < r := by dsimp [s]; split_ifs with h <;> omega
      have hu : u < r := by dsimp [u, s]; split_ifs with h <;> omega
      have hst : s ≤ t := by dsimp [s]; split_ifs with h <;> omega
      have hsu : s + u = t := by dsimp [u]; omega
      refine ⟨hrange, hknotA, 2 * s + 1, ?_, 2 * u + 1, ?_, ?_⟩
      · rw [mem_Ar]; left; exact ⟨s, hs, rfl⟩
      · rw [mem_Ar]; left; exact ⟨u, hu, rfl⟩
      · have hsum : (2 * s + 1) + (2 * u + 1) = k := by rw [hk]; omega
        rw [hsum]
        exact Nat.mod_eq_of_lt (by omega)
    · -- odd branch
      have hrange : 1 ≤ k ∧ k ≤ 4 * r - 1 := by omega
      have hknotA : k ∉ Ar r := by
        rw [mem_Ar]
        rintro (⟨s, hs, heq⟩ | heq) <;> omega
      refine ⟨hrange, hknotA, 2 * r, ?_, 2 * t + 1, ?_, ?_⟩
      · rw [mem_Ar]; right; rfl
      · rw [mem_Ar]; left; exact ⟨t, ht, rfl⟩
      · have hsum : 2 * r + (2 * t + 1) = k := by rw [hk]; omega
        rw [hsum]
        exact Nat.mod_eq_of_lt (by omega)

lemma Ar_complement_nonempty {r : ℕ} (hr : 3 ≤ r) :
    (complementResidues (4 * r) (Ar r)).Nonempty := by
  refine ⟨2, ?_⟩
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [Finset.mem_Icc]; omega
  · rw [mem_Ar]; omega

lemma RSet_Ar_card {r : ℕ} (hr : 3 ≤ r) :
    (RSet (4 * r) (Ar r)).card = 3 * r - 2 := by
  rw [RSet_Ar_eq hr, Finset.card_erase_of_mem]
  · rw [Eset_card]; omega
  · rw [mem_Eset]
    left
    refine ⟨r - 1, by omega, ?_⟩
    omega

lemma USet_Ar_eq {r : ℕ} (hr : 1 ≤ r) :
    USet (4 * r) (Ar r) = Ar r := by
  classical
  ext a
  rw [mem_USet]
  constructor
  · intro h; exact h.1
  · intro haA
    refine ⟨haA, ?_⟩
    rw [mem_Ar] at haA
    rcases haA with ⟨t, ht, rfl⟩ | rfl
    · refine ⟨2 * r, ?_, ?_⟩
      · rw [mem_Ar]; right; rfl
      · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_Icc]
          have hsumlt : 2 * t + 1 + 2 * r < 4 * r := by omega
          have hmod : (2 * t + 1 + 2 * r) % (4 * r) = 2 * t + 1 + 2 * r :=
            Nat.mod_eq_of_lt hsumlt
          rw [hmod]; constructor <;> omega
        · have hsumlt : 2 * t + 1 + 2 * r < 4 * r := by omega
          have hmod : (2 * t + 1 + 2 * r) % (4 * r) = 2 * t + 1 + 2 * r :=
            Nat.mod_eq_of_lt hsumlt
          rw [hmod, mem_Ar]
          rintro (⟨s, hs, heq⟩ | heq) <;> omega
    · refine ⟨1, ?_, ?_⟩
      · rw [mem_Ar]; left; exact ⟨0, by omega, by norm_num⟩
      · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_Icc]
          have hmod : (2 * r + 1) % (4 * r) = 2 * r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; constructor <;> omega
        · have hmod : (2 * r + 1) % (4 * r) = 2 * r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, mem_Ar]
          rintro (⟨s, hs, heq⟩ | heq) <;> omega

lemma USet_Ar_card {r : ℕ} (hr : 1 ≤ r) :
    (USet (4 * r) (Ar r)).card = r + 1 := by
  rw [USet_Ar_eq hr, Ar_card]

/-! ## Evaluation on the family `A_r` -/

lemma hA_Ar {r : ℕ} (hr : 3 ≤ r) : ∀ a ∈ Ar r, 1 ≤ a ∧ a < 4 * r := by
  intro a ha
  have hs := Ar_subset (by omega : 1 ≤ r) ha
  rw [Finset.mem_Icc] at hs
  omega

lemma eOf_Ar {r : ℕ} (hr : 3 ≤ r) :
    eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = r + 2 := by
  rw [eOf_twoLevelPoint (by omega : 0 < 4 * r) (Ar r) (6 * r) (by omega) (hA_Ar hr)]
  rw [RSet_Ar_card hr]
  omega

lemma tOf_Ar {r : ℕ} (hr : 3 ≤ r) :
    tOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = 3 * r - 2 := by
  rw [tOf_twoLevelPoint (by omega : 0 < 4 * r) (Ar r) (6 * r) (by omega) (hA_Ar hr)]
  rw [USet_Ar_card (by omega : 1 ≤ r)]
  omega

lemma cOf_Ar {r : ℕ} (hr : 3 ≤ r) :
    cOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = 8 * (r : ℚ) + 1 := by
  have hc := cOf_twoLevelPoint (by omega : 2 ≤ 4 * r) (Ar r)
    (Ar_subset (by omega : 1 ≤ r)) (Ar_complement_nonempty hr) (6 * r)
  rw [hc]
  push_cast
  ring

lemma gOf_Ar {r : ℕ} (hr : 3 ≤ r) :
    gOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = (17 * (r : ℚ) - 8) / 2 := by
  have hg := gOf_twoLevelPoint (by omega : 1 ≤ 4 * r)
    (Ar_subset (by omega : 1 ≤ r)) (6 * r)
  rw [hg, Ar_card]
  have hcard : 2 * (4 * r - 1) - (r + 1) = 7 * r - 3 := by omega
  rw [hcard]
  have hcast : ((7 * r - 3 : ℕ) : ℚ) = 7 * (r : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 7 * r)]
    push_cast
    ring
  rw [hcast]
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  push_cast
  field_simp
  ring

lemma WOf_Ar {r : ℕ} (hr : 3 ≤ r) :
    WOf (4 * r) (eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)))
        (twoLevelPoint (4 * r) (Ar r) (6 * r)) =
      -(((r : ℚ) ^ 2 + 8 * (r : ℚ) - 18) / 2) := by
  unfold WOf
  rw [eOf_Ar hr, cOf_Ar hr, gOf_Ar hr]
  push_cast
  ring

lemma WOf_Ar_neg {r : ℕ} (hr : 3 ≤ r) :
    WOf (4 * r) (eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)))
        (twoLevelPoint (4 * r) (Ar r) (6 * r)) < 0 := by
  rw [WOf_Ar hr]
  have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hpos : 0 < (r : ℚ) ^ 2 + 8 * (r : ℚ) - 18 := by nlinarith
  linarith

/-- `Lemma lem:twolevelface`. -/
theorem lem_twolevelface {m : ℕ} (hm : 3 ≤ m) (A : Finset ℕ) (hne : A.Nonempty)
    (hA : A ⊆ Finset.Icc 1 (m - 1))
    (hB : (complementResidues m A).Nonempty)
    (h : ℕ) (hh : m + A.max' hne ≤ h) :
    (∀ i : ℕ, 1 ≤ i → i < m → (1 : ℚ) ≤ twoLevelPoint m A h i) ∧
    InRelaxedKunz m (twoLevelPoint m A h) ∧
    RelIntFaceOf m A (twoLevelPoint m A h) ∧
    eOf m (twoLevelPoint m A h) = m - sOf m A ∧
    tOf m (twoLevelPoint m A h) = (m - 1) - (USet m A).card := by
  have hm0 : 0 < m := by omega
  have hhpos : 0 < h := by
    have hne' := hne
    rcases hne' with ⟨a, ha⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA ha)).1
    have haL : a ≤ A.max' hne := Finset.le_max' A a ha
    omega
  have hA' : ∀ a ∈ A, 1 ≤ a ∧ a < m := by
    intro a ha
    have := Finset.mem_Icc.mp (hA ha)
    omega
  refine ⟨twoLevelPoint_ge_one hm A hne hA h hh,
    twoLevelPoint_mem_relaxedKunz hm0 A h, ?_, ?_, ?_⟩
  · exact twoLevelPoint_relIntFace hm0 A h hhpos hA'
  · simpa [sOf] using eOf_twoLevelPoint hm0 A h hhpos hA'
  · exact tOf_twoLevelPoint hm0 A h hhpos hA'

/-- `Theorem thm:rationalfaces`. -/
theorem thm_rationalfaces (r : ℕ) (hr : 3 ≤ r) :
    RelIntFaceOf (4 * r) (Ar r)
        (twoLevelPoint (4 * r) (Ar r) (6 * r)) ∧
    eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = r + 2 ∧
    tOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = 3 * r - 2 ∧
    eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) ≤
        tOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) ∧
    2 * eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) < 4 * r ∧
    cOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = 8 * (r : ℚ) + 1 ∧
    gOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)) = (17 * (r : ℚ) - 8) / 2 ∧
    WOf (4 * r) (eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)))
        (twoLevelPoint (4 * r) (Ar r) (6 * r)) =
      -(((r : ℚ) ^ 2 + 8 * (r : ℚ) - 18) / 2) ∧
    WOf (4 * r) (eOf (4 * r) (twoLevelPoint (4 * r) (Ar r) (6 * r)))
        (twoLevelPoint (4 * r) (Ar r) (6 * r)) < 0 := by
  refine ⟨?_, eOf_Ar hr, tOf_Ar hr, ?_, ?_, cOf_Ar hr, gOf_Ar hr, WOf_Ar hr, WOf_Ar_neg hr⟩
  · exact twoLevelPoint_relIntFace (by omega : 0 < 4 * r) (Ar r) (6 * r)
      (by omega) (hA_Ar hr)
  · rw [eOf_Ar hr, tOf_Ar hr]
    omega
  · rw [eOf_Ar hr]
    omega

/-! ## The integer point on the same face -/

/-- Integer points of the relaxed Kunz polyhedron with `x_i ≥ 1`:
the standard Kunz-vector characterization. -/
def IsKunzVector (m : ℕ) (y : ℕ → ℚ) : Prop :=
  InRelaxedKunz m y ∧
    (∀ i : ℕ, 1 ≤ i → i < m → (1 : ℚ) ≤ y i) ∧
    (∀ i : ℕ, 1 ≤ i → i < m → ∃ n : ℕ, y i = (n : ℚ))

lemma epsVal_mem_relaxedKunz (m : ℕ) (A : Finset ℕ) :
    InRelaxedKunz m (epsVal A) := by
  intro i j hi1 him hj1 hjm hij
  unfold kunzSlack
  have h1 := epsVal_ge_one A i
  have h2 := epsVal_ge_one A j
  have h3 := epsVal_le_two A ((i + j) % m)
  have hd : (0 : ℚ) ≤ (if m < i + j then (1 : ℚ) else 0) := by
    split_ifs <;> norm_num
  linarith

lemma epsVal_slack_eq_zero_iff_Ar {r : ℕ} (hr : 3 ≤ r)
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i < 4 * r)
    (hj1 : 1 ≤ j) (hjm : j < 4 * r) (hij : i + j ≠ 4 * r) :
    kunzSlack (4 * r) (epsVal (Ar r)) i j = 0 ↔
      i ∈ Ar r ∧ j ∈ Ar r ∧ (i + j) % (4 * r) ∉ Ar r := by
  unfold kunzSlack
  have hd : (0 : ℚ) ≤ (if 4 * r < i + j then (1 : ℚ) else 0) := by
    split_ifs <;> norm_num
  constructor
  · intro h0
    by_cases hiA : i ∈ Ar r
    · by_cases hjA : j ∈ Ar r
      · have hknot : (i + j) % (4 * r) ∉ Ar r := by
          by_contra hkA
          rw [epsVal_mem hiA, epsVal_mem hjA, epsVal_mem hkA] at h0
          linarith
        exact ⟨hiA, hjA, hknot⟩
      · exfalso
        rw [epsVal_mem hiA, epsVal_not_mem hjA] at h0
        have hk := epsVal_le_two (Ar r) ((i + j) % (4 * r))
        linarith
    · exfalso
      by_cases hjA : j ∈ Ar r
      · rw [epsVal_not_mem hiA, epsVal_mem hjA] at h0
        have hk := epsVal_le_two (Ar r) ((i + j) % (4 * r))
        linarith
      · rw [epsVal_not_mem hiA, epsVal_not_mem hjA] at h0
        have hk := epsVal_le_two (Ar r) ((i + j) % (4 * r))
        linarith
  · rintro ⟨hiA, hjA, hknot⟩
    rw [epsVal_mem hiA, epsVal_mem hjA, epsVal_not_mem hknot]
    have hlt : i + j < 4 * r := Ar_add_lt hiA hjA hij
    have hnot : ¬ 4 * r < i + j := by omega
    simp [hnot]
    norm_num

lemma epsVal_relIntFace_Ar {r : ℕ} (hr : 3 ≤ r) :
    RelIntFaceOf (4 * r) (Ar r) (epsVal (Ar r)) := by
  constructor
  · refine ⟨epsVal_mem_relaxedKunz (4 * r) (Ar r), ?_⟩
    intro i j hi1 him hj1 hjm hij hiA hjA hknot
    exact (epsVal_slack_eq_zero_iff_Ar hr hi1 him hj1 hjm hij).mpr
      ⟨hiA, hjA, hknot⟩
  · intro i j hi1 him hj1 hjm hij hslack
    exact (epsVal_slack_eq_zero_iff_Ar hr hi1 him hj1 hjm hij).mp hslack

lemma tightRhs_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    tightRhs (4 * r) (epsVal (Ar r)) = RSet (4 * r) (Ar r) := by
  classical
  ext k
  rw [mem_tightRhs, mem_RSet]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, i, j, hi1, him, hj1, hjm, hij, hslack, hmod⟩
    have ht := (epsVal_slack_eq_zero_iff_Ar hr hi1 him hj1 hjm hij).mp hslack
    exact ⟨⟨hk1, hk2⟩, by rw [← hmod]; exact ht.2.2, i, ht.1, j, ht.2.1, hmod⟩
  · rintro ⟨⟨hk1, hk2⟩, hknot, i, hiA, j, hjA, hmod⟩
    have hi := hA_Ar hr i hiA
    have hj := hA_Ar hr j hjA
    have hij : i + j ≠ 4 * r := by
      intro heq
      have h0 : (i + j) % (4 * r) = 0 := by rw [heq, Nat.mod_self]
      have hk0 : k = 0 := by rw [← hmod, h0]
      omega
    have hslack := (epsVal_slack_eq_zero_iff_Ar hr hi.1 hi.2 hj.1 hj.2 hij).mpr
      ⟨hiA, hjA, by rw [hmod]; exact hknot⟩
    exact ⟨⟨hk1, hk2⟩, i, j, hi.1, hi.2, hj.1, hj.2, hij, hslack, hmod⟩

lemma eOf_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    eOf (4 * r) (epsVal (Ar r)) = r + 2 := by
  unfold eOf
  rw [tightRhs_epsVal_Ar hr, RSet_Ar_card hr]
  omega

lemma isKunzVector_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    IsKunzVector (4 * r) (epsVal (Ar r)) := by
  refine ⟨epsVal_mem_relaxedKunz (4 * r) (Ar r), ?_, ?_⟩
  · intro i hi1 him
    exact epsVal_ge_one (Ar r) i
  · intro i hi1 him
    rcases epsVal_eq_cases (Ar r) i with h | h
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩

lemma MOf_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    MOf (4 * r) (epsVal (Ar r)) = 12 * (r : ℚ) - 1 := by
  have hs : (Finset.Icc 1 (4 * r - 1)).Nonempty := ⟨1, by simp; omega⟩
  unfold MOf
  rw [dif_pos hs]
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    by_cases hiA : i ∈ Ar r
    · rw [epsVal_mem hiA]
      have hle : i ≤ 2 * r := by
        rw [← max_Ar (by omega : 1 ≤ r)]
        exact Finset.le_max' (Ar r) i hiA
      have hiq : (i : ℚ) ≤ 2 * (r : ℚ) := by exact_mod_cast hle
      have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      push_cast
      linarith
    · rw [epsVal_not_mem hiA]
      have h4r1 : ((4 * r - 1 : ℕ) : ℚ) = 4 * (r : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)]
        push_cast
        ring
      have hiq_nat : i ≤ 4 * r - 1 := by omega
      have hiq : (i : ℚ) ≤ 4 * (r : ℚ) - 1 := by
        rw [← h4r1]
        exact_mod_cast hiq_nat
      have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      push_cast
      linarith
  · have hbIcc : 4 * r - 1 ∈ Finset.Icc 1 (4 * r - 1) := by
      rw [Finset.mem_Icc]; omega
    have hbnot : 4 * r - 1 ∉ Ar r := by rw [mem_Ar]; omega
    refine Finset.le_max' _ (12 * (r : ℚ) - 1) ?_
    refine Finset.mem_image.mpr ⟨4 * r - 1, hbIcc, ?_⟩
    have h4r1 : ((4 * r - 1 : ℕ) : ℚ) = 4 * (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)]
      push_cast
      ring
    rw [epsVal_not_mem hbnot, h4r1]
    push_cast
    ring

lemma cOf_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    cOf (4 * r) (epsVal (Ar r)) = 8 * (r : ℚ) := by
  unfold cOf
  rw [MOf_epsVal_Ar hr]
  push_cast
  ring

lemma gOf_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    gOf (4 * r) (epsVal (Ar r)) = 7 * (r : ℚ) - 3 := by
  unfold gOf
  rw [sum_epsVal (by omega : 1 ≤ 4 * r) (Ar_subset (by omega : 1 ≤ r)), Ar_card]
  have hcard : 2 * (4 * r - 1) - (r + 1) = 7 * r - 3 := by omega
  rw [hcard]
  have hcast : ((7 * r - 3 : ℕ) : ℚ) = 7 * (r : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 7 * r)]
    push_cast
    ring
  exact hcast

lemma WOf_epsVal_Ar {r : ℕ} (hr : 3 ≤ r) :
    WOf (4 * r) (r + 2) (epsVal (Ar r)) =
      (r : ℚ) ^ 2 - 3 * (r : ℚ) + 6 := by
  unfold WOf
  rw [cOf_epsVal_Ar hr, gOf_epsVal_Ar hr]
  push_cast
  ring

lemma WOf_epsVal_Ar_pos {r : ℕ} (hr : 3 ≤ r) :
    0 < WOf (4 * r) (r + 2) (epsVal (Ar r)) := by
  rw [WOf_epsVal_Ar hr]
  have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ (r : ℚ) by linarith)
    (show (0 : ℚ) ≤ (r : ℚ) - 3 by linarith)]

/-- `Proposition prop:samefaceinteger`. -/
theorem prop_samefaceinteger (r : ℕ) (hr : 3 ≤ r) :
    IsKunzVector (4 * r) (epsVal (Ar r)) ∧
    RelIntFaceOf (4 * r) (Ar r) (epsVal (Ar r)) ∧
    eOf (4 * r) (epsVal (Ar r)) = r + 2 ∧
    cOf (4 * r) (epsVal (Ar r)) = 8 * (r : ℚ) ∧
    gOf (4 * r) (epsVal (Ar r)) = 7 * (r : ℚ) - 3 ∧
    WOf (4 * r) (r + 2) (epsVal (Ar r)) =
      (r : ℚ) ^ 2 - 3 * (r : ℚ) + 6 ∧
    0 < WOf (4 * r) (r + 2) (epsVal (Ar r)) := by
  exact ⟨isKunzVector_epsVal_Ar hr, epsVal_relIntFace_Ar hr, eOf_epsVal_Ar hr,
    cOf_epsVal_Ar hr, gOf_epsVal_Ar hr, WOf_epsVal_Ar hr, WOf_epsVal_Ar_pos hr⟩

end WilfCrossDomain

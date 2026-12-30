import NumericalSemigroup.Paper18Q6Witnesses
import NumericalSemigroup.Q6Strata
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper6Corrected

/-!
# Paper 18: exact depth-six support-{1,2} minima

The three finite computations are named `Prop` certificates.  They are not
axioms and are not asserted here: `certificates/cad_verify.py`,
`certificates/verify_lp.py`, and `certificates/finite_q6n3.cpp` are the
standalone exact checkers.  The assembly theorem takes their conjunction as
an explicit hypothesis.  The four attaining semigroups are unconditional and
kernel-checked in `Paper18Q6Witnesses.lean`.
-/

namespace NumericalSemigroup.Paper18.Q6

open NumericalSemigroup

/-- Certificate for Lemma `lem:q6cad`.  The inequalities `3*rho ≤ m` and
`48*rho ≤ m` are the natural-number forms of `alpha ≤ 1/3` and
`alpha ≤ 1/48`, since `0 < m`. -/
def lem_q6cad : Prop :=
  (∀ S : NS, HasProfile S 3 0 → 3 * S.rho ≤ S.mult →
      (-3 : ℤ) ≤ S.W0 - (S.rho : ℤ)) ∧
  (∀ S : NS, HasProfile S 2 1 → 3 * S.rho ≤ S.mult →
      (0 : ℤ) ≤ S.W0 - (S.rho : ℤ)) ∧
  (∀ S : NS, HasProfile S 1 2 → 3 * S.rho ≤ S.mult →
      (0 : ℤ) ≤ S.W0 - (S.rho : ℤ)) ∧
  (∀ S : NS, HasProfile S 2 1 → 48 * S.rho ≤ S.mult →
      (3 : ℤ) ≤ S.W0 - (S.rho : ℤ))

/-- Certificate for Lemma `lem:q6lp`: the three cell-free dual bounds. -/
def lem_q6lp : Prop :=
  (∀ S : NS, HasProfile S 3 0 →
      (-12 : ℤ) ≤ S.W0 - (S.rho : ℤ)) ∧
  (∀ S : NS, HasProfile S 2 1 →
      (-15 : ℤ) ≤ S.W0 - (S.rho : ℤ)) ∧
  (∀ S : NS, HasProfile S 1 2 →
      (-18 : ℤ) ≤ S.W0 - (S.rho : ℤ))

/-- Certificate for the lower-bound content of Lemma `lem:q6enum`.
The exact scripts also check the printed counts 120209, 410849, 456445 and
the printed minimizers; those finite data are not hidden in this predicate. -/
def lem_q6enum : Prop :=
  (∀ S : NS, HasProfile S 3 0 → S.mult ≤ 47 → (-3 : ℤ) ≤ S.W0) ∧
  (∀ S : NS, HasProfile S 2 1 → S.mult ≤ 47 → (2 : ℤ) ≤ S.W0) ∧
  (∀ S : NS, HasProfile S 1 2 → S.mult ≤ 47 → (-1 : ℤ) ≤ S.W0)

/-- All external finite certificates required by Theorem `thm:q6minima`. -/
def Q6Certificates : Prop := lem_q6cad ∧ lem_q6lp ∧ lem_q6enum

lemma cad_30 (h : lem_q6cad) {S : NS} (hS : HasProfile S 3 0)
    (ha : 3 * S.rho ≤ S.mult) : (-3 : ℤ) ≤ S.W0 - (S.rho : ℤ) :=
  h.1 S hS ha

lemma cad_21 (h : lem_q6cad) {S : NS} (hS : HasProfile S 2 1)
    (ha : 3 * S.rho ≤ S.mult) : (0 : ℤ) ≤ S.W0 - (S.rho : ℤ) :=
  h.2.1 S hS ha

lemma cad_02 (h : lem_q6cad) {S : NS} (hS : HasProfile S 1 2)
    (ha : 3 * S.rho ≤ S.mult) : (0 : ℤ) ≤ S.W0 - (S.rho : ℤ) :=
  h.2.2.1 S hS ha

lemma cad_21_small (h : lem_q6cad) {S : NS} (hS : HasProfile S 2 1)
    (ha : 48 * S.rho ≤ S.mult) : (3 : ℤ) ≤ S.W0 - (S.rho : ℤ) :=
  h.2.2.2 S hS ha

lemma lp_30 (h : lem_q6lp) {S : NS} (hS : HasProfile S 3 0) :
    (-12 : ℤ) ≤ S.W0 - (S.rho : ℤ) := h.1 S hS

lemma lp_21 (h : lem_q6lp) {S : NS} (hS : HasProfile S 2 1) :
    (-15 : ℤ) ≤ S.W0 - (S.rho : ℤ) := h.2.1 S hS

lemma lp_02 (h : lem_q6lp) {S : NS} (hS : HasProfile S 1 2) :
    (-18 : ℤ) ≤ S.W0 - (S.rho : ℤ) := h.2.2 S hS

lemma enum_30 (h : lem_q6enum) {S : NS} (hS : HasProfile S 3 0)
    (hm : S.mult ≤ 47) : (-3 : ℤ) ≤ S.W0 := h.1 S hS hm

lemma enum_21 (h : lem_q6enum) {S : NS} (hS : HasProfile S 2 1)
    (hm : S.mult ≤ 47) : (2 : ℤ) ≤ S.W0 := h.2.1 S hS hm

lemma enum_02 (h : lem_q6enum) {S : NS} (hS : HasProfile S 1 2)
    (hm : S.mult ≤ 47) : (-1 : ℤ) ≤ S.W0 := h.2.2 S hS hm

/-- Every depth-six support-{1,2} semigroup with three left primitives has
one of the three printed profiles.  This uses the existing profile-cardinality
identity and `p₁ ≥ 1`; no finite computation is involved. -/
lemma profileCases_of_support {S : NS} (hS : IsSupport12N3 S) : ProfileCases S := by
  rcases hS with ⟨hq, hn, h3, h4, h5⟩
  have hcard := Q6.Pleft_card_eq_profile (S := S) hq h5
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  have hsum : S.p 1 + S.p 2 = 3 := by omega
  have hp1le : S.p 1 ≤ 3 := by omega
  interval_cases hval : S.p 1
  · right; right
    exact ⟨⟨hq, hn, h3, h4, h5⟩, hval, by omega⟩
  · right; left
    exact ⟨⟨hq, hn, h3, h4, h5⟩, hval, by omega⟩
  · left
    exact ⟨⟨hq, hn, h3, h4, h5⟩, hval, by omega⟩

/-- Values of `W₀` on one printed profile. -/
def Values (p1 p2 : ℕ) : Set ℤ :=
  {z | ∃ S : NS, HasProfile S p1 p2 ∧ S.W0 = z}

/-- Values of `W₀` on the union of the three printed profiles. -/
def GlobalValues : Set ℤ :=
  {z | ∃ S : NS, ProfileCases S ∧ S.W0 = z}

lemma lower_30 (hcad : lem_q6cad) (hlp : lem_q6lp) (henum : lem_q6enum)
    {S : NS} (hS : HasProfile S 3 0) : (-3 : ℤ) ≤ S.W0 := by
  by_cases ha : 3 * S.rho ≤ S.mult
  · have h := cad_30 hcad hS ha
    omega
  · by_cases hw : (-3 : ℤ) ≤ S.W0
    · exact hw
    · have hm : S.mult ≤ 47 := by
        have h := lp_30 hlp hS
        have ha' : S.mult < 3 * S.rho := by omega
        omega
      have h := enum_30 henum hS hm
      omega

lemma lower_21 (hcad : lem_q6cad) (hlp : lem_q6lp) (henum : lem_q6enum)
    {S : NS} (hS : HasProfile S 2 1) : (2 : ℤ) ≤ S.W0 := by
  by_cases ha : 3 * S.rho ≤ S.mult
  · by_cases hr : 2 ≤ S.rho
    · have h := cad_21 hcad hS ha
      omega
    · by_cases hm : S.mult ≤ 47
      · exact enum_21 henum hS hm
      · have hsmall : 48 * S.rho ≤ S.mult := by omega
        have h := cad_21_small hcad hS hsmall
        omega
  · by_cases hw : (2 : ℤ) ≤ S.W0
    · exact hw
    · have hm : S.mult ≤ 47 := by
        have h := lp_21 hlp hS
        have ha' : S.mult < 3 * S.rho := by omega
        omega
      have h := enum_21 henum hS hm
      omega

lemma lower_02 (hcad : lem_q6cad) (hlp : lem_q6lp) (henum : lem_q6enum)
    {S : NS} (hS : HasProfile S 1 2) : (-1 : ℤ) ≤ S.W0 := by
  by_cases ha : 3 * S.rho ≤ S.mult
  · have h := cad_02 hcad hS ha
    omega
  · by_cases hw : (-1 : ℤ) ≤ S.W0
    · exact hw
    · have hm : S.mult ≤ 47 := by
        have h := lp_02 hlp hS
        have ha' : S.mult < 3 * S.rho := by omega
        omega
      have h := enum_02 henum hS hm
      omega

lemma mem_values_30 : (-3 : ℤ) ∈ Values 3 0 :=
  ⟨w23.data.NS, w23.hasProfile, w23.W0⟩

lemma mem_values_21 : (2 : ℤ) ∈ Values 2 1 :=
  ⟨w23r8.data.NS, w23r8.hasProfile, w23r8.W0⟩

lemma mem_values_02 : (-1 : ℤ) ∈ Values 1 2 :=
  ⟨w19r8.data.NS, w19r8.hasProfile, w19r8.W0⟩

lemma isLeast_30 (h : Q6Certificates) : IsLeast (Values 3 0) (-3) := by
  refine ⟨mem_values_30, ?_⟩
  rintro z ⟨S, hS, rfl⟩
  exact lower_30 h.1 h.2.1 h.2.2 hS

lemma isLeast_21 (h : Q6Certificates) : IsLeast (Values 2 1) 2 := by
  refine ⟨mem_values_21, ?_⟩
  rintro z ⟨S, hS, rfl⟩
  exact lower_21 h.1 h.2.1 h.2.2 hS

lemma isLeast_02 (h : Q6Certificates) : IsLeast (Values 1 2) (-1) := by
  refine ⟨mem_values_02, ?_⟩
  rintro z ⟨S, hS, rfl⟩
  exact lower_02 h.1 h.2.1 h.2.2 hS

lemma mem_globalValues : (-3 : ℤ) ∈ GlobalValues :=
  ⟨w23.data.NS, Or.inl w23.hasProfile, w23.W0⟩

lemma isLeast_global (h : Q6Certificates) : IsLeast GlobalValues (-3) := by
  refine ⟨mem_globalValues, ?_⟩
  rintro z ⟨S, hS, rfl⟩
  rcases hS with hS | hS | hS
  · exact lower_30 h.1 h.2.1 h.2.2 hS
  · have h21 := lower_21 h.1 h.2.1 h.2.2 hS
    omega
  · have h02 := lower_02 h.1 h.2.1 h.2.2 hS
    omega

/-- Conditional form of Theorem `thm:q6minima`: the three exact profile
minima and the global minimum.  The attaining generator data are proved
unconditionally in the next two declarations. -/
theorem thm_q6minima (h : Q6Certificates) :
    IsLeast (Values 3 0) (-3) ∧ IsLeast (Values 2 1) 2 ∧
      IsLeast (Values 1 2) (-1) ∧ IsLeast GlobalValues (-3) :=
  ⟨isLeast_30 h, isLeast_21 h, isLeast_02 h, isLeast_global h⟩

/-- The four attaining parameter rows, with explicit primitive generators in
place of the paper's offsets `(u₁,u₂)`.  This declaration is unconditional. -/
theorem q6_attaining_witnesses :
    (HasProfile w23.data.NS 3 0 ∧ w23.data.NS.W0 = -3 ∧
      w23.data.NS.mult = 23 ∧ w23.data.NS.rho = 0 ∧
      w23.data.NS.Pleft = {23, 39, 40}) ∧
    (HasProfile w26.data.NS 3 0 ∧ w26.data.NS.W0 = -3 ∧
      w26.data.NS.mult = 26 ∧ w26.data.NS.rho = 0 ∧
      w26.data.NS.Pleft = {26, 44, 45}) ∧
    (HasProfile w23r8.data.NS 2 1 ∧ w23r8.data.NS.W0 = 2 ∧
      w23r8.data.NS.mult = 23 ∧ w23r8.data.NS.rho = 8 ∧
      w23r8.data.NS.Pleft = {23, 36, 38}) ∧
    (HasProfile w19r8.data.NS 1 2 ∧ w19r8.data.NS.W0 = -1 ∧
      w19r8.data.NS.mult = 19 ∧ w19r8.data.NS.rho = 8 ∧
      w19r8.data.NS.Pleft = {19, 30, 31}) :=
  ⟨w23.witness, w26.witness, w23r8.witness, w19r8.witness⟩

/-- Conditional form of Corollary `cor:q6attain`: the minimum is -3 and both
printed generator/conductor forms attain it.  The witness conjuncts alone are
unconditional, as shown by `q6_attaining_witnesses`. -/
theorem cor_q6attain (h : Q6Certificates) :
    IsLeast (Values 3 0) (-3) ∧
    (HasProfile w23.data.NS 3 0 ∧ w23.data.NS.W0 = -3 ∧
      w23.data.NS.mult = 23 ∧ w23.data.NS.rho = 0 ∧
      w23.data.NS.Pleft = {23, 39, 40}) ∧
    (HasProfile w26.data.NS 3 0 ∧ w26.data.NS.W0 = -3 ∧
      w26.data.NS.mult = 26 ∧ w26.data.NS.rho = 0 ∧
      w26.data.NS.Pleft = {26, 44, 45}) :=
  ⟨isLeast_30 h, w23.witness, w26.witness⟩

/-- Values on one profile with the finite-enumeration multiplicity bound. -/
def BoundedValues (p1 p2 : ℕ) : Set ℤ :=
  {z | ∃ S : NS, HasProfile S p1 p2 ∧ S.mult ≤ 47 ∧ S.W0 = z}

lemma mem_boundedValues_30 : (-3 : ℤ) ∈ BoundedValues 3 0 :=
  ⟨w23.data.NS, w23.hasProfile, by rw [w23.mult]; decide, w23.W0⟩

lemma mem_boundedValues_21 : (2 : ℤ) ∈ BoundedValues 2 1 :=
  ⟨w23r8.data.NS, w23r8.hasProfile, by rw [w23r8.mult]; decide, w23r8.W0⟩

lemma mem_boundedValues_02 : (-1 : ℤ) ∈ BoundedValues 1 2 :=
  ⟨w19r8.data.NS, w19r8.hasProfile, by rw [w19r8.mult]; decide, w19r8.W0⟩

lemma isLeast_bounded_30 (henum : lem_q6enum) :
    IsLeast (BoundedValues 3 0) (-3) := by
  refine ⟨mem_boundedValues_30, ?_⟩
  rintro z ⟨S, hS, hm, rfl⟩
  exact enum_30 henum hS hm

lemma isLeast_bounded_21 (henum : lem_q6enum) :
    IsLeast (BoundedValues 2 1) 2 := by
  refine ⟨mem_boundedValues_21, ?_⟩
  rintro z ⟨S, hS, hm, rfl⟩
  exact enum_21 henum hS hm

lemma isLeast_bounded_02 (henum : lem_q6enum) :
    IsLeast (BoundedValues 1 2) (-1) := by
  refine ⟨mem_boundedValues_02, ?_⟩
  rintro z ⟨S, hS, hm, rfl⟩
  exact enum_02 henum hS hm

/-- The `q=6` row of Theorem `thm:support12n3minima`.  The other three rows
(q=4,5,7) are outside this module's q=6 certificate interface. -/
theorem thm_support12n3minima_q6 (henum : lem_q6enum) :
    IsLeast (BoundedValues 3 0) (-3) ∧ IsLeast (BoundedValues 2 1) 2 ∧
      IsLeast (BoundedValues 1 2) (-1) :=
  ⟨isLeast_bounded_30 henum, isLeast_bounded_21 henum, isLeast_bounded_02 henum⟩

/-- Evaluation of the existing corrected bound at `(q,n)=(6,3)`. -/
lemma Bq_six_three : Paper6Corrected.Bq 6 3 = -12 := by
  apply le_antisymm
  · have h := Paper6Corrected.Bq_le_bTerm (q := 6) (n := 3) (k := 4)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Paper6Corrected.bTerm] at h
    exact h
  · rw [Paper6Corrected.Bq_eq_inf (by norm_num : 1 ≤ 6)]
    apply Finset.le_inf'
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rcases hk with ⟨hk1, hk6⟩
    interval_cases k <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-- The `q=6` component of Corollary `cor:support12n3global`: the all-m
minimum is -3 and lies strictly above the corrected bound -12. -/
theorem cor_support12n3global_q6 (h : Q6Certificates) :
    IsLeast GlobalValues (-3) ∧ Paper6Corrected.Bq 6 3 = -12 ∧
      Paper6Corrected.Bq 6 3 < -3 := by
  rw [Bq_six_three]
  exact ⟨isLeast_global h, rfl, by norm_num⟩

end NumericalSemigroup.Paper18.Q6

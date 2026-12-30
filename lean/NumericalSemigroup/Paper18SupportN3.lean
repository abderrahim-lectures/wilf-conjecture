import NumericalSemigroup.Paper18Q6
import NumericalSemigroup.Paper18Q6Witnesses
import NumericalSemigroup.Paper6Corrected

/-!
# Paper 18: exact finite minima at `n = 3` for `q = 4,5,6,7`

The `q = 6` all-multiplicity theorem comes from `Paper18Q6`; the remaining
finite rows `q = 4,5,7` are recorded through the explicit finite certificate
`SupportN3FiniteCertificate`, checked by `verify_support_n3.py`.
-/

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.Paper18SupportN3

/-- Support-`{1,2}`, `n=3` at a fixed depth `q`: no left primitive at levels
`3, ..., q-1`. -/
def IsSupport12N3At (q : ℕ) (S : NS) : Prop :=
  S.q = q ∧ S.Pleft.card = 3 ∧ ∀ j : ℕ, 3 ≤ j → j < q → S.p j = 0

/-- Values of `W₀` at a fixed profile with multiplicity bound `M`. -/
def BoundedProfileValues (q p1 p2 M : ℕ) : Set ℤ :=
  {z | ∃ S : NS, IsSupport12N3At q S ∧ S.p 1 = p1 ∧ S.p 2 = p2 ∧
    S.mult ≤ M ∧ S.W0 = z}

/-- One profinite minimum statement for a fixed depth, profile and cutoff. -/
def SupportProfileCertificate (q p1 p2 M : ℕ) (val : ℤ) : Prop :=
  (∀ S : NS, IsSupport12N3At q S → S.p 1 = p1 → S.p 2 = p2 →
    S.mult ≤ M → val ≤ S.W0) ∧
  (∃ S : NS, IsSupport12N3At q S ∧ S.p 1 = p1 ∧ S.p 2 = p2 ∧
    S.mult ≤ M ∧ S.W0 = val)

/-- Exact finite certificate for the `q=4,5,7` rows of
`thm:support12n3minima`. -/
def SupportN3FiniteCertificate : Prop :=
  SupportProfileCertificate 4 3 0 18 (-1) ∧
  SupportProfileCertificate 4 2 1 18 2 ∧
  SupportProfileCertificate 4 1 2 18 0 ∧
  SupportProfileCertificate 5 3 0 49 (-1) ∧
  SupportProfileCertificate 5 2 1 49 3 ∧
  SupportProfileCertificate 5 1 2 49 0 ∧
  SupportProfileCertificate 7 3 0 90 (-3) ∧
  SupportProfileCertificate 7 2 1 90 5 ∧
  SupportProfileCertificate 7 1 2 90 (-1)

lemma isLeast_of_profile_certificate {q p1 p2 M : ℕ} {val : ℤ}
    (h : SupportProfileCertificate q p1 p2 M val) :
    IsLeast (BoundedProfileValues q p1 p2 M) val := by
  refine ⟨?_, ?_⟩
  · rcases h.2 with ⟨S, hS, hp1, hp2, hm, hw⟩
    exact ⟨S, hS, hp1, hp2, hm, hw⟩
  · rintro z ⟨S, hS, hp1, hp2, hm, rfl⟩
    exact h.1 S hS hp1 hp2 hm

/-- `q=6` wrapper with the common `IsSupport12N3At` notation. -/
lemma Q6_hasProfile_iff (S : NS) (p1 p2 : ℕ) :
    Paper18.Q6.HasProfile S p1 p2 ↔
      IsSupport12N3At 6 S ∧ S.p 1 = p1 ∧ S.p 2 = p2 := by
  constructor
  · rintro ⟨hsup, hp1, hp2⟩
    rcases hsup with ⟨hq, hn, h3, h4, h5⟩
    refine ⟨⟨hq, hn, ?_⟩, hp1, hp2⟩
    intro j hj3 hj6
    interval_cases j <;> assumption
  · rintro ⟨⟨hq, hn, hzero⟩, hp1, hp2⟩
    refine ⟨⟨hq, hn, hzero 3 (by decide) (by decide),
      hzero 4 (by decide) (by decide), hzero 5 (by decide) (by decide)⟩, hp1, hp2⟩

lemma Q6_boundedValues_eq (p1 p2 : ℕ) :
    Paper18.Q6.BoundedValues p1 p2 = BoundedProfileValues 6 p1 p2 47 := by
  ext z
  constructor
  · rintro ⟨S, hS, hm, rfl⟩
    exact ⟨S, (Q6_hasProfile_iff S p1 p2).mp hS |>.1,
      ((Q6_hasProfile_iff S p1 p2).mp hS).2.1,
      ((Q6_hasProfile_iff S p1 p2).mp hS).2.2, hm, rfl⟩
  · rintro ⟨S, hS, hp1, hp2, hm, rfl⟩
    exact ⟨S, (Q6_hasProfile_iff S p1 p2).mpr ⟨hS, hp1, hp2⟩, hm, rfl⟩

/-- **Paper 18 `thm:support12n3minima`** (all four depths, with the q=6
all-multiplicity certificate from `Paper18Q6`). -/
theorem thm_support12n3minima (hfin : SupportN3FiniteCertificate)
    (h6 : Paper18.Q6.lem_q6enum) :
    IsLeast (BoundedProfileValues 4 3 0 18) (-1) ∧
    IsLeast (BoundedProfileValues 4 2 1 18) 2 ∧
    IsLeast (BoundedProfileValues 4 1 2 18) 0 ∧
    IsLeast (BoundedProfileValues 5 3 0 49) (-1) ∧
    IsLeast (BoundedProfileValues 5 2 1 49) 3 ∧
    IsLeast (BoundedProfileValues 5 1 2 49) 0 ∧
    IsLeast (BoundedProfileValues 6 3 0 47) (-3) ∧
    IsLeast (BoundedProfileValues 6 2 1 47) 2 ∧
    IsLeast (BoundedProfileValues 6 1 2 47) (-1) ∧
    IsLeast (BoundedProfileValues 7 3 0 90) (-3) ∧
    IsLeast (BoundedProfileValues 7 2 1 90) 5 ∧
    IsLeast (BoundedProfileValues 7 1 2 90) (-1) := by
  rcases hfin with ⟨h4a, h4b, h4c, h5a, h5b, h5c, h7a, h7b, h7c⟩
  have h6a := Paper18.Q6.isLeast_bounded_30 h6
  have h6b := Paper18.Q6.isLeast_bounded_21 h6
  have h6c := Paper18.Q6.isLeast_bounded_02 h6
  rw [Q6_boundedValues_eq] at h6a h6b h6c
  exact ⟨isLeast_of_profile_certificate h4a, isLeast_of_profile_certificate h4b,
    isLeast_of_profile_certificate h4c, isLeast_of_profile_certificate h5a,
    isLeast_of_profile_certificate h5b, isLeast_of_profile_certificate h5c,
    h6a, h6b, h6c, isLeast_of_profile_certificate h7a,
    isLeast_of_profile_certificate h7b, isLeast_of_profile_certificate h7c⟩

/-! ## Corrected-bound evaluations at `(q,3)` -/

lemma Bq_four_three : Paper6Corrected.Bq 4 3 = -1 := by
  rw [Paper6Corrected.Bq_eq_inf (by norm_num : 1 ≤ 4)]
  apply le_antisymm
  · have h := Finset.inf'_le (s := Finset.Icc 1 4)
      (f := fun k => Paper6Corrected.bTerm 4 3 k)
      (show 3 ∈ Finset.Icc 1 4 from by decide)
    norm_num [Paper6Corrected.bTerm] at h
    exact h
  · exact Finset.le_inf' (s := Finset.Icc 1 4) ⟨1, by decide⟩
      (fun k => Paper6Corrected.bTerm 4 3 k) (by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rcases hk with ⟨h1, h2⟩
        interval_cases k <;> norm_num [Paper6Corrected.bTerm, Nat.choose])

lemma Bq_five_three : Paper6Corrected.Bq 5 3 = -6 := by
  rw [Paper6Corrected.Bq_eq_inf (by norm_num : 1 ≤ 5)]
  apply le_antisymm
  · have h := Finset.inf'_le (s := Finset.Icc 1 5)
      (f := fun k => Paper6Corrected.bTerm 5 3 k)
      (show 4 ∈ Finset.Icc 1 5 from by decide)
    norm_num [Paper6Corrected.bTerm] at h
    exact h
  · exact Finset.le_inf' (s := Finset.Icc 1 5) ⟨1, by decide⟩
      (fun k => Paper6Corrected.bTerm 5 3 k) (by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rcases hk with ⟨h1, h2⟩
        interval_cases k <;> norm_num [Paper6Corrected.bTerm, Nat.choose])

lemma Bq_seven_three : Paper6Corrected.Bq 7 3 = -24 := by
  rw [Paper6Corrected.Bq_eq_inf (by norm_num : 1 ≤ 7)]
  apply le_antisymm
  · have h := Finset.inf'_le (s := Finset.Icc 1 7)
      (f := fun k => Paper6Corrected.bTerm 7 3 k)
      (show 5 ∈ Finset.Icc 1 7 from by decide)
    norm_num [Paper6Corrected.bTerm] at h
    exact h
  · exact Finset.le_inf' (s := Finset.Icc 1 7) ⟨1, by decide⟩
      (fun k => Paper6Corrected.bTerm 7 3 k) (by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rcases hk with ⟨h1, h2⟩
        interval_cases k <;> norm_num [Paper6Corrected.bTerm, Nat.choose])

/-- The number of left primitives at a support-`{1,2}` profile is `p₁+p₂`. -/
lemma Pleft_card_eq_p1_add_p2 {q : ℕ} {S : NS} (hq : S.q = q) (hq4 : 4 ≤ q)
    (hzero : ∀ j : ℕ, 3 ≤ j → j < q → S.p j = 0) :
    S.Pleft.card = S.p 1 + S.p 2 := by
  have hsum := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega)
  rw [hq] at hsum
  have hsplit : Finset.Icc 1 (q - 1) = ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 (q - 1) := by
    ext j; simp; omega
  have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 (q - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hsum
  have hzero_sum : ∑ j ∈ Finset.Icc 3 (q - 1), S.p j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact hzero j hj.1 (by omega)
  rw [hzero_sum, add_zero] at hsum
  simpa [Finset.sum_pair] using hsum

/-- The three possible profiles of a support-`{1,2}` semigroup with `n=3`
(valid for `q ∈ {4,5,6,7}`). -/
lemma profileCases_of_support12N3At {q : ℕ} {S : NS} (hS : IsSupport12N3At q S)
    (hq4 : 4 ≤ q) (hq7 : q ≤ 7) :
    (S.p 1 = 3 ∧ S.p 2 = 0) ∨ (S.p 1 = 2 ∧ S.p 2 = 1) ∨
      (S.p 1 = 1 ∧ S.p 2 = 2) := by
  rcases hS with ⟨hq, hn, hzero⟩
  have hcard := Pleft_card_eq_p1_add_p2 hq hq4 hzero
  have hp1pos : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  have hp1le : S.p 1 ≤ 3 := by omega
  interval_cases hv : S.p 1
  · right; right; exact ⟨rfl, by omega⟩
  · right; left; exact ⟨rfl, by omega⟩
  · left; exact ⟨rfl, by omega⟩

/-- Global minima over the three profiles at `q=4,5,6,7`. -/
def GlobalSupportValues (q M : ℕ) : Set ℤ :=
  {z | ∃ S : NS, IsSupport12N3At q S ∧ S.mult ≤ M ∧ S.W0 = z}

lemma isLeast_global_of_three {q M : ℕ} {v1 v2 v3 g : ℤ}
    (hcases : ∀ S : NS, IsSupport12N3At q S →
      (S.p 1 = 3 ∧ S.p 2 = 0) ∨ (S.p 1 = 2 ∧ S.p 2 = 1) ∨
        (S.p 1 = 1 ∧ S.p 2 = 2))
    (h1 : IsLeast (BoundedProfileValues q 3 0 M) v1)
    (h2 : IsLeast (BoundedProfileValues q 2 1 M) v2)
    (h3 : IsLeast (BoundedProfileValues q 1 2 M) v3)
    (hg : g = v1 ∨ g = v2 ∨ g = v3)
    (hg_le : g ≤ v1 ∧ g ≤ v2 ∧ g ≤ v3) :
    IsLeast (GlobalSupportValues q M) g := by
  constructor
  · rcases hg with rfl | rfl | rfl
    · rcases h1.1 with ⟨S, hS, hp1, hp2, hm, hw⟩
      exact ⟨S, hS, hm, hw⟩
    · rcases h2.1 with ⟨S, hS, hp1, hp2, hm, hw⟩
      exact ⟨S, hS, hm, hw⟩
    · rcases h3.1 with ⟨S, hS, hp1, hp2, hm, hw⟩
      exact ⟨S, hS, hm, hw⟩
  · rintro z ⟨S, hS, hm, rfl⟩
    rcases hcases S hS with h30 | h21 | h12
    · have hle := h1.2 ⟨S, hS, h30.1, h30.2, hm, rfl⟩
      omega
    · have hle := h2.2 ⟨S, hS, h21.1, h21.2, hm, rfl⟩
      omega
    · have hle := h3.2 ⟨S, hS, h12.1, h12.2, hm, rfl⟩
      omega

lemma Q6_globalValues_eq :
    Paper18.Q6.GlobalValues = {z | ∃ S : NS, IsSupport12N3At 6 S ∧ S.W0 = z} := by
  ext z
  constructor
  · rintro ⟨S, hpc, rfl⟩
    rcases hpc with h | h | h
    · exact ⟨S, (Q6_hasProfile_iff S 3 0).mp h |>.1, rfl⟩
    · exact ⟨S, (Q6_hasProfile_iff S 2 1).mp h |>.1, rfl⟩
    · exact ⟨S, (Q6_hasProfile_iff S 1 2).mp h |>.1, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, ?_, rfl⟩
    have hsup : Paper18.Q6.IsSupport12N3 S := by
      rcases hS with ⟨hq, hn, hzero⟩
      exact ⟨hq, hn, hzero 3 (by decide) (by decide),
        hzero 4 (by decide) (by decide), hzero 5 (by decide) (by decide)⟩
    exact Paper18.Q6.profileCases_of_support hsup

/-- **Paper 18 `cor:support12n3global`**. -/
theorem cor_support12n3global (hfin : SupportN3FiniteCertificate)
    (h6 : Paper18.Q6.Q6Certificates) (henum : Paper18.Q6.lem_q6enum) :
    Paper6Corrected.Bq 4 3 = -1 ∧ Paper6Corrected.Bq 5 3 = -6 ∧
    Paper6Corrected.Bq 6 3 = -12 ∧ Paper6Corrected.Bq 7 3 = -24 ∧
    IsLeast (GlobalSupportValues 4 18) (-1) ∧
    IsLeast (GlobalSupportValues 5 49) (-1) ∧
    IsLeast (GlobalSupportValues 6 47) (-3) ∧
    IsLeast (GlobalSupportValues 7 90) (-3) ∧
    IsLeast {z | ∃ S : NS, IsSupport12N3At 6 S ∧ S.W0 = z} (-3) := by
  rcases hfin with ⟨h4a, h4b, h4c, h5a, h5b, h5c, h7a, h7b, h7c⟩
  have h4a' := isLeast_of_profile_certificate h4a
  have h4b' := isLeast_of_profile_certificate h4b
  have h4c' := isLeast_of_profile_certificate h4c
  have h5a' := isLeast_of_profile_certificate h5a
  have h5b' := isLeast_of_profile_certificate h5b
  have h5c' := isLeast_of_profile_certificate h5c
  have h7a' := isLeast_of_profile_certificate h7a
  have h7b' := isLeast_of_profile_certificate h7b
  have h7c' := isLeast_of_profile_certificate h7c
  have h6a := Paper18.Q6.isLeast_bounded_30 henum
  have h6b := Paper18.Q6.isLeast_bounded_21 henum
  have h6c := Paper18.Q6.isLeast_bounded_02 henum
  rw [Q6_boundedValues_eq] at h6a h6b h6c
  have hg4 := isLeast_global_of_three (q := 4) (M := 18) (g := -1)
    (fun S hS => profileCases_of_support12N3At hS (by decide) (by decide))
    h4a' h4b' h4c' (by left; rfl) (by norm_num)
  have hg5 := isLeast_global_of_three (q := 5) (M := 49) (g := -1)
    (fun S hS => profileCases_of_support12N3At hS (by decide) (by decide))
    h5a' h5b' h5c' (by left; rfl) (by norm_num)
  have hg6 := isLeast_global_of_three (q := 6) (M := 47) (g := -3)
    (fun S hS => profileCases_of_support12N3At hS (by decide) (by decide))
    h6a h6b h6c (by left; rfl) (by norm_num)
  have hg7 := isLeast_global_of_three (q := 7) (M := 90) (g := -3)
    (fun S hS => profileCases_of_support12N3At hS (by decide) (by decide))
    h7a' h7b' h7c' (by left; rfl) (by norm_num)
  have hgall : IsLeast {z | ∃ S : NS, IsSupport12N3At 6 S ∧ S.W0 = z} (-3) := by
    have hq := Paper18.Q6.isLeast_global h6
    rwa [Q6_globalValues_eq] at hq
  exact ⟨Bq_four_three, Bq_five_three, Paper18.Q6.Bq_six_three,
    Bq_seven_three, hg4, hg5, hg6, hg7, hgall⟩

end NumericalSemigroup.Paper18SupportN3

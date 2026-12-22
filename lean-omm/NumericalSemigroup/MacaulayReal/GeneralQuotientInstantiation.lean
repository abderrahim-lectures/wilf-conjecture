import NumericalSemigroup.MacaulayReal.QuotientInstantiation
import NumericalSemigroup.GeneralProfileQuotients
import NumericalSemigroup.Q5Bands

/-!
# Integer Macaulay for the general-profile quotient Hilbert functions and
depth-five band Hilbert functions

Using `integerMacaulay_of_good_values` we instantiate `IntegerMacaulay` for:
* the general-profile depth-four quotient sequences `H1Card`, `H1'Card`,
  `H2Card` of `GeneralQ4.lean`;
* the depth-five band survivor sequences `Depth5Bands.bandSurvivors S w`.
-/

namespace NumericalSemigroup

open scoped BigOperators
open Section5
open ValueBand
open NumericalSemigroup.Macaulay

/-- Enumeration of a finite set `A ⊆ ℕ` by `Fin A.card`. -/
noncomputable def genOf (A : Finset ℕ) : Fin A.card → ℕ :=
  fun i => (A.equivFin.symm i).1

lemma genOf_mem (A : Finset ℕ) (i : Fin A.card) : genOf A i ∈ A := by
  simp [genOf]

lemma genOf_surj {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) : ∃ i : Fin A.card, genOf A i = x := by
  refine ⟨A.equivFin ⟨x, hx⟩, ?_⟩
  simp [genOf]

/-- Every degree-`d` monomial in the generators `A` evaluates into `sumExact A d`. -/
lemma monValue_mem_sumExact_gen (A : Finset ℕ) {d : ℕ} (a : HilbertBand.MonD A.card d) :
    ValueBand.monValue (genOf A) a ∈ sumExact A d := by
  classical
  induction d with
  | zero =>
      have hsum : ∑ i, a.1 i = 0 := by
        have h := a.2
        unfold LocalLYM.deg at h
        exact h
      have hall : ∀ i, a.1 i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have hval : ValueBand.monValue (genOf A) a = 0 := by
        simp [ValueBand.monValue, hall]
      rw [hval, mem_sumExact_zero]
  | succ d ih =>
      have hsum : ∑ i, a.1 i = d + 1 := by
        have h := a.2
        unfold LocalLYM.deg at h
        exact h
      have hpos : ∃ i, 0 < a.1 i := by
        by_contra h
        push_neg at h
        have hzero : ∀ i, a.1 i = 0 := fun i => Nat.le_zero.mp (h i)
        have : (∑ i, a.1 i) = 0 := by simp [hzero]
        omega
      rcases hpos with ⟨i, hi⟩
      let b : HilbertBand.MonD A.card d :=
        ⟨LocalLYM.decAt a.1 i, by
          have h := LocalLYM.deg_decAt (a := a.1) (i := i) hi
          have ha := a.2
          unfold LocalLYM.deg at ha h ⊢
          omega⟩
      have ha_eq : a = HilbertBand.addUnit i b := by
        apply HilbertBand.MonD.ext
        funext j
        by_cases hji : j = i
        · subst hji
          simp [b, HilbertBand.addUnit, LocalLYM.decAt, Function.update]
          omega
        · simp [b, HilbertBand.addUnit, LocalLYM.decAt, Function.update, hji]
      rw [ha_eq, ValueBand.monValue_addUnit]
      exact sumExact_add_mem (ih b) (mem_sumExact_one.mpr (genOf_mem A i))

/-- Every exact sum of `d` elements of `A` is the value of a degree-`d`
monomial in the generators. -/
lemma exists_monValue_of_mem_sumExact_gen (A : Finset ℕ) {d ν : ℕ}
    (hν : ν ∈ sumExact A d) :
    ∃ a : HilbertBand.MonD A.card d, ValueBand.monValue (genOf A) a = ν := by
  classical
  induction d generalizing ν with
  | zero =>
      rw [mem_sumExact_zero] at hν
      subst hν
      refine ⟨⟨fun _ => 0, by simp [LocalLYM.deg]⟩, ?_⟩
      simp [ValueBand.monValue]
  | succ d ih =>
      rw [mem_sumExact_succ] at hν
      rcases hν with ⟨x, hx, a, ha, rfl⟩
      obtain ⟨b, hb⟩ := ih hx
      obtain ⟨i, hi⟩ := genOf_surj ha
      refine ⟨HilbertBand.addUnit i b, ?_⟩
      rw [ValueBand.monValue_addUnit, hb, hi]

namespace GeneralQ4

open NumericalSemigroup

lemma H1_hsurj (S : NS) (A : Finset ℕ) (d ν : ℕ)
    (hν : ν ∈ ordinarySurvivors S A d) :
    ∃ a : HilbertBand.MonD A.card d, ValueBand.monValue (genOf A) a = ν :=
  exists_monValue_of_mem_sumExact_gen A (mem_ordinarySurvivors.mp hν).1

lemma H1_hclosed (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) :
    ∀ d (a : HilbertBand.MonD A.card d) (i : Fin A.card),
      ValueBand.monValue (genOf A) a + genOf A i ∈ ordinarySurvivors S A (d + 1) →
      ValueBand.monValue (genOf A) a ∈ ordinarySurvivors S A d := by
  classical
  intro d a i h
  rw [mem_ordinarySurvivors] at h ⊢
  set ν := ValueBand.monValue (genOf A) a with hνdef
  set x := genOf A i with hxdef
  have hxS : x ∈ S := hA x (genOf_mem A i)
  have hνsum : ν ∈ sumExact A d := monValue_mem_sumExact_gen A a
  have hνS : ν ∈ S := sumExact_subset_of_subset hA hνsum
  refine ⟨hνsum, hνS, ?_⟩
  have hAp := h.2
  rw [hνdef, hxdef] at hAp
  rcases hAp.2 with hlt | hnot
  · left; omega
  · by_cases hνm : ν < S.mult
    · left; exact hνm
    · right
      have hmle : S.mult ≤ ν := by omega
      intro hsub
      apply hnot
      have heq : ν + x - S.mult = (ν - S.mult) + x := by omega
      rw [heq]
      exact S.add_mem hsub hxS

/-- The `H1'` survivor family as a noncomputable Finset. -/
noncomputable def goodH1' (S : NS) (A : Finset ℕ) (d : ℕ) : Finset ℕ := by
  classical
  exact (ordinarySurvivors S A d).filter (fun ν => ¬ highTwoMultiple S A d ν)

lemma H1'Card_eq_goodH1' (S : NS) (A : Finset ℕ) (d : ℕ) :
    H1'Card S A d = (goodH1' S A d).card := rfl

lemma H1'_hsurj (S : NS) (A : Finset ℕ) (d ν : ℕ)
    (hν : ν ∈ goodH1' S A d) :
    ∃ a : HilbertBand.MonD A.card d, ValueBand.monValue (genOf A) a = ν := by
  classical
  exact exists_monValue_of_mem_sumExact_gen A
    (mem_ordinarySurvivors.mp (Finset.mem_filter.mp hν).1).1

lemma highTwoMultiple_succ_of_mem {S : NS} {A : Finset ℕ} {d ν x : ℕ}
    (hx : x ∈ A) (h : highTwoMultiple S A d ν) :
    highTwoMultiple S A (d + 1) (ν + x) := by
  rcases h with ⟨hd2, μ, hμ, hμc, γ, hγ, rfl⟩
  refine ⟨by omega, μ, hμ, hμc, γ + x, ?_, by ring⟩
  have hx1 : x ∈ sumExact A 1 := mem_sumExact_one.mpr hx
  have h := sumExact_add_mem hγ hx1
  have heq : (d - 2) + 1 = d + 1 - 2 := by omega
  rwa [heq] at h

lemma H1'_hclosed (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) :
    ∀ d (a : HilbertBand.MonD A.card d) (i : Fin A.card),
      ValueBand.monValue (genOf A) a + genOf A i ∈ goodH1' S A (d + 1) →
      ValueBand.monValue (genOf A) a ∈ goodH1' S A d := by
  classical
  intro d a i h
  unfold goodH1' at h ⊢
  rw [Finset.mem_filter] at h ⊢
  refine ⟨H1_hclosed S A hA d a i h.1, ?_⟩
  intro hbad
  exact h.2 (highTwoMultiple_succ_of_mem (genOf_mem A i) hbad)

lemma cumSurvivors_mem_sumExact {S : NS} {A : Finset ℕ} {d ν : ℕ}
    (hν : ν ∈ cumSurvivors S A d) : ν ∈ sumExact A d := by
  rw [mem_cumSurvivors] at hν
  rcases hν with ⟨hle, hnotbad⟩
  by_cases hd0 : d = 0
  · subst hd0
    rw [mem_sumLe_zero] at hle
    rw [mem_sumExact_zero]
    exact hle
  · have hd1 : 1 ≤ d := by omega
    rw [mem_sumLe] at hle
    rcases hle with ⟨r, hr, hrex⟩
    have hr_eq : r = d := by
      by_contra hne
      have hrlt : r ≤ d - 1 := by omega
      apply hnotbad
      left
      refine ⟨hd1, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrlt, hrex⟩
    subst hr_eq
    exact hrex

lemma H2_hsurj (S : NS) (A : Finset ℕ) (d ν : ℕ)
    (hν : ν ∈ cumSurvivors S A d) :
    ∃ a : HilbertBand.MonD A.card d, ValueBand.monValue (genOf A) a = ν :=
  exists_monValue_of_mem_sumExact_gen A (cumSurvivors_mem_sumExact hν)

lemma cumBad_succ_of_mem {S : NS} {A : Finset ℕ} {d ν x : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hx : x ∈ A) (h : cumBad S A d ν) :
    cumBad S A (d + 1) (ν + x) := by
  have hxS : x ∈ S := hA x hx
  have hxge : S.mult ≤ x := hAge x hx
  rcases h with (⟨hd1, hle⟩ | ⟨hm, hsub⟩ | ⟨hd1, hex, hcut⟩)
  · left
    refine ⟨by omega, ?_⟩
    -- ν ∈ sumLe A (d-1) → ν+x ∈ sumLe A ((d+1)-1)=sumLe A d
    rw [mem_sumLe] at hle ⊢
    rcases hle with ⟨r, hr, hre⟩
    exact ⟨r + 1, by omega, by
      have := sumExact_add_mem hre (mem_sumExact_one.mpr hx)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this⟩
  · right; left
    refine ⟨by omega, ?_⟩
    have heq : ν + x - S.mult = (ν - S.mult) + x := by omega
    rw [heq]
    exact S.add_mem hsub hxS
  · right; right
    refine ⟨by omega, ?_, ?_⟩
    · have := sumExact_add_mem hex (mem_sumExact_one.mpr hx)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    · have hmul : (d + 1) * S.mult = d * S.mult + S.mult := by ring
      omega

lemma H2_hclosed (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    ∀ d (a : HilbertBand.MonD A.card d) (i : Fin A.card),
      ValueBand.monValue (genOf A) a + genOf A i ∈ cumSurvivors S A (d + 1) →
      ValueBand.monValue (genOf A) a ∈ cumSurvivors S A d := by
  classical
  intro d a i h
  rw [mem_cumSurvivors] at h ⊢
  set ν := ValueBand.monValue (genOf A) a with hνdef
  set x := genOf A i with hxdef
  have hνsum : ν ∈ sumExact A d := monValue_mem_sumExact_gen A a
  refine ⟨sumExact_subset_sumLe hνsum, ?_⟩
  intro hbad
  apply h.2
  have := cumBad_succ_of_mem hA hAge (genOf_mem A i) hbad
  simpa [hνdef, hxdef, Nat.add_comm] using this

/-- Integer Macaulay for the general-profile quotient Hilbert functions. -/
theorem integerMacaulay_ordinarySurvivors (S : NS) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∈ S) :
    MacaulayReal.IntegerMacaulay (fun d => (ordinarySurvivors S A d).card) := by
  classical
  refine integerMacaulay_of_good_values (genOf A) (fun d => ordinarySurvivors S A d)
    (H1_hsurj S A) (H1_hclosed S A hA) ?_
  rw [ordinarySurvivors_zero]
  simp

/-- Integer Macaulay for `H1Card S A`. -/
theorem integerMacaulay_H1Card (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) :
    MacaulayReal.IntegerMacaulay (H1Card S A) :=
  integerMacaulay_ordinarySurvivors S A hA

theorem integerMacaulay_goodH1' (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    MacaulayReal.IntegerMacaulay (fun d => (goodH1' S A d).card) := by
  classical
  refine integerMacaulay_of_good_values (genOf A) (fun d => goodH1' S A d)
    (H1'_hsurj S A) (H1'_hclosed S A hA) ?_
  unfold goodH1'
  rw [ordinarySurvivors_zero]
  simp [highTwoMultiple]

/-- Integer Macaulay for `H1'Card S A`. -/
theorem integerMacaulay_H1'Card (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    MacaulayReal.IntegerMacaulay (H1'Card S A) := by
  have h := integerMacaulay_goodH1' S A hA hAge
  refine ⟨?_, ?_⟩
  · simpa [H1'Card_eq_goodH1' S A 0] using h.h0
  · intro i hi
    have := h.macaulay i hi
    simpa [H1'Card_eq_goodH1' S A i, H1'Card_eq_goodH1' S A (i + 1)] using this

theorem integerMacaulay_H2Card (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    MacaulayReal.IntegerMacaulay (fun d => (cumSurvivors S A d).card) := by
  classical
  refine integerMacaulay_of_good_values (genOf A) (fun d => cumSurvivors S A d)
    (H2_hsurj S A) (H2_hclosed S A hA hAge) ?_
  simp [cumSurvivors_zero]


/-- Condensed Macaulay package for `H1Card S A`. -/
theorem condensed_package_H1Card (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) :
    GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (H1Card S A r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (H1Card S A r : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_H1Card S A hA)

/-- Condensed Macaulay package for `H1'Card S A`. -/
theorem condensed_package_H1'Card (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (H1'Card S A r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (H1'Card S A r : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_H1'Card S A hA hAge)

/-- Condensed Macaulay package for `H2Card S A`. -/
theorem condensed_package_H2Card (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (H2Card S A r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (H2Card S A r : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_H2Card S A hA hAge)

end GeneralQ4


namespace Q5Bands

open Section5
open Q4Bands

/-- Integer Macaulay for the depth-five band Hilbert functions
`r ↦ |bandSurvivors S w r|`. -/
theorem integerMacaulay_bandSurvivors (S : NS) (hq : S.q = 5) (w : ℕ) (hw : 1 ≤ w) :
    MacaulayReal.IntegerMacaulay (fun r => (Depth5Bands.bandSurvivors S w r).card) := by
  classical
  refine integerMacaulay_of_good_values (genX1 S) (fun r => Depth5Bands.bandSurvivors S w r)
    (fun d ν hν => bandSurvivors_hsurj S w d ν hν)
    (fun d a i h => bandSurvivors_hclosed S hq w hw d a i h) ?_
  rw [Depth5Bands.bandSurvivors_zero]
  simp

/-- Condensed Macaulay package for the depth-five band Hilbert functions. -/
theorem condensed_package_bandSurvivors (S : NS) (hq : S.q = 5) (w : ℕ) (hw : 1 ≤ w) :
    GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => ((Depth5Bands.bandSurvivors S w r).card : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => ((Depth5Bands.bandSurvivors S w r).card : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_bandSurvivors S hq w hw)

end Q5Bands

end NumericalSemigroup

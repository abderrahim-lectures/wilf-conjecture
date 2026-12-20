import NumericalSemigroup.MonomialQuotient
import NumericalSemigroup.ValueBand
import NumericalSemigroup.LowDegreeBounds
import NumericalSemigroup.NSBridge
import NumericalSemigroup.ConcentratedIdentities

/-!
# Depth-four Macaulay bands from the Apéry quotient algebras

We evaluate the abstract graded band inequality `ValueBand.band_of_good_values`
on the three quotient algebras of the paper (Section 4--5):

* `R / J_Ap` with Hilbert function `(1, |X1|, α2+u, v+w, z)`;
* `R / J_0` with Hilbert function `(1, |X1|, α2, v, z)`;
* the cumulative quotient `R / I` with Hilbert function
  `(1, |X1|, α2, v-ov3, z-ov4, 0, ...)`.

The "good values" are the survivor values of `Section5`, and the generator list
enumerates `X1`.  This discharges the six low-degree band hypotheses of
`LowDegreeBounds`, hence `MacaulayBoundsFor S` and Theorem C.
-/

namespace NumericalSemigroup
namespace Q4Bands

open scoped BigOperators
open Section5
open HilbertBand
open ValueBand

noncomputable section

variable (S : NS)

/-- Enumeration of the first-level Apéry set `X_1` by `Fin |X_1|`. -/
noncomputable def genX1 : Fin (S.Xlevel 1).card → ℕ :=
  fun i => ((S.Xlevel 1).equivFin.symm i).1

lemma genX1_mem (i : Fin (S.Xlevel 1).card) : genX1 S i ∈ S.Xlevel 1 := by
  simp [genX1]

lemma genX1_surj {x : ℕ} (hx : x ∈ S.Xlevel 1) : ∃ i, genX1 S i = x := by
  classical
  refine ⟨(S.Xlevel 1).equivFin ⟨x, hx⟩, ?_⟩
  simp [genX1]

/-- Every degree-`d` monomial in `X_1` evaluates into the exact sumset. -/
lemma monValue_mem_sumExact {d : ℕ}
    (a : MonD (S.Xlevel 1).card d) :
    ValueBand.monValue (genX1 S) a ∈ sumExact (S.Xlevel 1) d := by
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
      have hval : ValueBand.monValue (genX1 S) a = 0 := by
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
      let b : MonD (S.Xlevel 1).card d :=
        ⟨LocalLYM.decAt a.1 i, by
          have h := LocalLYM.deg_decAt (a := a.1) (i := i) hi
          have ha := a.2
          unfold LocalLYM.deg at ha h ⊢
          omega⟩
      have ha_eq : a = addUnit i b := by
        apply MonD.ext
        funext j
        by_cases hji : j = i
        · subst hji
          simp [b, addUnit, LocalLYM.decAt, Function.update]
          omega
        · simp [b, addUnit, LocalLYM.decAt, Function.update, hji]
      rw [ha_eq, monValue_addUnit]
      exact sumExact_add_mem (ih b) (mem_sumExact_one.mpr (genX1_mem S i))

/-- Every exact sum of `d` elements of `X_1` is the value of a degree-`d`
monomial in the generators. -/
lemma exists_monValue_of_mem_sumExact {d ν : ℕ}
    (hν : ν ∈ sumExact (S.Xlevel 1) d) :
    ∃ a : MonD (S.Xlevel 1).card d,
      ValueBand.monValue (genX1 S) a = ν := by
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
      obtain ⟨i, hi⟩ := genX1_surj S ha
      refine ⟨addUnit i b, ?_⟩
      rw [monValue_addUnit, hb, hi]

/-- Good values for `R/J_Ap`. -/
noncomputable def goodJAp : ℕ → Finset ℕ :=
  fun j => exactSurvivors (firstLevelPrims S) (apBad S) j

/-- Good values for `R/J_0`. -/
noncomputable def goodJ0 : ℕ → Finset ℕ :=
  fun j => exactSurvivors (firstLevelPrims S) (zeroBad S (firstLevelPrims S)) j

/-- Good values for the cumulative quotient `R/I`. -/
noncomputable def goodCum : ℕ → Finset ℕ :=
  fun j => cumSurvivors S (firstLevelPrims S) j

lemma goodJAp_subset_sumExact {d ν : ℕ} (hν : ν ∈ goodJAp S d) :
    ν ∈ sumExact (S.Xlevel 1) d :=
  (mem_apSurvivors_iff.mp hν).1

lemma goodJ0_subset_sumExact {d ν : ℕ} (hν : ν ∈ goodJ0 S d) :
    ν ∈ sumExact (S.Xlevel 1) d :=
  (mem_zeroSurvivors_iff.mp hν).1

lemma goodCum_subset_sumExact (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) {d ν : ℕ} (hν : ν ∈ goodCum S d) :
    ν ∈ sumExact (S.Xlevel 1) d := by
  classical
  match d with
  | 0 =>
      rw [goodCum, cumSurvivors_zero] at hν
      have h0 : ν = 0 := Finset.mem_singleton.mp hν
      subst h0
      exact mem_sumExact_zero.mpr rfl
  | 1 =>
      rw [goodCum, cumSurvivors_one_eq_Xlevel_one] at hν
      exact mem_sumExact_one.mpr hν
  | 2 =>
      rw [goodCum, cumSurvivors_two_eq_Xlevel_two hq hconc] at hν
      exact (Xlevel_inclusion hq hconc).1 ν hν
  | 3 =>
      rw [goodCum, cumSurvivors_three_eq hq hconc] at hν
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hν
      exact hν.1.2
  | 4 =>
      rw [goodCum, cumSurvivors_four_eq hq hconc] at hν
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hν
      exact hν.1.2
  | j + 5 =>
      rw [goodCum, cumSurvivors_ge_five_empty hq hconc (by omega : 5 ≤ j + 5)] at hν
      simp at hν

lemma goodJAp_hsurj (d ν : ℕ) (hν : ν ∈ goodJAp S d) :
    ∃ a : MonD (S.Xlevel 1).card d,
      ValueBand.monValue (genX1 S) a = ν :=
  exists_monValue_of_mem_sumExact S (goodJAp_subset_sumExact S hν)

lemma goodJ0_hsurj (d ν : ℕ) (hν : ν ∈ goodJ0 S d) :
    ∃ a : MonD (S.Xlevel 1).card d,
      ValueBand.monValue (genX1 S) a = ν :=
  exists_monValue_of_mem_sumExact S (goodJ0_subset_sumExact S hν)

lemma goodCum_hsurj (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S)
    (d ν : ℕ) (hν : ν ∈ goodCum S d) :
    ∃ a : MonD (S.Xlevel 1).card d,
      ValueBand.monValue (genX1 S) a = ν :=
  exists_monValue_of_mem_sumExact S (goodCum_subset_sumExact S hq hconc hν)

/-- An element of `X_1` is at least `m` and belongs to `S`. -/
lemma genX1_ge_mult (i : Fin (S.Xlevel 1).card) : S.mult ≤ genX1 S i :=
  Xlevel_ge_mult (by norm_num) (genX1_mem S i)

lemma genX1_mem_S (i : Fin (S.Xlevel 1).card) : genX1 S i ∈ S :=
  Xlevel_mem_S (genX1_mem S i)

/-- If `ν + x` is Apéry and `ν` is a sum of elements of `X_1`, then `ν` is Apéry. -/
lemma apery_of_add_genX1 {ν : ℕ} (hνS : ν ∈ S) (i : Fin (S.Xlevel 1).card)
    (hAp : S.IsApery (ν + genX1 S i)) : S.IsApery ν := by
  refine ⟨hνS, ?_⟩
  by_cases hlt : ν < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    rcases hAp.2 with hlt' | hnot
    · have := genX1_ge_mult S i
      omega
    · apply hnot
      have hmem : (ν - S.mult) + genX1 S i ∈ S :=
        S.add_mem hsub (genX1_mem_S S i)
      have heq : ν + genX1 S i - S.mult = (ν - S.mult) + genX1 S i := by omega
      rwa [heq]

lemma goodJAp_hclosed (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S)
    (d : ℕ) (a : MonD (S.Xlevel 1).card d) (i : Fin (S.Xlevel 1).card)
    (h : ValueBand.monValue (genX1 S) a + genX1 S i ∈ goodJAp S (d + 1)) :
    ValueBand.monValue (genX1 S) a ∈ goodJAp S d := by
  rw [goodJAp, mem_apSurvivors_iff] at h ⊢
  have hνX : ValueBand.monValue (genX1 S) a ∈ sumExact (S.Xlevel 1) d :=
    monValue_mem_sumExact S a
  refine ⟨hνX, ?_⟩
  have hνS : ValueBand.monValue (genX1 S) a ∈ S :=
    sumExact_subset_of_subset (fun x hx => Xlevel_mem_S hx) hνX
  exact apery_of_add_genX1 S hνS i h.2

lemma goodJ0_hclosed (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S)
    (d : ℕ) (a : MonD (S.Xlevel 1).card d) (i : Fin (S.Xlevel 1).card)
    (h : ValueBand.monValue (genX1 S) a + genX1 S i ∈ goodJ0 S (d + 1)) :
    ValueBand.monValue (genX1 S) a ∈ goodJ0 S d := by
  rw [goodJ0, mem_zeroSurvivors_iff] at h ⊢
  rcases h with ⟨hX, hAp, hnothi⟩
  have hνX : ValueBand.monValue (genX1 S) a ∈ sumExact (S.Xlevel 1) d :=
    monValue_mem_sumExact S a
  have hνS : ValueBand.monValue (genX1 S) a ∈ S :=
    sumExact_subset_of_subset (fun x hx => Xlevel_mem_S hx) hνX
  refine ⟨hνX, apery_of_add_genX1 S hνS i hAp, ?_⟩
  intro hi
  rcases hi with ⟨hd, hsumA, hcut⟩
  apply hnothi
  refine ⟨by omega, ?_, ?_⟩
  · exact sumExact_add_mem hsumA (mem_sumExact_one.mpr
      (X1_subset_firstLevelPrims S (genX1_mem S i)))
  · have hge := genX1_ge_mult S i
    rw [Nat.add_mul]
    omega

lemma goodCum_hclosed (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S)
    (d : ℕ) (a : MonD (S.Xlevel 1).card d) (i : Fin (S.Xlevel 1).card)
    (h : ValueBand.monValue (genX1 S) a + genX1 S i ∈ goodCum S (d + 1)) :
    ValueBand.monValue (genX1 S) a ∈ goodCum S d := by
  classical
  rw [goodCum, mem_cumSurvivors] at h ⊢
  rcases h with ⟨hLe, hnotbad⟩
  have hνX : ValueBand.monValue (genX1 S) a ∈ sumExact (S.Xlevel 1) d :=
    monValue_mem_sumExact S a
  have hνLe : ValueBand.monValue (genX1 S) a ∈ sumLe (firstLevelPrims S) d :=
    sumExact_subset_sumLe (sumExact_mono_subset (X1_subset_firstLevelPrims S) hνX)
  refine ⟨hνLe, ?_⟩
  intro hbad
  apply hnotbad
  have hxX : genX1 S i ∈ firstLevelPrims S :=
    X1_subset_firstLevelPrims S (genX1_mem S i)
  have hxS : genX1 S i ∈ S := genX1_mem_S S i
  have hxge : S.mult ≤ genX1 S i := genX1_ge_mult S i
  rcases hbad with ⟨hd, hsumLe⟩ | ⟨hm, hsub⟩ | ⟨hd, hex, hcut⟩
  · left
    refine ⟨by omega, ?_⟩
    rw [mem_sumLe] at hsumLe ⊢
    rcases hsumLe with ⟨r, hr, hrx⟩
    exact ⟨r + 1, by omega, by
      have := sumExact_add_mem hrx (mem_sumExact_one.mpr hxX)
      simpa [Nat.add_comm] using this⟩
  · right; left
    refine ⟨by omega, ?_⟩
    have heq : ValueBand.monValue (genX1 S) a + genX1 S i - S.mult =
        (ValueBand.monValue (genX1 S) a - S.mult) + genX1 S i := by omega
    rw [heq]
    exact S.add_mem hsub hxS
  · right; right
    refine ⟨by omega, ?_, ?_⟩
    · exact sumExact_add_mem hex (mem_sumExact_one.mpr hxX)
    · rw [Nat.add_mul]
      omega

/-- The six low-degree band inequalities for the three depth-four quotients. -/
theorem q4_bands (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S) :
    (2 * (S.alpha 2 + u S) ≤ S.Pleft.card * (S.Pleft.card - 1)) ∧
    (3 * (v S + w S) ≤ (S.Pleft.card + 1) * (S.alpha 2 + u S)) ∧
    (3 * v S ≤ (S.Pleft.card + 1) * S.alpha 2) ∧
    (4 * z S ≤ (S.Pleft.card + 2) * v S) ∧
    (3 * (v S - ov3 S) ≤ (S.Pleft.card + 1) * S.alpha 2) ∧
    (4 * (z S - ov4 S) ≤ (S.Pleft.card + 2) * (v S - ov3 S)) := by
  let s := (S.Xlevel 1).card
  have hcard : S.Pleft.card = s + 1 := by
    have hm : S.mult ∉ S.Xlevel 1 := by
      intro hm
      exact Section5.not_isApery_mult S (Xlevel_isApery hm)
    have hP := congrArg Finset.card hconc
    rw [firstLevelPrims, Finset.card_insert_of_notMem hm] at hP
    omega
  have hJAp2 := ValueBand.band_of_good_values (K := ℚ) (genX1 S) (goodJAp S)
    (goodJAp_hsurj S) (goodJAp_hclosed S hq hconc) (d := 2) (by omega)
  have hJAp3 := ValueBand.band_of_good_values (K := ℚ) (genX1 S) (goodJAp S)
    (goodJAp_hsurj S) (goodJAp_hclosed S hq hconc) (d := 3) (by omega)
  have hJ0_3 := ValueBand.band_of_good_values (K := ℚ) (genX1 S) (goodJ0 S)
    (goodJ0_hsurj S) (goodJ0_hclosed S hq hconc) (d := 3) (by omega)
  have hJ0_4 := ValueBand.band_of_good_values (K := ℚ) (genX1 S) (goodJ0 S)
    (goodJ0_hsurj S) (goodJ0_hclosed S hq hconc) (d := 4) (by omega)
  have hCum3 := ValueBand.band_of_good_values (K := ℚ) (genX1 S) (goodCum S)
    (goodCum_hsurj S hq hconc) (goodCum_hclosed S hq hconc) (d := 3) (by omega)
  have hCum4 := ValueBand.band_of_good_values (K := ℚ) (genX1 S) (goodCum S)
    (goodCum_hsurj S hq hconc) (goodCum_hclosed S hq hconc) (d := 4) (by omega)
  have hJApH := jApQuotientHilbert_formula hq hconc
  have hJ0H := j0QuotientHilbert_formula hq hconc
  have hCumH := hilbert_cumulative_formula hq hconc
  have h1 : (goodJAp S 1).card = s := by
    rw [goodJAp, exactSurvivors_ap_one]
  have h2 : (goodJAp S 2).card = S.alpha 2 + u S := by
    change jApQuotientHilbert S 2 = _
    exact hJApH.2.2.1
  have h3 : (goodJAp S 3).card = v S + w S := by
    change jApQuotientHilbert S 3 = _
    exact hJApH.2.2.2.1
  have hj0_2 : (goodJ0 S 2).card = S.alpha 2 := by
    change j0QuotientHilbert S 2 = _
    exact hJ0H.2.2.1
  have hj0_3 : (goodJ0 S 3).card = v S := by
    change j0QuotientHilbert S 3 = _
    exact hJ0H.2.2.2.1
  have hj0_4 : (goodJ0 S 4).card = z S := by
    change j0QuotientHilbert S 4 = _
    exact hJ0H.2.2.2.2.1
  have hc2 : (goodCum S 2).card = S.alpha 2 := by
    rw [goodCum]
    exact hCumH.2.2.1
  have hc3 : (goodCum S 3).card = v S - ov3 S := by
    rw [goodCum]
    exact hCumH.2.2.2.1
  have hc4 : (goodCum S 4).card = z S - ov4 S := by
    rw [goodCum]
    exact hCumH.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, h1] at hJAp2
    have hs : s + 2 - 1 = s + 1 := by omega
    rw [hs] at hJAp2
    rw [hcard]
    have hsub : s + 1 - 1 = s := by omega
    rw [hsub]
    exact hJAp2
  · rw [h3, h2] at hJAp3
    have hs : s + 3 - 1 = s + 2 := by omega
    rw [hs] at hJAp3
    rw [hcard]
    exact hJAp3
  · rw [hj0_3, hj0_2] at hJ0_3
    have hs : s + 3 - 1 = s + 2 := by omega
    rw [hs] at hJ0_3
    rw [hcard]
    exact hJ0_3
  · rw [hj0_4, hj0_3] at hJ0_4
    have hs : s + 4 - 1 = s + 3 := by omega
    rw [hs] at hJ0_4
    rw [hcard]
    exact hJ0_4
  · rw [hc3, hc2] at hCum3
    have hs : s + 3 - 1 = s + 2 := by omega
    rw [hs] at hCum3
    rw [hcard]
    exact hCum3
  · rw [hc4, hc3] at hCum4
    have hs : s + 4 - 1 = s + 3 := by omega
    rw [hs] at hCum4
    rw [hcard]
    exact hCum4

/-- The paper's `MacaulayBoundsFor S` for a concentrated depth-four profile,
now unconditional. -/
theorem macaulayBoundsFor_concentrated (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    MacaulayBoundsFor S := by
  have hb := q4_bands S hq hconc
  exact macaulayBoundsFor_of_lowDegreeBands (S := S) hk hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2

/-- Unconditional Theorem C (the paper's inequality `eq:T`) for a concentrated
depth-four profile with `k ≥ 4`. -/
theorem theorem_C_concentrated_unconditional (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (R S.Pleft.card : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) :=
  Section5.theorem_C_concentrated hq hconc
    (macaulayBoundsFor_concentrated S hq hconc hk)

/-- Unconditional `W0 - ρ ≥ -C(k,3)` form of Theorem C on the project `NS`
base. -/
theorem theorem_C_W0_sub_rho_NSS (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    -((S.Pleft.card).choose 3 : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  let T : AddSubmonoid ℕ := S.toAddSubmonoid
  have hT : T.IsNumericalSemigroup := S.isNumericalSemigroup_toAddSubmonoid
  have hqT : TauCetiPath.q T = 4 := by
    rw [NS.q_toAddSubmonoid, hq]
  have hconcT : TauCetiPath.IsConcentrated T := by
    unfold TauCetiPath.IsConcentrated
    rw [NS.Pleft_toAddSubmonoid, NS.mult_toAddSubmonoid, NS.Xlevel_toAddSubmonoid]
    exact hconc
  have hk' : 4 ≤ TauCetiPath.nLeft T := by
    simpa [T, TauCetiPath.nLeft, NS.Pleft_toAddSubmonoid] using hk
  have hM : 4 * (TauCetiPath.alpha T 4 : ℤ) ≤
      (TauCetiPath.concentratedR (TauCetiPath.nLeft T) : ℤ) +
        (2 * (TauCetiPath.nLeft T : ℤ) - 4) * (TauCetiPath.alpha T 2 : ℤ) +
        ((TauCetiPath.nLeft T : ℤ) - 4) * (TauCetiPath.alpha T 3 : ℤ) := by
    have h := theorem_C_concentrated_unconditional S hq hconc hk
    simpa [T, TauCetiPath.nLeft, TauCetiPath.concentratedR, Section5.R,
      NS.Pleft_toAddSubmonoid, NS.alpha_toAddSubmonoid] using h
  have h := TauCetiPath.q4_theorem_C_of_macaulay T hT hqT hconcT hk' hM
  rw [TauCetiPath.nLeft, NS.Pleft_toAddSubmonoid,
    NS.W0_toAddSubmonoid, NS.rho_toAddSubmonoid] at h
  exact h

/-- The same statement on the axioms-first TauCeti base `AddSubmonoid ℕ`. -/
theorem theorem_C_W0_sub_rho_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 4) (hconc : TauCetiPath.IsConcentrated S)
    (hk : 4 ≤ TauCetiPath.nLeft S) :
    -((TauCetiPath.nLeft S).choose 3 : ℤ) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have hproper : S ≠ ⊤ := by
    intro htop
    have hqtop : TauCetiPath.q (⊤ : AddSubmonoid ℕ) = 0 := by
      simp [TauCetiPath.q, TauCetiPath.conductor, TauCetiPath.mult,
        AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalMultiplicity_top]
    rw [htop, hqtop] at hq
    exact absurd hq (by norm_num)
  let S' := TauCetiPath.toNS S hS hproper
  have hq' : S'.q = 4 := by
    rw [show S'.q = TauCetiPath.q S from TauCetiPath.q_toNS S hS hproper]
    exact hq
  have hconc' : S'.Pleft = Section5.firstLevelPrims S' :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hk' : 4 ≤ S'.Pleft.card := by
    rw [TauCetiPath.Pleft_toNS S hS hproper]
    simpa [TauCetiPath.nLeft] using hk
  have h := theorem_C_W0_sub_rho_NSS S' hq' hconc' hk'
  have hcard : S'.Pleft.card = TauCetiPath.nLeft S := by
    rw [TauCetiPath.Pleft_toNS S hS hproper]
    rfl
  rw [hcard] at h
  have hW0 : S'.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  have hrho : S'.rho = TauCetiPath.rho S := TauCetiPath.rho_toNS S hS hproper
  simpa [hW0, hrho] using h

end

end Q4Bands
end NumericalSemigroup

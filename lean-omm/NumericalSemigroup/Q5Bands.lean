import NumericalSemigroup.Q4Bands
import NumericalSemigroup.Depth5Bands
import NumericalSemigroup.Depth5TauCeti

/-!
# Depth-five bands from the band quotient survivor sets

We evaluate `ValueBand.band_of_good_values` on the band survivor families
`Depth5Bands.bandSurvivors S w r`, whose generating values are enumerated by
`Q4Bands.genX1 S`.  This discharges `Depth5Bands.BandMacaulayFor S` for every
numerical semigroup of depth five (no concentration needed), and hence proves
the concentrated depth-five theorem of Section 10 unconditionally.
-/

namespace NumericalSemigroup
namespace Q5Bands

open scoped BigOperators
open Section5
open HilbertBand
open ValueBand
open Q4Bands

noncomputable section

variable (S : NS)

/-- Every band survivor value is attained by a degree-`r` monomial in `X_1`. -/
lemma bandSurvivors_hsurj (w r ν : ℕ)
    (hν : ν ∈ Depth5Bands.bandSurvivors S w r) :
    ∃ a : MonD (S.Xlevel 1).card r,
      ValueBand.monValue (genX1 S) a = ν := by
  classical
  by_cases hr : r = 0
  · subst hr
    rw [Depth5Bands.bandSurvivors_zero] at hν
    have h0 : ν = 0 := Finset.mem_singleton.mp hν
    subst h0
    refine ⟨⟨fun _ => 0, by simp [LocalLYM.deg]⟩, ?_⟩
    simp [ValueBand.monValue]
  · have hr1 : 1 ≤ r := by omega
    have hX := (Depth5Bands.survivor_exact_X1 (S := S) (w := w) (r := r)
      (x := ν) hr1 hν).1
    exact exists_monValue_of_mem_sumExact S hX

/-- Band survivor values are closed under subtracting a generator on attainable
values. -/
lemma bandSurvivors_hclosed (hq : S.q = 5) (w : ℕ) (hw : 1 ≤ w) :
    ∀ d (a : MonD (S.Xlevel 1).card d) (i : Fin (S.Xlevel 1).card),
      ValueBand.monValue (genX1 S) a + genX1 S i ∈
        Depth5Bands.bandSurvivors S w (d + 1) →
      ValueBand.monValue (genX1 S) a ∈ Depth5Bands.bandSurvivors S w d := by
  classical
  intro d a i h
  let ν := ValueBand.monValue (genX1 S) a
  let x := genX1 S i
  have hxX : x ∈ S.Xlevel 1 := genX1_mem S i
  have hxS : x ∈ S := Xlevel_mem_S hxX
  have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hxX
  have hνXexact : ν ∈ sumExact (S.Xlevel 1) d := monValue_mem_sumExact S a
  by_cases hd0 : d = 0
  · subst hd0
    have hν0 : ν = 0 := mem_sumExact_zero.mp hνXexact
    rw [show ValueBand.monValue (genX1 S) a = ν from rfl, hν0]
    rw [Depth5Bands.bandSurvivors_zero]
    simp
  have hd1 : 1 ≤ d := by omega
  -- The value `ν + x` lies in a stratum `stratum S j (d+1)`.
  obtain ⟨j, hjIcc, hxstratum⟩ :=
    Depth5Bands.survivor_mem_stratum (S := S) hq (w := w) (r := d + 1) (x := ν + x)
      (by omega) hw (by simpa [ν, x] using h)
  have hxlevel : ν + x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j
      (Depth5Bands.mem_stratum.mp hxstratum).1
  have hxAp : S.IsApery (ν + x) := Xlevel_isApery hxlevel
  have hlevel : S.inLevel j (ν + x) := ((S.mem_Xlevel).1 hxlevel).2
  have hνS : ν ∈ S := sumExact_subset_of_subset
    (fun a ha => Xlevel_mem_S ha) hνXexact
  have hApν : S.IsApery ν := by
    refine ⟨hνS, ?_⟩
    by_cases hlt : ν < S.mult
    · exact Or.inl hlt
    · right
      intro hsub
      rcases hxAp.2 with hlt' | hnot
      · omega
      · apply hnot
        have heq : ν + x - S.mult = (ν - S.mult) + x := by omega
        rw [heq]
        exact S.add_mem hsub hxS
  obtain ⟨j', hj'q, hlevel'⟩ := Depth5Bands.exists_level_of_apery (S := S) ((S.mem_apery).mpr hApν)
  have hj'5 : j' ≤ 5 := by omega
  have hνXlevel : ν ∈ S.Xlevel j' := (S.mem_Xlevel).2 ⟨(S.mem_apery).mpr hApν, hlevel'⟩
  have hdj' : d ≤ j' := by
    by_contra hlt
    have hle : j' + 1 ≤ d := by omega
    have hge : d * S.mult ≤ ν :=
      sumExact_ge (fun a ha => Xlevel_ge_mult (by norm_num) ha) hνXexact
    have hmul : (j' + 1) * S.mult ≤ d * S.mult := Nat.mul_le_mul_right _ hle
    have hup := hlevel'.2
    omega
  have hj'j : j' ≤ j - 1 := by
    by_contra hnot
    have hjle : j ≤ j' := by omega
    have hmul : j * S.mult ≤ j' * S.mult := Nat.mul_le_mul_right _ hjle
    have hlow := hlevel'.1
    have hup := hlevel.2
    have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
    omega
  have hjIcc' : j' ∈ Finset.Icc d (min 5 (d + w - 1)) := by
    rw [Finset.mem_Icc]
    refine ⟨hdj', le_min hj'5 ?_⟩
    have hjle : j ≤ d + w := by
      have := (Finset.mem_Icc.mp hjIcc).2
      have := this.trans (min_le_right 5 (d + 1 + w - 1))
      omega
    omega
  have hνstratum : ν ∈ Depth5Bands.stratum S j' d := by
    rw [Depth5Bands.mem_stratum]
    refine ⟨?_, hνXexact, ?_⟩
    · by_cases hj5 : j' = 5
      · subst hj5
        rw [← hq, Depth5Bands.mem_aperyLevel_q]
        apply Finset.mem_filter.mpr
        refine ⟨by simpa [hq] using hνXlevel, ?_⟩
        intro hprim
        have hd2 : 2 ≤ d := by
          by_contra hdlt
          have hd1' : d = 1 := by omega
          subst hd1'
          have hx1 : ν ∈ S.Xlevel 1 := mem_sumExact_one.mp hνXexact
          have hlevel5 : S.inLevel 5 ν := by simpa [hq] using hlevel'
          have hlevel1 : S.inLevel 1 ν := ((S.mem_Xlevel).1 hx1).2
          have heq := inLevel_unique hlevel5 hlevel1
          omega
        exact Depth5Bands.not_isPrimitive_of_sumExact
          (fun a ha => Xlevel_pos (by norm_num) ha)
          (fun a ha => Xlevel_mem_S ha) hd2 hνXexact
          ((S.mem_primitives).1 hprim)
      · have hne : j' ≠ S.q := by rw [hq]; exact hj5
        rw [Depth5Bands.aperyLevel, ite_eq_right hne]
        exact hνXlevel
    · by_cases hd0' : d = 0
      · exact Or.inl hd0'
      · right
        intro hs
        have hnotshort : ν + x ∉ sumLe (firstLevelPrims S) d := by
          rcases (Depth5Bands.mem_stratum.mp hxstratum).2.2 with h0 | hs'
          · omega
          · exact hs'
        apply hnotshort
        rw [mem_sumLe] at hs ⊢
        rcases hs with ⟨t, htd, hνt⟩
        refine ⟨t + 1, by omega, ?_⟩
        exact sumExact_add_mem hνt
          (mem_sumExact_one.mpr (X1_subset_firstLevelPrims S hxX))
  exact Depth5Bands.mem_bandSurvivors_of_stratum hq hd1 hw hjIcc' hνstratum

/-- The band Macaulay inequality `BandMacaulayFor S` holds unconditionally
whenever `q(S)=5`. -/
theorem bandMacaulayFor_all (hq : S.q = 5) : Depth5Bands.BandMacaulayFor S := by
  refine ⟨fun {w r} hw hr => ?_⟩
  have h := ValueBand.band_of_good_values (K := ℚ) (genX1 S)
    (fun r => Depth5Bands.bandSurvivors S w r)
    (fun d ν hν => bandSurvivors_hsurj S w d ν hν)
    (fun d a i h => bandSurvivors_hclosed S hq w hw d a i h)
    (d := r) (by omega)
  exact h

/-- The concentrated depth-five theorem on the project `NS` base. -/
theorem depth5_concentrated_NS (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  let T : AddSubmonoid ℕ := S.toAddSubmonoid
  have hT : T.IsNumericalSemigroup := S.isNumericalSemigroup_toAddSubmonoid
  have hqT : TauCetiPath.q T = 5 := by
    rw [NS.q_toAddSubmonoid, hq]
  have hconcT : TauCetiPath.IsConcentrated T := by
    unfold TauCetiPath.IsConcentrated
    rw [NS.Pleft_toAddSubmonoid, NS.mult_toAddSubmonoid, NS.Xlevel_toAddSubmonoid]
    exact hconc
  have hproperT : T ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q T (by omega)
  have hM : Depth5Bands.BandMacaulayFor (TauCetiPath.toNS T hT hproperT) := by
    apply bandMacaulayFor_all
    rw [TauCetiPath.q_toNS T hT hproperT, hqT]
  have h := Depth5TauCeti.concentrated T hT hqT hconcT ⟨hproperT, hM⟩
  have hcard : TauCetiPath.nLeft T = S.Pleft.card := by
    rw [TauCetiPath.nLeft, NS.Pleft_toAddSubmonoid]
  have hW0 : TauCetiPath.W0 T = S.W0 := by
    simpa [T] using NS.W0_toAddSubmonoid S
  have hrho : TauCetiPath.rho T = S.rho := by
    simpa [T] using NS.rho_toAddSubmonoid S
  simpa [hcard, hW0, hrho] using h

/-- Literal Section 10 concentrated depth-five statement on the axioms-first
TauCeti base `AddSubmonoid ℕ`, with no remaining hypotheses. -/
theorem depth5_concentrated_statement_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    TauCetiPath.Depth5ConcentratedStatement S := by
  intro hq hzero
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  have hconc : TauCetiPath.IsConcentrated S :=
    Depth5TauCeti.isConcentrated_of_zeroHigherProfile S hS hq hzero
  have hM : Depth5Bands.BandMacaulayFor (TauCetiPath.toNS S hS hproper) := by
    apply bandMacaulayFor_all
    rw [TauCetiPath.q_toNS S hS hproper, hq]
  exact Depth5TauCeti.concentrated S hS hq hconc ⟨hproper, hM⟩

end

end Q5Bands
end NumericalSemigroup

import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.RealEnvelope
import NumericalSemigroup.Depth5GenP1One
import NumericalSemigroup.KeyLemmaRangeWitness
import NumericalSemigroup.PhiCompatibility
import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.FinalConditional

/-!
# TauCeti base transport layer

This file supplies the missing transport of the NS-base developments to the
axioms-first `AddSubmonoid ℕ` / TauCeti `IsNumericalSemigroup` base, and
TauCeti-native versions of the band functions and of the headline theorems
that were previously stated only on `NumericalSemigroup.NS`.

Everything here is proved from the existing compiled top-level import
`NumericalSemigroup`; no new axioms are introduced.
-/

open scoped BigOperators

set_option maxHeartbeats 800000

namespace NumericalSemigroup
namespace TauCetiTransport

open AddSubmonoid TauCetiPath Section5

/-! ## 1. Missing invariant-transport lemmas -/

lemma mult_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).mult = TauCetiPath.mult S := by
  simpa using (NS.mult_toAddSubmonoid (TauCetiPath.toNS S hS hproper)).symm

lemma conductor_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).conductor = TauCetiPath.conductor S := by
  simpa using (NS.conductor_toAddSubmonoid (TauCetiPath.toNS S hS hproper)).symm

lemma frob_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    ((TauCetiPath.toNS S hS hproper).frob : ℤ) = TauCetiPath.frob S := by
  simpa using (NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hproper)).symm

lemma genus_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).genus = S.numericalGenus := by
  classical
  have hfin : (S : Set ℕ)ᶜ.Finite := hS
  have hg : (TauCetiPath.toNS S hS hproper).gapsFinset = hfin.toFinset := by
    ext x
    rw [NS.mem_gapsFinset]
    change x ∉ (S : Set ℕ) ↔ x ∈ hfin.toFinset
    rw [Set.Finite.mem_toFinset]
    simp
  unfold NS.genus AddSubmonoid.numericalGenus AddSubmonoid.numericalGaps
  change (TauCetiPath.toNS S hS hproper).gapsFinset.card = (S : Set ℕ)ᶜ.ncard
  rw [hg, ← Set.ncard_eq_toFinset_card (s := (S : Set ℕ)ᶜ) hfin]

lemma embeddingDim_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).embeddingDim =
      (TauCetiPath.primitives S).card := by
  rw [NS.embeddingDim,
    ← NS.primitives_toAddSubmonoid (TauCetiPath.toNS S hS hproper),
    TauCetiPath.toAddSubmonoid_toNS]

lemma Plevel_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j : ℕ) :
    (TauCetiPath.toNS S hS hproper).Plevel j = TauCetiPath.Plevel S j := by
  simpa using (NS.Plevel_toAddSubmonoid (TauCetiPath.toNS S hS hproper) j).symm

lemma XqDec_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    TauCetiPath.XqDec S = (TauCetiPath.toNS S hS hproper).XqMinusP := by
  classical
  ext x
  unfold TauCetiPath.XqDec NS.XqMinusP
  simp only [Finset.mem_filter]
  rw [TauCetiPath.q_toNS, TauCetiPath.Xlevel_toNS]
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rw [NS.mem_primitives]
    intro hTm
    apply hp
    simpa [TauCetiPath.toAddSubmonoid_toNS] using
      (NS.isPrimitive_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper)).mpr hTm
  · rintro ⟨hx, hxnotprim⟩
    refine ⟨hx, ?_⟩
    intro hp
    apply hxnotprim
    rw [NS.mem_primitives]
    exact (NS.isPrimitive_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper)).mp
      (by simpa [TauCetiPath.toAddSubmonoid_toNS] using hp)

lemma nLeft_eq_Pleft_card (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    TauCetiPath.nLeft S = (TauCetiPath.toNS S hS hproper).Pleft.card := by
  rw [TauCetiPath.Pleft_toNS]
  rfl

/-! ## 2. TauCeti-native band functions -/

/-- First-level primitive set `{m} ∪ X₁` on the TauCeti base. -/
noncomputable def firstLevelPrimsTC (S : AddSubmonoid ℕ) : Finset ℕ :=
  insert (TauCetiPath.mult S) (TauCetiPath.Xlevel S 1)

/-- Apéry levels for band strata (`X_q \ P` on the top level). -/
noncomputable def aperyLevelTC (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ :=
  if j = TauCetiPath.q S then TauCetiPath.XqDec S else TauCetiPath.Xlevel S j

/-- Exact-length `r` Apéry stratum in level `j`, natively on `AddSubmonoid ℕ`. -/
noncomputable def stratumTC (S : AddSubmonoid ℕ) (j r : ℕ) : Finset ℕ := by
  classical
  exact (aperyLevelTC S j).filter (fun x =>
    x ∈ sumExact (TauCetiPath.Xlevel S 1) r ∧
    (r = 0 ∨ x ∉ sumLe (firstLevelPrimsTC S) (r - 1)))

/-- Exact-`r` stratum cardinality `β_{j,r}` on the TauCeti base. -/
noncomputable def betaTC (S : AddSubmonoid ℕ) (j r : ℕ) : ℕ :=
  (stratumTC S j r).card

/-- Total exact-`r` Apéry count `T_r` on the TauCeti base. -/
noncomputable def bandTTC (S : AddSubmonoid ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r (TauCetiPath.q S), betaTC S j r

/-- Band-`w` cumulative exact-`r` count `h_r^{(w)}` on the TauCeti base. -/
noncomputable def bandHTC (S : AddSubmonoid ℕ) (r w : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r (min (TauCetiPath.q S) (r + w - 1)), betaTC S j r

/-- Normalized band table `λ_{r,w} = h_r^{(w)} / B_r` on the TauCeti base. -/
noncomputable def bandLamTC (S : AddSubmonoid ℕ) (r w : ℕ) : ℝ :=
  (bandHTC S r w : ℝ) / RealEnvelope.BR (TauCetiPath.nLeft S) r

lemma firstLevelPrimsTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    firstLevelPrimsTC S =
      Section5.firstLevelPrims (TauCetiPath.toNS S hS hproper) := by
  simpa [firstLevelPrimsTC] using
    (TauCetiPath.firstLevelPrims_toNS S hS hproper).symm

lemma aperyLevelTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j : ℕ) :
    aperyLevelTC S j = Depth5Bands.aperyLevel (TauCetiPath.toNS S hS hproper) j := by
  unfold aperyLevelTC Depth5Bands.aperyLevel
  rw [TauCetiPath.q_toNS]
  by_cases hj : j = TauCetiPath.q S
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact XqDec_toNS S hS hproper
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact (TauCetiPath.Xlevel_toNS S hS hproper j).symm

lemma stratumTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j r : ℕ) :
    stratumTC S j r =
      Depth5Bands.stratum (TauCetiPath.toNS S hS hproper) j r := by
  classical
  unfold stratumTC Depth5Bands.stratum
  rw [aperyLevelTC_eq S hS hproper j, firstLevelPrimsTC_eq S hS hproper,
    ← TauCetiPath.Xlevel_toNS S hS hproper 1]

lemma betaTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j r : ℕ) :
    betaTC S j r = Depth5Bands.beta (TauCetiPath.toNS S hS hproper) j r := by
  unfold betaTC Depth5Bands.beta
  rw [stratumTC_eq S hS hproper j r]

lemma bandTTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (r : ℕ) :
    bandTTC S r = BandIdentity.bandT (TauCetiPath.toNS S hS hproper) r := by
  unfold bandTTC BandIdentity.bandT
  rw [TauCetiPath.q_toNS]
  apply Finset.sum_congr rfl
  intro j _
  exact betaTC_eq S hS hproper j r

lemma bandHTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (r w : ℕ) :
    bandHTC S r w = BandIdentity.bandH (TauCetiPath.toNS S hS hproper) r w := by
  unfold bandHTC BandIdentity.bandH
  rw [TauCetiPath.q_toNS]
  apply Finset.sum_congr rfl
  intro j _
  exact betaTC_eq S hS hproper j r

lemma bandLamTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (r w : ℕ) :
    bandLamTC S r w = RealEnvelope.bandLam (TauCetiPath.toNS S hS hproper) r w := by
  unfold bandLamTC RealEnvelope.bandLam
  rw [bandHTC_eq S hS hproper r w, TauCetiPath.Pleft_toNS]
  rfl

/-! ## 3. TauCeti transport of the exact band identity and the real envelope -/

/-- **Exact band identity** on the TauCeti base. -/
theorem concentrated_W0_sub_rho_band_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ TauCetiPath.q S)
    (hconc : TauCetiPath.IsConcentrated S) :
    TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) =
      (TauCetiPath.nLeft S : ℤ) * ((TauCetiPath.nLeft S : ℤ) - 1) *
          ((TauCetiPath.q S : ℤ) - 1)
      + ∑ r ∈ Finset.Icc 2 (TauCetiPath.q S),
          (-(TauCetiPath.q S : ℤ) * (bandTTC S r : ℤ)
            + (TauCetiPath.nLeft S : ℤ) *
              ∑ w ∈ Finset.Icc 1 (TauCetiPath.q S - r),
                (bandHTC S r w : ℤ)) := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hconcT : T.Pleft = Section5.firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have h := BandIdentity.concentrated_W0_sub_rho_band T (by omega) hconcT
  have hL : TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) = T.W0 - (T.rho : ℤ) := by
    rw [TauCetiPath.W0_toNS, TauCetiPath.rho_toNS]
  have hn : TauCetiPath.nLeft S = T.Pleft.card := by
    dsimp only [T]; rw [TauCetiPath.Pleft_toNS]; rfl
  have hqf : TauCetiPath.q S = T.q := (TauCetiPath.q_toNS S hS hproper).symm
  have hbandT : ∀ r, bandTTC S r = BandIdentity.bandT T r :=
    fun r => by dsimp only [T]; exact bandTTC_eq S hS hproper r
  have hbandH : ∀ r w, bandHTC S r w = BandIdentity.bandH T r w :=
    fun r w => by dsimp only [T]; exact bandHTC_eq S hS hproper r w
  rw [hL, hn, hqf]
  have hsumT : (∑ r ∈ Finset.Icc 2 T.q,
      (-(T.q : ℤ) * (bandTTC S r : ℤ)
        + (T.Pleft.card : ℤ) *
          ∑ w ∈ Finset.Icc 1 (T.q - r), (bandHTC S r w : ℤ))) =
      ∑ r ∈ Finset.Icc 2 T.q,
      (-(T.q : ℤ) * (BandIdentity.bandT T r : ℤ)
        + (T.Pleft.card : ℤ) *
          ∑ w ∈ Finset.Icc 1 (T.q - r), (BandIdentity.bandH T r w : ℤ)) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hbandT r]
    simp only [hbandH r]
  rw [hsumT]
  exact h

lemma tableValue_bandLam_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 4 ≤ TauCetiPath.q S) (hnq : TauCetiPath.q S ≤ TauCetiPath.nLeft S)
    (hconc : TauCetiPath.IsConcentrated S) :
    RealEnvelope.tableValue (TauCetiPath.nLeft S) (TauCetiPath.q S) (bandLamTC S) =
      ((TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) : ℤ) : ℝ) := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  let T := TauCetiPath.toNS S hS hproper
  have hqT : 4 ≤ T.q := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have hnqT : T.q ≤ T.Pleft.card := by
    dsimp only [T]; rw [TauCetiPath.q_toNS, TauCetiPath.Pleft_toNS]; exact hnq
  have hconcT : T.Pleft = Section5.firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have h := RealEnvelope.tableValue_bandLam T hqT hnqT hconcT
  have hq' : TauCetiPath.q S = T.q := (TauCetiPath.q_toNS S hS hproper).symm
  have hn' : TauCetiPath.nLeft S = T.Pleft.card := by
    dsimp only [T]; rw [TauCetiPath.Pleft_toNS]; rfl
  have hlam : bandLamTC S = RealEnvelope.bandLam T := by
    funext r w; exact bandLamTC_eq S hS hproper r w
  rw [hlam, hq', hn']
  rw [TauCetiPath.W0_toNS, TauCetiPath.rho_toNS] at h
  exact h

/-- **Concentrated semigroup form of Theorem A on the TauCeti base**:
`W0 - rho >= Phi_q(n)` for concentrated `S` with `q >= 4` and `n >= q`,
under the normalized band-table inequalities for the TauCeti band table. -/
theorem concentrated_W0_sub_rho_ge_phi_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 4 ≤ TauCetiPath.q S)
    (hnq : TauCetiPath.q S ≤ TauCetiPath.nLeft S)
    (hconc : TauCetiPath.IsConcentrated S)
    (hband : RealEnvelope.IsBandTable (TauCetiPath.nLeft S) (TauCetiPath.q S)
      (bandLamTC S)) :
    NumericalSemigroup.FinalConditional.Phi (TauCetiPath.q S) (TauCetiPath.nLeft S) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  let T := TauCetiPath.toNS S hS hproper
  have hqT : 4 ≤ T.q := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have hnqT : T.q ≤ T.Pleft.card := by
    dsimp only [T]; rw [TauCetiPath.q_toNS, TauCetiPath.Pleft_toNS]; exact hnq
  have hconcT : T.Pleft = Section5.firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hbandT : RealEnvelope.IsBandTable T.Pleft.card T.q (RealEnvelope.bandLam T) := by
    rw [show T.Pleft.card = TauCetiPath.nLeft S from by
      dsimp only [T]; rw [TauCetiPath.Pleft_toNS]; rfl,
      show T.q = TauCetiPath.q S from TauCetiPath.q_toNS S hS hproper,
      show RealEnvelope.bandLam T = bandLamTC S from by
        funext r w; exact (bandLamTC_eq S hS hproper r w).symm]
    exact hband
  have h := RealEnvelope.concentrated_W0_sub_rho_ge_phi T hqT hnqT hconcT hbandT
  rw [TauCetiPath.W0_toNS, TauCetiPath.rho_toNS, TauCetiPath.q_toNS,
    TauCetiPath.Pleft_toNS] at h
  simpa [TauCetiPath.nLeft] using h

/-! ## 4. TauCeti transport of the depth-five `p₁ = 1, p₄ = 0` theorem -/

/-- **Depth-five general bound in the `p_1 = 1, p_4 = 0` case** on the
TauCeti base. -/
theorem depth5_general_p1one_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hp1 : TauCetiPath.p S 1 = 1) (hp4 : TauCetiPath.p S 4 = 0)
    (hn3 : 3 ≤ TauCetiPath.nLeft S) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤ (TauCetiPath.W0 S : ℚ) := by
  have hq2 : 2 ≤ TauCetiPath.q S := by omega
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  have hqT : (TauCetiPath.toNS S hS hproper).q = TauCetiPath.q S :=
    TauCetiPath.q_toNS S hS hproper
  have hp1T : (TauCetiPath.toNS S hS hproper).p 1 = 1 := by
    rw [← FinalConditional.p_toNS S hS hproper 1]
    exact hp1
  have hp4T : (TauCetiPath.toNS S hS hproper).p 4 = 0 := by
    rw [← FinalConditional.p_toNS S hS hproper 4]
    exact hp4
  have hn3T : 3 ≤ (TauCetiPath.toNS S hS hproper).Pleft.card := by
    rw [TauCetiPath.Pleft_toNS]
    exact hn3
  have h := NumericalSemigroup.Depth5Gen.depth5_general_p1one
    (S := TauCetiPath.toNS S hS hproper) (by rw [hqT]; exact hq) hp1T hp4T hn3T
  simpa [TauCetiPath.W0_toNS, TauCetiPath.nLeft, TauCetiPath.Pleft_toNS] using h


/-! ## 5. The top semigroup and profile predicates on the TauCeti base -/

lemma mult_top : TauCetiPath.mult (⊤ : AddSubmonoid ℕ) = 1 := by
  unfold TauCetiPath.mult
  exact AddSubmonoid.numericalMultiplicity_top

lemma conductor_top : TauCetiPath.conductor (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.conductor
  exact AddSubmonoid.numericalConductor_top

lemma q_top : TauCetiPath.q (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.q
  rw [conductor_top, mult_top]

lemma rho_top : TauCetiPath.rho (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.rho
  rw [q_top, mult_top]
  norm_num

lemma L_top : TauCetiPath.L (⊤ : AddSubmonoid ℕ) = ∅ := by
  classical
  unfold TauCetiPath.L
  rw [conductor_top]
  simp

lemma primitives_top : TauCetiPath.primitives (⊤ : AddSubmonoid ℕ) = ∅ := by
  classical
  unfold TauCetiPath.primitives
  rw [conductor_top, mult_top]
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
    not_and]
  intro hx
  have hx0 : x = 0 := by omega
  subst hx0
  simp [TauCetiPath.IsPrimitive]

lemma Pleft_top : TauCetiPath.Pleft (⊤ : AddSubmonoid ℕ) = ∅ := by
  classical
  unfold TauCetiPath.Pleft
  rw [primitives_top]
  simp

lemma nLeft_top : TauCetiPath.nLeft (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.nLeft
  rw [Pleft_top]
  simp

lemma W0_top : TauCetiPath.W0 (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.W0
  rw [Pleft_top, L_top, q_top, rho_top]
  simp

/-- Vanishing of the higher profile entries is base-independent. -/
lemma zeroHigherProfile_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    TauCetiPath.ZeroHigherProfile S ↔
      ∀ j, 2 ≤ j → j < (TauCetiPath.toNS S hS hproper).q →
        (TauCetiPath.toNS S hS hproper).p j = 0 := by
  unfold TauCetiPath.ZeroHigherProfile
  constructor
  · intro h j hj2 hjq
    rw [← FinalConditional.p_toNS S hS hproper j]
    exact h j hj2 (by rwa [TauCetiPath.q_toNS] at hjq)
  · intro h j hj2 hjq
    rw [FinalConditional.p_toNS S hS hproper j]
    exact h j hj2 (by rwa [TauCetiPath.q_toNS])

/-- The profile is preserved by the base translation (indexed by `Fin (q-1)`). -/
lemma profile_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (i : Fin (TauCetiPath.q S - 1)) :
    (TauCetiPath.toNS S hS hproper).p (i.1 + 1) = TauCetiPath.profile S i := by
  rw [← FinalConditional.p_toNS S hS hproper]
  rfl

/-! ## 6. Compatibility of the several definitions of `Φ` -/

/-- At depth five, the general binomial `Φ_5` agrees with the rational
polynomial `Depth5P4.phi`. -/
theorem Phi_five_eq_phi5 (n : ℕ) :
    ((NumericalSemigroup.FinalConditional.Phi 5 n : ℤ) : ℚ) = Depth5P4.phi n := by
  unfold NumericalSemigroup.FinalConditional.Phi Depth5P4.phi
  have hIco : Finset.Ico 4 5 = ({4} : Finset ℕ) := by decide
  rw [hIco, Finset.sum_singleton]
  have harg : n + 4 - 2 = n + 2 := by omega
  rw [harg]
  push_cast
  rw [Depth5P4.cast_choose_four (n + 2), Depth5P4.cast_choose_four n,
    Depth5P4.cast_choose_three n]
  push_cast
  ring

/-- The general binomial `Φ` in the real-binomial notation of `RealEnvelope`. -/
theorem Phi_eq_PhiSimple (q n : ℕ) (hn : 2 ≤ n) (hq : 4 ≤ q) :
    ((NumericalSemigroup.FinalConditional.Phi q n : ℤ) : ℝ) =
      RealEnvelope.PhiSimple n q := by
  rw [RealEnvelope.phiSimple_eq_phiR n q hn hq, RealEnvelope.phiR_eq_phiInt]

/-- The custom binomial of `KeyLemmaRangeWitness` is `Nat.choose`. -/
lemma witness_binom_eq_choose (n k : ℕ) :
    KeyLemmaRangeWitness.binom n k = n.choose k := by
  induction k generalizing n with
  | zero => simp [KeyLemmaRangeWitness.binom]
  | succ k ih =>
      rw [KeyLemmaRangeWitness.binom]
      split_ifs with h
      · exact (Nat.choose_eq_zero_of_lt h).symm
      · rw [ih n]
        have hmul := Nat.choose_succ_right_eq n k
        have hpos : 0 < k + 1 := Nat.succ_pos k
        have hle : k ≤ n := by omega
        have hdiv : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
          rw [← hmul, Nat.mul_div_cancel _ hpos]
        exact hdiv

/-- The general binomial `Φ` value at `(12,5)` is `-1340`. -/
theorem Phi_twelve_five : NumericalSemigroup.FinalConditional.Phi 12 5 = -1340 := by
  decide


/-! ## 7. Equivalence of the two base presentations -/

lemma toAddSubmonoid_ne_top (S : NS) : S.toAddSubmonoid ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := S.exists_gap
  have hmem : g ∈ S.toAddSubmonoid := by rw [h]; trivial
  exact hg hmem

/-- The reverse round trip: packaging a proper TauCeti semigroup as an `NS`
and transporting back recovers the original `NS`. -/
lemma toNS_toAddSubmonoid (S : NS) (hproper : S.toAddSubmonoid ≠ ⊤) :
    TauCetiPath.toNS S.toAddSubmonoid S.isNumericalSemigroup_toAddSubmonoid hproper = S := by
  cases S with
  | mk carrier zero_mem add_mem finite_compl exists_gap => rfl

/-- Equivalence between proper TauCeti numerical semigroups and project `NS`. -/
noncomputable def equivNS :
    { S : AddSubmonoid ℕ // S.IsNumericalSemigroup ∧ S ≠ ⊤ } ≃ NS where
  toFun S := TauCetiPath.toNS S.1 S.2.1 S.2.2
  invFun S := ⟨S.toAddSubmonoid, S.isNumericalSemigroup_toAddSubmonoid,
    toAddSubmonoid_ne_top S⟩
  left_inv := by
    rintro ⟨S, hS, hproper⟩
    apply Subtype.ext
    exact TauCetiPath.toAddSubmonoid_toNS S hS hproper
  right_inv := by
    intro S
    exact toNS_toAddSubmonoid S (toAddSubmonoid_ne_top S)

/-- Properness-free `|L| ≥ q` on the TauCeti base (the top semigroup has
`q = 0 = |L|`). -/
lemma L_card_ge_q_tauCeti_all (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    TauCetiPath.q S ≤ (TauCetiPath.L S).card := by
  by_cases htop : S = ⊤
  · subst S
    rw [q_top, L_top]
    simp
  · exact GeneralQ4Reductions.L_card_ge_q_tauCeti S hS htop

/-- Properness-free: `W₀ ≥ 0` implies `W ≥ 0` on the TauCeti base. -/
theorem W_nonneg_of_W0_nonneg_tauCeti_all (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hW0 : 0 ≤ TauCetiPath.W0 S) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    rw [FinalConditional.W_top]
  · have hdecomp := GeneralQ4Reductions.wilf_eq_pq_add_W0_tauCeti S hS htop
    have hL := L_card_ge_q_tauCeti_all S hS
    have hLZ : (TauCetiPath.q S : ℤ) ≤ ((TauCetiPath.L S).card : ℤ) := by
      exact_mod_cast hL
    have hpq : (0 : ℤ) ≤ ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) := by
      positivity
    have hdiff : (0 : ℤ) ≤
        ((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ) := by linarith
    have hprod : (0 : ℤ) ≤
        ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) *
          (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) :=
      mul_nonneg hpq hdiff
    rw [hdecomp]
    linarith


/-! ## 8. Remaining primitive/Apéry/level set identifications -/

lemma isPrimitive_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (x : ℕ) :
    (TauCetiPath.toNS S hS hproper).IsPrimitive x ↔ TauCetiPath.IsPrimitive S x := by
  have h := NS.isPrimitive_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper) (x := x)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

lemma primitives_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).primitives = TauCetiPath.primitives S := by
  have h := NS.primitives_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

lemma isApery_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (x : ℕ) :
    (TauCetiPath.toNS S hS hproper).IsApery x ↔
      x ∈ S.aperySet (TauCetiPath.mult S) := by
  have h := NS.isApery_iff_mem_aperySet (S := TauCetiPath.toNS S hS hproper) (x := x)
  rw [TauCetiPath.toAddSubmonoid_toNS, mult_toNS S hS hproper] at h
  exact h.symm

lemma apery_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).apery =
      TauCetiPath.apery S (TauCetiPath.mult S) := by
  have h := NS.apery_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper)
  rw [TauCetiPath.toAddSubmonoid_toNS, mult_toNS S hS hproper] at h
  exact h.symm

lemma Slevel_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j : ℕ) :
    (TauCetiPath.toNS S hS hproper).levelFinset j = TauCetiPath.Slevel S j := by
  have h := NS.levelFinset_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper) j
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

lemma Dq_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).Dq = TauCetiPath.Dq S := by
  classical
  ext x
  have hlevel : x ∈ (TauCetiPath.toNS S hS hproper).levelFinset
      (TauCetiPath.toNS S hS hproper).q ↔
      x ∈ TauCetiPath.Slevel S (TauCetiPath.q S) := by
    rw [TauCetiPath.q_toNS, Slevel_toNS]
  have hmemprim : x ∈ (TauCetiPath.toNS S hS hproper).primitives ↔
      TauCetiPath.IsPrimitive S x :=
    NS.mem_primitives.trans (isPrimitive_toNS S hS hproper x)
  have hprim : x ∉ (TauCetiPath.toNS S hS hproper).primitives ↔
      ¬ TauCetiPath.IsPrimitive S x := not_congr hmemprim
  have hmem : x ∈ (TauCetiPath.toNS S hS hproper).Dq ↔
      x ∈ (TauCetiPath.toNS S hS hproper).levelFinset
        (TauCetiPath.toNS S hS hproper).q ∧
      x ∉ (TauCetiPath.toNS S hS hproper).primitives := by
    constructor
    · intro hx
      rw [NS.mem_Dq] at hx
      exact ⟨(NS.mem_levelFinset).2 ⟨hx.1, hx.2.1⟩, hx.2.2⟩
    · rintro ⟨hx, hnp⟩
      rw [NS.mem_Dq]
      exact ⟨((NS.mem_levelFinset).1 hx).1, ((NS.mem_levelFinset).1 hx).2, hnp⟩
  rw [hmem, hlevel, hprim, TauCetiPath.mem_Dq]

#print axioms isPrimitive_toNS
#print axioms primitives_toNS
#print axioms isApery_toNS
#print axioms apery_toNS
#print axioms Slevel_toNS
#print axioms Dq_toNS


/-- The Key Lemma bound fails whenever `(q,n) = (12,5)` and
`W₀ - ρ = -1347`, the invariant values of the `KeyLemmaRangeWitness`
counterexample, since `Φ₁₂(5) = -1340`. -/
theorem key_lemma_fails_at_twelve_five (S : AddSubmonoid ℕ)
    (hq : TauCetiPath.q S = 12) (hn : TauCetiPath.nLeft S = 5)
    (hval : TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) = -1347) :
    ¬ (NumericalSemigroup.FinalConditional.Phi (TauCetiPath.q S)
        (TauCetiPath.nLeft S) ≤ TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ)) := by
  rw [hq, hn, hval, Phi_twelve_five]
  omega

#print axioms key_lemma_fails_at_twelve_five

#print axioms mult_toNS
#print axioms conductor_toNS
#print axioms frob_toNS
#print axioms genus_toNS
#print axioms embeddingDim_toNS
#print axioms Plevel_toNS
#print axioms XqDec_toNS
#print axioms bandLamTC_eq
#print axioms concentrated_W0_sub_rho_band_tauCeti
#print axioms tableValue_bandLam_tauCeti
#print axioms concentrated_W0_sub_rho_ge_phi_tauCeti
#print axioms depth5_general_p1one_tauCeti
#print axioms q_top
#print axioms L_top
#print axioms primitives_top
#print axioms Pleft_top
#print axioms W0_top
#print axioms zeroHigherProfile_toNS
#print axioms Phi_five_eq_phi5
#print axioms Phi_eq_PhiSimple
#print axioms witness_binom_eq_choose
#print axioms Phi_twelve_five
#print axioms equivNS
#print axioms L_card_ge_q_tauCeti_all
#print axioms W_nonneg_of_W0_nonneg_tauCeti_all

end TauCetiTransport
end NumericalSemigroup

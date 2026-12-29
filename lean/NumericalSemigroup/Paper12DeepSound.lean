import NumericalSemigroup.Paper12Deep
import NumericalSemigroup.Paper12BoundaryII
import NumericalSemigroup.Paper12Profile

/-!
# Paper 12: discharging analytic bridge predicates used at depths 16--28

* `BoundaryAllQ` follows from the paper-faithful `thm_qboundary_unconditional`
  (the boundary-close lemma is now unconditional).
* `BooleanDefectSoundAt` is the corrected one-profile version of
  `BooleanDefectSound` (with the missing `S.Pleft.card = n` premise); it
  follows from `defectF_le_of_booleanSlackCheck` and
  `correctedBound_of_truncation`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12

noncomputable section

/-- If all profile entries in levels at least three vanish and `q ≥ 3`, then
`p₁ + p₂ = |P ∩ L|`. -/
lemma sum_p1_p2_eq_card_of_profile_zero {S : NS} (hq : 3 ≤ S.q)
    (hprof : ∀ j, 3 ≤ j → j < S.q → S.p j = 0) :
    S.p 1 + S.p 2 = S.Pleft.card := by
  have hsum := Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  have hset : Finset.Icc 1 (S.q - 1) =
      ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 (S.q - 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union]
    omega
  have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  rw [hset, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at hsum
  have htail : (∑ j ∈ Finset.Icc 3 (S.q - 1), S.p j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact hprof j hj.1 (by omega)
  rw [htail] at hsum
  omega

/-- **`BoundaryAllQ` is proved**: the boundary theorem follows from the
paper-faithful unconditional `thm_qboundary_unconditional`. -/
theorem boundaryAllQ_proved : BoundaryAllQ := by
  intro S hq hp hn hex hprevCB
  have hn2 : 2 ≤ S.Pleft.card := by rcases hn with h | h <;> omega
  have hprev : ∀ T : NS, T.q = S.q - 1 → T.Pleft.card = S.Pleft.card →
      Bq (S.q - 1) S.Pleft.card ≤ T.W0 := by
    intro T hTq hTn
    have h := hprevCB T hTq (by omega)
    simpa [hTn] using h
  have hex' : ¬ (Paper12.Support12Profile S ∧ 0 < S.p 2) := by
    rintro ⟨hsupp, hp2⟩
    have hsum : S.p 1 + S.p 2 = S.Pleft.card :=
      sum_p1_p2_eq_card_of_profile_zero (by omega) hsupp
    have hIs : IsSupport12 S := ⟨hsum, hsupp⟩
    exact hex ⟨hIs, by omega⟩
  exact Paper12GapB.thm_qboundary_unconditional S hq hp hn hex' hprev

/-- The corrected local form of `BooleanDefectSound`: it includes the
necessary identification `S.Pleft.card = n`, which is what every caller of
the original predicate actually supplies. -/
def BooleanDefectSoundAt : Prop :=
  ∀ q n, 11 ≤ q → 3 ≤ n → n ≤ q - 2 → BooleanPointCheck q n →
    CorrectedBound (q - 1) →
    ∀ S : NS, S.q = q → S.Pleft.card = n → S.p (S.q - 1) = 0 →
      Bq q n ≤ S.W0

/-- **`BooleanDefectSoundAt` is proved** by the truncation bridge. -/
theorem booleanDefectSoundAt_proved : BooleanDefectSoundAt := by
  intro q n hq hn3 hnq hcheck hprev S hSq hSn hp
  have hq4 : 4 ≤ q := by omega
  have hn2 : 2 ≤ S.Pleft.card := by omega
  -- `BooleanPointCheck` and `BooleanSlackCheck` have the same definition.
  have hslack : BooleanSlackCheck q n := hcheck
  have hslack' : BooleanSlackCheck q S.Pleft.card := by
    simpa [hSn] using hslack
  have hlam : IsStairTable q (gLam S) := by
    rw [← hSq]
    exact Paper8.isStairTable_gLam S (by omega) hn2
  have hdef : defectF q S.Pleft.card (gLam S) ≤ (Slack q S.Pleft.card : ℚ) :=
    defectF_le_of_booleanSlackCheck hq4 hn2 hslack' (gLam S) hlam
  have hbound : Bq q S.Pleft.card ≤ S.W0 :=
    correctedBound_of_truncation (by omega : 5 ≤ q) S hSq hp hn2 (by
      let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
      have hTq : T.q = q - 1 := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_q S (by omega : 4 ≤ S.q), hSq]
      have hTn : T.Pleft.card = S.Pleft.card := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_Pleft S (by omega : 4 ≤ S.q) hp]
      rw [← hTn]
      exact hprev T hTq (by omega)) hdef
  simpa [hSn] using hbound


/-! ## Profile-list representation lemmas -/

/-- The profile list `(p₁, ..., p_{q-2})` of a numerical semigroup as a list. -/
noncomputable def profileRestrict (S : NS) : List ℕ :=
  List.ofFn (fun i : Fin (S.q - 2) => S.p (i.1 + 1))

lemma profileRestrict_length (S : NS) :
    (profileRestrict S).length = S.q - 2 := by
  simp [profileRestrict]

lemma profileRestrict_getD {S : NS} {i : ℕ} (hi : i < S.q - 2) :
    (profileRestrict S).getD i 0 = S.p (i + 1) := by
  have hlen : i < (profileRestrict S).length := by
    rw [profileRestrict_length]
    exact hi
  rw [List.getD_eq_getElem _ _ hlen]
  unfold profileRestrict
  rw [List.getElem_ofFn hlen]

lemma profileRestrict_getD_of_le {S : NS} {i : ℕ} (hi : S.q - 2 ≤ i) :
    (profileRestrict S).getD i 0 = 0 := by
  apply List.getD_eq_default
  simp only [profileRestrict, List.length_ofFn]
  exact hi

lemma profileRestrict_sum {S : NS} (hq : 2 ≤ S.q) (hp : S.p (S.q - 1) = 0) :
    (profileRestrict S).sum = S.Pleft.card := by
  have hsum := Pleft_card_eq_sum_p S hq
  have hIcc : Finset.Icc 1 (S.q - 1) =
      insert (S.q - 1) (Finset.Icc 1 (S.q - 1 - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (S.q - 1) ∉ Finset.Icc 1 (S.q - 1 - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hsub : S.q - 1 - 1 = S.q - 2 := by omega
  rw [hsub] at hIcc hnotmem
  rw [hIcc, Finset.sum_insert hnotmem, hp] at hsum
  have hr : (profileRestrict S).sum =
      ∑ i ∈ Finset.range (S.q - 2), S.p (i + 1) := by
    unfold profileRestrict
    rw [List.sum_ofFn]
    exact (Finset.sum_range (fun i : ℕ => S.p (i + 1))).symm
  have hIco := Finset.sum_Ico_eq_sum_range (fun j : ℕ => S.p j) 1 (S.q - 1)
  have hsub2 : S.q - 1 - 1 = S.q - 2 := by omega
  rw [hsub2] at hIco
  have hcomm : (∑ i ∈ Finset.range (S.q - 2), S.p (i + 1)) =
      ∑ i ∈ Finset.range (S.q - 2), S.p (1 + i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm]
  have hIcoeq : Finset.Ico 1 (S.q - 1) = Finset.Icc 1 (S.q - 2) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hr, hcomm, ← hIco, hIcoeq]
  simpa using hsum.symm

lemma profileRestrict_isProfile {S : NS} (hq : 3 ≤ S.q) :
    IsProfileForQ S.q (profileRestrict S) := by
  constructor
  · exact profileRestrict_length S
  · have h0 : 0 < S.q - 2 := by omega
    have hget := profileRestrict_getD (S := S) (i := 0) (by omega)
    rw [hget]
    simpa using GeneralProfileBands.p_one_pos (S := S)

lemma profileRestrict_matches (S : NS) :
    ProfileMatches S (profileRestrict S) := by
  constructor
  · exact profileRestrict_length S
  · intro i hi
    rw [profileRestrict_length] at hi
    exact profileRestrict_getD hi

/-- Any package whose expected universe is exactly the profiles of shape
`IsProfileForQ q ∧ sum ∈ allowedN` represents every actual semigroup in those
slices. -/
theorem basePackageRepresentation_of_exact {q : ℕ} {pkg : ProfileDualPackage}
    {allowedN : List ℕ} (hq : pkg.q = q) (hq3 : 3 ≤ q)
    (hexact : ExactProfileUniverse pkg.expected
      (fun p => IsProfileForQ q p ∧ p.sum ∈ allowedN)) :
    BasePackageRepresentation pkg allowedN := by
  intro S hSq hp hmem
  have hSq' : S.q = q := hSq.trans hq
  have hprof : IsProfileForQ q (profileRestrict S) ∧
      (profileRestrict S).sum ∈ allowedN := by
    constructor
    · have h := profileRestrict_isProfile (S := S) (by omega : 3 ≤ S.q)
      simpa [hSq'] using h
    · rw [profileRestrict_sum (S := S) (by omega : 2 ≤ S.q) hp]
      simpa [hSq'] using hmem
  exact ⟨profileRestrict S, (hexact _).2 hprof, profileRestrict_matches S⟩

/-- Any package whose expected universe contains all boundary profiles
represents every support-`{1,2}` semigroup on the boundary. -/
theorem coarseBoundaryRepresentation_of_subset {q : ℕ} {pkg : ProfileDualPackage}
    {P : List ℕ → Prop}
    (hq : pkg.q = q) (hq4 : 4 ≤ q)
    (hexact : ExactProfileUniverse pkg.expected P)
    (hsub : ∀ p, IsBoundaryProfile q p → P p) :
    CoarseBoundaryRepresentation pkg := by
  intro S hSq hp hn hsupp hp2
  have hSq' : S.q = q := hSq.trans hq
  have hnsum : S.Pleft.card = q - 1 ∨ S.Pleft.card = q := by
    simpa [hSq'] using hn
  have hprof : IsBoundaryProfile q (profileRestrict S) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := profileRestrict_isProfile (S := S) (by omega : 3 ≤ S.q)
      simpa [hSq'] using h
    · rw [profileRestrict_sum (S := S) (by omega : 2 ≤ S.q) hp]
      simpa [hSq'] using hnsum
    · intro i hi
      by_cases hlen : i < (profileRestrict S).length
      · rw [profileRestrict_length] at hlen
        rw [profileRestrict_getD hlen]
        exact hsupp.2 (i + 1) (by omega) (by omega)
      · rw [profileRestrict_length] at hlen
        apply List.getD_eq_default
        simp only [profileRestrict, List.length_ofFn]
        omega
    · have h0 : 1 < S.q - 2 := by
        have hSq4 : 4 ≤ S.q := by omega
        omega
      have hget := profileRestrict_getD (S := S) (i := 1) (by omega)
      rw [hget]
      simpa using hp2
  exact ⟨profileRestrict S, (hexact _).2 (hsub _ hprof), profileRestrict_matches S⟩

theorem coarseBoundaryRepresentation_of_exact {q : ℕ} {pkg : ProfileDualPackage}
    (hq : pkg.q = q) (hq4 : 4 ≤ q)
    (hexact : ExactProfileUniverse pkg.expected (IsBoundaryProfile q)) :
    CoarseBoundaryRepresentation pkg :=
  coarseBoundaryRepresentation_of_subset hq hq4 hexact (fun _ h => h)

/-- The depth-seventeen package's expected universe `IsQ17ExpectedProfile`
includes the boundary profiles, so it represents all boundary support-`{1,2}`
semigroups. -/
theorem coarseBoundaryRepresentation_of_q17 {pkg : ProfileDualPackage}
    (h : Q17ProfileCertificates pkg) :
    CoarseBoundaryRepresentation pkg :=
  coarseBoundaryRepresentation_of_subset (q := 17) h.1 (by norm_num) h.2.2.1
    (fun _ hp => Or.inr hp)

/-- **`TopLayerAllQ`** follows from the finite small-`n` check and the
large-`q` analytic bound of `thm:toplayerallq`. -/
theorem topLayerAllQ_of_smallN (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) : TopLayerAllQ := by
  intro S hq hs hn
  exact Paper12.thm_toplayerallq hfin hlarge S hq hs hn



/-! ## Corrected depth-sixteen/seventeen reductions using the proved Boolean bridge -/

/-- The depth-sixteen interior reduction from its two dual packages, the exact
Boolean checks, and the analytic boundary bridge. -/
theorem depth16Reduction_sound (base boundary : ProfileDualPackage)
    (hbase : Q16BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hboundary : Q16BoundaryCertificates boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboolcheck : BooleanPropagationCheck 16 [7, 9, 10, 11, 12, 13, 14]) : DepthReduction 16 := by
  intro hprev S hSq hn3 hn16 hp
  have hpS : S.p (S.q - 1) = 0 := by simpa [hSq] using hp
  have hbaseRep : BasePackageRepresentation base [3, 4, 5, 6, 8] :=
    basePackageRepresentation_of_exact (q := 16) hbase.1 (by norm_num) hbase.2.2.1
  have hboundaryRep : CoarseBoundaryRepresentation boundary :=
    coarseBoundaryRepresentation_of_exact (q := 16) hboundary.1 (by norm_num) hboundary.2.2.1
  by_cases hbaseN : S.Pleft.card ∈ [3, 4, 5, 6, 8]
  · have hSb : S.q = base.q := hSq.trans hbase.1.symm
    have h := hbaseSound hbase.2.1 S hSb hpS (hbaseRep S hSb hpS hbaseN)
    simpa [hbase.1] using h
  by_cases hboolN : S.Pleft.card ∈ [7, 9, 10, 11, 12, 13, 14]
  · have hnle : S.Pleft.card ≤ 14 := by
      have h := hboolN
      simp at h
      omega
    exact booleanDefectSoundAt_proved 16 S.Pleft.card (by omega) hn3 hnle
      (hboolcheck S.Pleft.card hboolN) (by simpa [hSq] using hprev) S hSq rfl hpS
  have hn : S.Pleft.card = 15 ∨ S.Pleft.card = 16 := by
    simp at hbaseN hboolN
    omega
  have hnS : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q := by
    simpa [hSq] using hn
  by_cases hex : IsSupport12 S ∧ 1 ≤ S.p 2
  · have hSb : S.q = boundary.q := hSq.trans hboundary.1.symm
    have h := hboundarySound hboundary.2.1 S hSb hpS
      (hboundaryRep S hSb hpS hnS hex.1 hex.2)
    simpa [hboundary.1] using h
  · have hb' := boundaryAllQ_proved S (by omega) hpS hnS hex (by simpa [hSq] using hprev)
    simpa [hSq] using hb'


/-- Full depth-sixteen theorem assembled from finite packages and analytic
bridges, rather than from a bare `DepthReduction` assumption. -/
theorem thm_q16all_of_certificates_sound
    (hfin : TopLayerFiniteSmallNCheck) (hlarge : TopLayerLargeQSmallNBound)
    (base boundary : ProfileDualPackage)
    (hbase : Q16BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hboundary : Q16BoundaryCertificates boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboolcheck : BooleanPropagationCheck 16 [7, 9, 10, 11, 12, 13, 14])
    (h15 : CorrectedBound 15) : CorrectedBound 16 :=
  thm_q16all (topLayerAllQ_of_smallN hfin hlarge)
    (depth16Reduction_sound base boundary hbase hbaseSound hboundary
      hboundarySound hboolcheck) h15


/-- The depth-seventeen interior reduction.  At `n=9`, `capCase 9` is the
high-support cap case; its complement splits into concentrated profiles and
the 164 represented residual profiles.  The same package represents the 31
boundary support-`{1,2}` profiles. -/
theorem depth17Reduction_sound (base profiles : ProfileDualPackage)
    (hbase : Q17BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hprofiles : Q17ProfileCertificates profiles)
    (hprofilesSound : ProfilePackageSound profiles)
    (hboolcheck : BooleanPropagationCheck 17 [7, 10, 11, 12, 13, 14, 15])
    (capCase : NS → Prop)
    (hcap : CapPackageSplit 17 9 profiles capCase) : DepthReduction 17 := by
  intro hprev S hSq hn3 hn17 hp
  have hpS : S.p (S.q - 1) = 0 := by simpa [hSq] using hp
  have hbaseRep : BasePackageRepresentation base [3, 4, 5, 6, 8] :=
    basePackageRepresentation_of_exact (q := 17) hbase.1 (by norm_num) hbase.2.2.1
  have hprofilesRep : CoarseBoundaryRepresentation profiles :=
    coarseBoundaryRepresentation_of_q17 hprofiles
  by_cases hbaseN : S.Pleft.card ∈ [3, 4, 5, 6, 8]
  · have hSb : S.q = base.q := hSq.trans hbase.1.symm
    have h := hbaseSound hbase.2.1 S hSb hpS (hbaseRep S hSb hpS hbaseN)
    simpa [hbase.1] using h
  by_cases hboolN : S.Pleft.card ∈ [7, 10, 11, 12, 13, 14, 15]
  · have hnle : S.Pleft.card ≤ 15 := by
      have h := hboolN
      simp at h
      omega
    exact booleanDefectSoundAt_proved 17 S.Pleft.card (by omega) hn3 hnle
      (hboolcheck S.Pleft.card hboolN) (by simpa [hSq] using hprev) S hSq rfl hpS
  by_cases hn9 : S.Pleft.card = 9
  · rcases hcap.2.2.2 S hSq hn9 hpS with hcapS | hconc | hrep
    · simpa [hn9] using hcap.2.2.1 hprev S hSq hn9 hpS hcapS
    · have hc := thm_concband S (by omega) hconc (by omega : 1 ≤ S.Pleft.card)
      have hc' : Bq 17 9 ≤ S.W0 - (S.rho : ℤ) := by simpa [hSq, hn9] using hc
      rw [hn9]
      linarith [Int.natCast_nonneg S.rho]
    · have hSp : S.q = profiles.q := hSq.trans hcap.1.symm
      have h := hprofilesSound hcap.2.1 S hSp hpS hrep
      simpa [hcap.1] using h
  have hn : S.Pleft.card = 16 ∨ S.Pleft.card = 17 := by
    simp at hbaseN hboolN
    omega
  have hnS : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q := by
    simpa [hSq] using hn
  by_cases hex : IsSupport12 S ∧ 1 ≤ S.p 2
  · have hSp : S.q = profiles.q := hSq.trans hprofiles.1.symm
    have h := hprofilesSound hprofiles.2.1 S hSp hpS
      (hprofilesRep S hSp hpS hnS hex.1 hex.2)
    simpa [hprofiles.1] using h
  · have hb' := boundaryAllQ_proved S (by omega) hpS hnS hex (by simpa [hSq] using hprev)
    simpa [hSq] using hb'


/-- Full depth-seventeen theorem from its finite packages and analytic inputs. -/
theorem thm_q17all_of_certificates_sound
    (hfin : TopLayerFiniteSmallNCheck) (hlarge : TopLayerLargeQSmallNBound)
    (base profiles : ProfileDualPackage)
    (hbase : Q17BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hprofiles : Q17ProfileCertificates profiles)
    (hprofilesSound : ProfilePackageSound profiles)
    (hboolcheck : BooleanPropagationCheck 17 [7, 10, 11, 12, 13, 14, 15])
    (capCase : NS → Prop) (hcap : CapPackageSplit 17 9 profiles capCase)
    (h16 : CorrectedBound 16) : CorrectedBound 17 :=
  thm_q17all (topLayerAllQ_of_smallN hfin hlarge)
    (depth17Reduction_sound base profiles hbase hbaseSound hprofiles
      hprofilesSound hboolcheck capCase hcap) h16



/-- `thm:boundarycoarse` with the representation input supplied by the exact
profile universe in the finite certificate check. -/
theorem thm_boundarycoarse_sound (pkg : ProfileDualPackage)
    (hcheck : CoarseBoundaryPackageCheck pkg)
    (hsound : ProfilePackageSound pkg)
    (S : NS) (hq : S.q = pkg.q) (hp : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q)
    (hsupport : IsSupport12 S) (hp2 : 1 ≤ S.p 2) :
    Bq pkg.q S.Pleft.card ≤ S.W0 := by
  have hq4 : 4 ≤ pkg.q := by
    rcases hcheck.1 with h | h | h | h <;> omega
  have hrep : CoarseBoundaryRepresentation pkg :=
    coarseBoundaryRepresentation_of_exact (q := pkg.q) rfl hq4 hcheck.2.2.2.1
  exact thm_boundarycoarse pkg hcheck hsound hrep S hq hp hn hsupport hp2

end

end NumericalSemigroup.Paper12

#check @NumericalSemigroup.Paper12.depth16Reduction_sound
#print axioms NumericalSemigroup.Paper12.depth16Reduction_sound
#check @NumericalSemigroup.Paper12.thm_q16all_of_certificates_sound
#print axioms NumericalSemigroup.Paper12.thm_q16all_of_certificates_sound
#check @NumericalSemigroup.Paper12.depth17Reduction_sound
#print axioms NumericalSemigroup.Paper12.depth17Reduction_sound
#check @NumericalSemigroup.Paper12.thm_q17all_of_certificates_sound
#print axioms NumericalSemigroup.Paper12.thm_q17all_of_certificates_sound
#check @NumericalSemigroup.Paper12.thm_boundarycoarse_sound
#print axioms NumericalSemigroup.Paper12.thm_boundarycoarse_sound

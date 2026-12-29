import NumericalSemigroup.Paper15Perfect
import NumericalSemigroup.Paper15Obstruction
import NumericalSemigroup.Depth5GenBand

/-!
# Paper 15: saturation forces a perfect basis

The induction uses the general-depth exact-length strata.  The base case is
`Paper15.lem_level3`; longer and shorter representations are excluded by the
previous level and by the pair lower bound on `min Δ`, respectively.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Shift an offset multiset by the multiplicity. -/
def shiftSym (m : ℕ) {r : ℕ} (M : Sym ℕ r) : Sym ℕ r :=
  M.map (fun d => m + d)

/-- The Apéry candidate associated with an offset multiset of length `r`. -/
def offsetValue (S : NS) {r : ℕ} (M : Sym ℕ r) : ℕ :=
  r * S.mult + Depth5Bands.symSum M

lemma symSum_shiftSym (m : ℕ) {r : ℕ} (M : Sym ℕ r) :
    Depth5Bands.symSum (shiftSym m M) = r * m + Depth5Bands.symSum M := by
  unfold Depth5Bands.symSum shiftSym
  rw [Sym.coe_map]
  have h := Multiset.sum_map_add (m := (M : Multiset ℕ))
    (f := fun _ => m) (g := fun d => d)
  change (Multiset.map (fun d => m + d) (M : Multiset ℕ)).sum = _
  rw [h]
  simp [Multiset.map_const', M.2, Nat.mul_comm]

lemma shiftSym_injective (m : ℕ) (r : ℕ) :
    Function.Injective (shiftSym m (r := r)) := by
  exact Sym.map_injective (fun a b h => Nat.add_left_cancel h) r

lemma offsetValue_shiftSym (S : NS) {r : ℕ} (M : Sym ℕ r) :
    Depth5Bands.symSum (shiftSym S.mult M) = offsetValue S M := by
  rw [symSum_shiftSym, offsetValue]

lemma LevelOneOffsets.erase_Pleft_eq_map {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) :
    S.Pleft.erase S.mult = Δ.map (addLeftEmbedding S.mult) := by
  have hnot : S.mult ∉ Δ.image (fun d => S.mult + d) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨d, hd, heq⟩
    have hd1 := (hΔ.2.1 d hd).1
    omega
  rw [hΔ.2.2, Finset.erase_insert hnot]
  ext x
  simp [Finset.map_eq_image]

lemma mem_shiftSym_Pleft {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) {r : ℕ} (M : Sym ℕ r) :
    shiftSym S.mult M ∈ (S.Pleft.erase S.mult).sym r ↔ M ∈ Δ.sym r := by
  rw [hΔ.erase_Pleft_eq_map, Finset.sym_map]
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨N, hN, heq⟩
    have : N = M := shiftSym_injective S.mult r heq
    simpa [this] using hN
  · intro h
    exact Finset.mem_map.mpr ⟨M, h, rfl⟩

lemma exists_offset_of_mem_Pleft_sym {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) {r : ℕ} {N : Sym ℕ r}
    (hN : N ∈ (S.Pleft.erase S.mult).sym r) :
    ∃ M : Sym ℕ r, M ∈ Δ.sym r ∧ shiftSym S.mult M = N := by
  rw [hΔ.erase_Pleft_eq_map, Finset.sym_map] at hN
  rcases Finset.mem_map.mp hN with ⟨M, hM, heq⟩
  exact ⟨M, hM, heq⟩

/-- The three saturation properties at degree `r`: all candidates lie in
level `r+1`, their values are injective, and they exhaust that level. -/
def SaturatedLevel (S : NS) (Δ : Finset ℕ) (r : ℕ) : Prop :=
  (∀ M ∈ Δ.sym r, offsetValue S M ∈ S.Xlevel (r + 1)) ∧
  Set.InjOn (offsetValue S (r := r)) (↑(Δ.sym r) : Set (Sym ℕ r)) ∧
  (∀ x ∈ S.Xlevel (r + 1), ∃ M ∈ Δ.sym r, x = offsetValue S M)

lemma saturatedLevel_two {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα2 : S.alpha 2 = 0)
    (hα3 : S.alpha 3 = (Δ.card + 1).choose 2) :
    SaturatedLevel S Δ 2 := by
  obtain ⟨-, hsat⟩ := lem_level3 hΔ hq hα2
  obtain ⟨-, hbounds, hinj, hvalue, hcover⟩ := hsat hα3
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    simpa [offsetValue, pairValue] using hvalue M hM
  · intro M hM N hN heq
    apply hinj M hM N hN
    have hs : Depth5Bands.symSum M = Depth5Bands.symSum N := by
      dsimp [offsetValue] at heq
      omega
    rw [hs]
  · intro x hx
    obtain ⟨M, hM, hxM⟩ := hcover x (by simpa using hx)
    exact ⟨M, hM, by simpa [offsetValue, pairValue] using hxM⟩

lemma LevelOneOffsets.card_Pleft {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) : S.Pleft.card = Δ.card + 1 := by
  have hnot : S.mult ∉ Δ.image (fun d => S.mult + d) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨d, hd, heq⟩
    have hd1 := (hΔ.2.1 d hd).1
    omega
  rw [hΔ.2.2, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)]

lemma pair_min_lower {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα2 : S.alpha 2 = 0)
    (hα3 : S.alpha 3 = (Δ.card + 1).choose 2) :
    S.mult - S.rho ≤ 2 * Δ.min' (Finset.card_pos.mp (by have := hΔ.1; omega)) := by
  obtain ⟨-, hsat⟩ := lem_level3 hΔ hq hα2
  obtain ⟨-, hbounds, -⟩ := hsat hα3
  let a := Δ.min' (Finset.card_pos.mp (by have := hΔ.1; omega))
  have ha : a ∈ Δ := Δ.min'_mem _
  have hp := hbounds (offsetPair a a) (offsetPair_mem_sym ha ha)
  simpa [symSum_offsetPair, a, two_mul] using hp.1

/-- An exact stratum representation with the multiplicity removed. -/
lemma offset_rep_of_mem_gStratum {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 2 ≤ S.q) {j u x : ℕ}
    (hu : 1 ≤ u) (hx : x ∈ Depth5Gen.gStratum S S.Pleft j u) :
    ∃ M ∈ Δ.sym u, x = offsetValue S M := by
  have hxsum := Paper11.gStratum_subset_sumExact_erase S hq hu hx
  rw [Depth5Bands.sumExact_eq_image_symSum] at hxsum
  rcases Finset.mem_image.mp hxsum with ⟨N, hN, hNx⟩
  obtain ⟨M, hM, rfl⟩ := exists_offset_of_mem_Pleft_sym hΔ hN
  exact ⟨M, hM, by rw [← hNx, offsetValue_shiftSym]⟩

lemma gStratum_eq_empty_of_short {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 2 ≤ S.q) {r j u : ℕ}
    (ih : ∀ v, 2 ≤ v → v ≤ r → SaturatedLevel S Δ v)
    (hj : j = r + 2) (hu : 2 ≤ u) (hur : u ≤ r) :
    Depth5Gen.gStratum S S.Pleft j u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨M, hM, hxval⟩ := offset_rep_of_mem_gStratum hΔ hq (by omega) hx
  have hxj : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.gStratum_subset_aperyLevel hx)
  have hxu : x ∈ S.Xlevel (u + 1) := by
    rw [hxval]
    exact (ih u hu hur).1 M hM
  have heq := Section5.inLevel_unique ((S.mem_Xlevel.mp hxj).2)
    ((S.mem_Xlevel.mp hxu).2)
  omega

lemma gStratum_eq_empty_of_long {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 2 ≤ S.q) {j u : ℕ}
    (hj : j = u) (hu : 2 ≤ u)
    (hmin : S.mult - S.rho ≤
      2 * Δ.min' (Finset.card_pos.mp (by have := hΔ.1; omega))) :
    Depth5Gen.gStratum S S.Pleft j u = ∅ := by
  subst j
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨M, hM, hxval⟩ := offset_rep_of_mem_gStratum hΔ hq (by omega) hx
  let a := Δ.min' (Finset.card_pos.mp (by have := hΔ.1; omega))
  have hge0 := Depth5Gen.multiset_sum_ge_mul
    (m := (M : Multiset ℕ)) (M := a) (by
      intro d hd
      exact Δ.min'_le d ((Finset.mem_sym_iff.mp hM) d hd))
  have hge : u * a ≤ Depth5Bands.symSum M := by
    have hcard : (M : Multiset ℕ).card = u := M.2
    rw [hcard] at hge0
    exact hge0
  have h2a : 2 * a ≤ u * a := Nat.mul_le_mul_right a hu
  have hmin' : S.mult - S.rho ≤ 2 * a := by simpa [a] using hmin
  have hsum : S.mult - S.rho ≤ Depth5Bands.symSum M := by omega
  have hxj : x ∈ S.Xlevel u := Depth5Bands.aperyLevel_subset_Xlevel S u
    (Depth5Gen.gStratum_subset_aperyLevel hx)
  have hupper := ((S.mem_Xlevel.mp hxj).2).2
  have hid : u * S.mult + (S.mult - S.rho) = (u + 1) * S.mult - S.rho := by
    rw [Nat.add_mul, one_mul]
    have := S.rho_lt_mult
    omega
  rw [hxval, offsetValue] at hupper
  omega

lemma mem_aperyLevel_of_mem_Xlevel {S : NS} (hpq : S.p S.q = 0)
    (hq : 2 ≤ S.q) {j x : ℕ} (hjq : j ≤ S.q) (hx : x ∈ S.Xlevel j) :
    x ∈ Depth5Bands.aperyLevel S j := by
  by_cases hj : j = S.q
  · subst j
    rw [Depth5Bands.mem_aperyLevel_q]
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    intro hp
    have hxP : x ∈ S.Plevel S.q := by
      rw [Paper28Section2.Plevel_q_eq_Xlevel_q_filter S hq]
      exact Finset.mem_filter.mpr ⟨hx, hp⟩
    have hempty : S.Plevel S.q = ∅ := Finset.card_eq_zero.mp hpq
    rw [hempty] at hxP
    simpa using hxP
  · exact (Depth5Bands.mem_aperyLevel_of_lt (by omega)).mpr hx

/-- Induction step from degree `r` to degree `r+1`. -/
lemma saturatedLevel_succ {S : NS} {Δ : Finset ℕ} {r : ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hpq : S.p S.q = 0)
    (hr : 2 ≤ r) (hrq : r + 2 ≤ S.q)
    (ih : ∀ v, 2 ≤ v → v ≤ r → SaturatedLevel S Δ v)
    (hmin : S.mult - S.rho ≤
      2 * Δ.min' (Finset.card_pos.mp (by have := hΔ.1; omega)))
    (hα : S.alpha (r + 2) = (Δ.card + (r + 2) - 2).choose (r + 1)) :
    SaturatedLevel S Δ (r + 1) := by
  classical
  have hβ1 : Depth5Gen.gbeta S S.Pleft (r + 2) 1 = 0 := by
    by_cases hjq : r + 2 = S.q
    · rw [hjq]
      exact GeneralProfileBands.gbeta_q_one
    · rw [GeneralProfileBands.gbeta_one_eq_of_lt (by omega) (by omega)]
      exact levelOne_p_zero S hq hΔ.concentrated (by omega) (by omega)
  have hzero : ∀ u ∈ Finset.Icc 1 (r + 2), u ≠ r + 1 →
      Depth5Gen.gbeta S S.Pleft (r + 2) u = 0 := by
    intro u hu hne
    have hu' := Finset.mem_Icc.mp hu
    by_cases hu1 : u = 1
    · subst u
      exact hβ1
    have hu2 : 2 ≤ u := by omega
    by_cases hur : u ≤ r
    · unfold Depth5Gen.gbeta
      rw [gStratum_eq_empty_of_short hΔ (by omega) ih rfl hu2 hur]
      rfl
    have huu : u = r + 2 := by omega
    subst u
    unfold Depth5Gen.gbeta
    rw [gStratum_eq_empty_of_long hΔ (by omega) rfl (by omega) hmin]
    rfl
  have hsum : (∑ u ∈ Finset.Icc 1 (r + 2),
      Depth5Gen.gbeta S S.Pleft (r + 2) u) =
      Depth5Gen.gbeta S S.Pleft (r + 2) (r + 1) := by
    apply Finset.sum_eq_single (r + 1)
    · intro u hu hne
      exact hzero u hu hne
    · intro hnot
      simp at hnot
  have hαsum := GeneralProfileBands.alpha_eq_sum_gbeta_gen S
    (j := r + 2) (by omega) (by omega)
  rw [hsum] at hαsum
  have hfull0 : Depth5Gen.gbeta S S.Pleft (r + 2) (r + 1) =
      (Δ.card + (r + 2) - 2).choose (r + 1) := hαsum.symm.trans hα
  have hfull : Depth5Gen.gbeta S S.Pleft (r + 2) (r + 1) =
      (S.Pleft.card + (r + 1) - 2).choose (r + 1) := by
    rw [hΔ.card_Pleft]
    simpa only [show Δ.card + 1 + (r + 1) - 2 = Δ.card + (r + 2) - 2 by omega]
      using hfull0
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    have hNs := (mem_shiftSym_Pleft hΔ M).2 hM
    have hx := Paper11.symSum_mem_Xlevel_of_full S (by omega)
      (j := r + 2) (r := r + 1) (by omega) hfull hNs
    rwa [offsetValue_shiftSym] at hx
  · intro M hM N hN heq
    have hinj := (Paper11.full_stratum_of_gbeta_eq S (by omega)
      (j := r + 2) (r := r + 1) (by omega) hfull).2
    have heq' : shiftSym S.mult M = shiftSym S.mult N := by
      apply hinj ((mem_shiftSym_Pleft hΔ M).2 hM)
        ((mem_shiftSym_Pleft hΔ N).2 hN)
      rw [offsetValue_shiftSym, offsetValue_shiftSym]
      exact heq
    exact shiftSym_injective S.mult (r + 1) heq'
  · intro x hx
    have hxa := mem_aperyLevel_of_mem_Xlevel hpq (by omega) (by omega) hx
    obtain ⟨u, hu, hxu⟩ := GeneralProfileBands.exists_gStratum_of_aperyLevel_gen
      (j := r + 2) (x := x) (by omega) (by omega) hxa
    by_cases hut : u = r + 1
    · subst u
      have hxsum : x ∈ Section5.sumExact (S.Pleft.erase S.mult) (r + 1) := by
        rw [(Paper11.full_stratum_of_gbeta_eq S (by omega)
          (j := r + 2) (r := r + 1) (by omega) hfull).1]
        exact hxu
      rw [Depth5Bands.sumExact_eq_image_symSum] at hxsum
      rcases Finset.mem_image.mp hxsum with ⟨N, hN, hNx⟩
      obtain ⟨M, hM, rfl⟩ := exists_offset_of_mem_Pleft_sym hΔ hN
      exact ⟨M, hM, by rw [← hNx, offsetValue_shiftSym]⟩
    · have hz := hzero u hu hut
      unfold Depth5Gen.gbeta at hz
      have hempty := Finset.card_eq_zero.mp hz
      rw [hempty] at hxu
      simp at hxu

/-- All saturated degrees below the top degree. -/
lemma saturatedLevels {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hpq : S.p S.q = 0)
    (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1)) :
    ∀ r, 2 ≤ r → r ≤ S.q - 1 → SaturatedLevel S Δ r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ihr =>
      intro hr2 hrq
      have hα3 : S.alpha 3 = (Δ.card + 1).choose 2 := by
        simpa using hα 3 (by omega) (by omega)
      by_cases hr : r = 2
      · subst r
        exact saturatedLevel_two hΔ hq hα2 hα3
      have hr3 : 3 ≤ r := by omega
      have hmin := pair_min_lower hΔ hq hα2 hα3
      have ih : ∀ v, 2 ≤ v → v ≤ r - 1 → SaturatedLevel S Δ v := by
        intro v hv hvr
        exact ihr v (by omega) hv (by omega)
      have hαr : S.alpha (r - 1 + 2) =
          (Δ.card + (r - 1 + 2) - 2).choose (r - 1 + 1) := by
        simpa only [show r - 1 + 2 = r + 1 by omega,
          show r - 1 + 1 = r by omega, Nat.add_sub_cancel] using
          hα (r + 1) (by omega) (by omega)
      have hstep := saturatedLevel_succ hΔ hq hpq (r := r - 1)
        (by omega) (by omega) ih hmin hαr
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hstep

lemma sum_range_add_two (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), f k) =
      f 0 + f 1 + ∑ k ∈ Finset.range n, f (k + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  ring

lemma sum_range_add_three (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 3), f k) =
      f 0 + f 1 + f 2 + ∑ k ∈ Finset.range n, f (k + 3) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  ring

/-- Multiplicity of a saturated profile, by the hockey-stick identity. -/
lemma mult_eq_choose_saturated {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hpq : S.p S.q = 0)
    (hα1 : S.alpha 1 = Δ.card) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1)) :
    S.mult = (Δ.card + S.q - 1).choose (S.q - 1) := by
  let C : ℕ → ℕ := fun r => Δ.card.multichoose r
  have hα0 : S.alpha 0 = 1 := Paper7.alpha_zero S (by omega)
  have hdq : S.dq = S.mult := by
    have h := S.p_q_add_dq
    omega
  have hsum := Paper28Section2.dq_eq_sum_alpha S (by omega : 2 ≤ S.q)
  rw [hdq] at hsum
  have hsplitα : (∑ i ∈ Finset.range (S.q + 1), S.alpha i) =
      1 + Δ.card + ∑ k ∈ Finset.range (S.q - 2), C (k + 2) := by
    rw [show S.q + 1 = S.q - 2 + 3 by omega, sum_range_add_three]
    rw [hα0, hα1, hα2]
    have htail : (∑ k ∈ Finset.range (S.q - 2), S.alpha (k + 3)) =
        ∑ k ∈ Finset.range (S.q - 2), C (k + 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [hα (k + 3) (by omega) (by omega)]
      simp only [C, Nat.multichoose_eq]
      congr 1 <;> omega
    rw [htail]
    ring
  have hsplitC : (∑ i ∈ Finset.range S.q, C i) =
      1 + Δ.card + ∑ k ∈ Finset.range (S.q - 2), C (k + 2) := by
    rw [show S.q = S.q - 2 + 2 by omega, sum_range_add_two]
    simp [C]
  have hmult : S.mult = ∑ i ∈ Finset.range S.q, C i := by
    rw [hsum, hsplitα, hsplitC]
  have hhock := Nat.sum_range_multichoose (S.q - 1) Δ.card
  rw [show S.q - 1 + 1 = S.q by omega] at hhock
  have hsymm := Nat.choose_symm (n := Δ.card + S.q - 1) (k := Δ.card) (by omega)
  rw [hmult]
  change (∑ i ∈ Finset.range S.q, C i) = _
  calc
    (∑ i ∈ Finset.range S.q, C i) = (S.q - 1 + Δ.card).choose Δ.card := hhock
    _ = (Δ.card + S.q - 1).choose Δ.card := by
      congr 2 <;> omega
    _ = (Δ.card + S.q - 1).choose (S.q - 1) := by
      rw [← hsymm]
      congr 1 <;> omega

/-- The offsets regarded as residues modulo the multiplicity. -/
def residueOffsets (S : NS) (Δ : Finset ℕ) : Finset (ZMod S.mult) :=
  Δ.image (fun d : ℕ => (d : ZMod S.mult))

lemma card_residueOffsets {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) : (residueOffsets S Δ).card = Δ.card := by
  classical
  unfold residueOffsets
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hmod := (ZMod.natCast_eq_natCast_iff a b S.mult).mp hab
  have ham : a < S.mult := by
    have ha' := (hΔ.2.1 a ha).2
    have := S.rho_lt_mult
    omega
  have hbm : b < S.mult := by
    have hb' := (hΔ.2.1 b hb).2
    have := S.rho_lt_mult
    omega
  change a % S.mult = b % S.mult at hmod
  rwa [Nat.mod_eq_of_lt ham, Nat.mod_eq_of_lt hbm] at hmod

/-- Map a natural offset multiset into `ZMod m`. -/
def residueSym (S : NS) {r : ℕ} (M : Sym ℕ r) : Sym (ZMod S.mult) r :=
  M.map (fun d : ℕ => (d : ZMod S.mult))

lemma residueSym_mem {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) {r : ℕ} {M : Sym ℕ r}
    (hM : M ∈ Δ.sym r) : residueSym S M ∈ (residueOffsets S Δ).sym r := by
  apply Finset.mem_sym_iff.mpr
  intro z hz
  change z ∈ (M.map (fun d : ℕ => (d : ZMod S.mult)) : Multiset (ZMod S.mult)) at hz
  rcases Multiset.mem_map.mp hz with ⟨d, hd, rfl⟩
  exact Finset.mem_image.mpr ⟨d, (Finset.mem_sym_iff.mp hM) d hd, rfl⟩

lemma boundedRepSum_residueSym {S : NS} {Δ : Finset ℕ} {r : ℕ}
    (M : Sym ℕ r) (hr : r ≤ S.q - 1) (hM : residueSym S M ∈ (residueOffsets S Δ).sym r) :
    boundedRepSum (mkBoundedRep (residueSym S M) hr hM) =
      (Depth5Bands.symSum M : ZMod S.mult) := by
  change ((residueSym S M : Multiset (ZMod S.mult)).sum) = _
  unfold residueSym Depth5Bands.symSum
  rw [Sym.coe_map, ← Nat.cast_multiset_sum]

lemma cast_offsetValue {S : NS} {r : ℕ} (M : Sym ℕ r) :
    (offsetValue S M : ZMod S.mult) = (Depth5Bands.symSum M : ZMod S.mult) := by
  simp [offsetValue, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]

/-- Canonical natural lift of a residue multiset. -/
def valSym {m r : ℕ} (M : Sym (ZMod m) r) : Sym ℕ r :=
  M.map (fun z => z.val)

lemma symSum_valSym_cast {m r : ℕ} [NeZero m] (M : Sym (ZMod m) r) :
    (Depth5Bands.symSum (valSym M) : ZMod m) = (M : Multiset (ZMod m)).sum := by
  unfold Depth5Bands.symSum valSym
  rw [Sym.coe_map, Nat.cast_multiset_sum, Multiset.map_map]
  simp only [Function.comp_apply, ZMod.natCast_zmod_val, Multiset.map_id']

lemma valSym_mem {S : NS} {Δ : Finset ℕ} {r : ℕ} {M : Sym (ZMod S.mult) r}
    (hΔ : LevelOneOffsets S Δ) (hM : M ∈ (residueOffsets S Δ).sym r) : valSym M ∈ Δ.sym r := by
  letI : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  apply Finset.mem_sym_iff.mpr
  intro d hd
  change d ∈ (M.map (fun z => z.val) : Multiset ℕ) at hd
  rcases Multiset.mem_map.mp hd with ⟨z, hz, rfl⟩
  have hzA := (Finset.mem_sym_iff.mp hM) z hz
  rcases Finset.mem_image.mp hzA with ⟨a, ha, hza⟩
  have ham : a < S.mult := by
    have ha' := (hΔ.2.1 a ha).2
    have := S.rho_lt_mult
    omega
  rw [← hza, ZMod.val_natCast, Nat.mod_eq_of_lt ham]
  exact ha

lemma valSym_injective {m r : ℕ} [NeZero m] :
    Function.Injective (valSym (m := m) (r := r)) := by
  intro M N h
  have hc := congrArg (fun Q : Sym ℕ r => Q.map (fun d : ℕ => (d : ZMod m))) h
  rw [valSym, valSym, Sym.map_map, Sym.map_map] at hc
  have hcomp : ((fun d : ℕ => (d : ZMod m)) ∘ (fun z : ZMod m => z.val)) = id := by
    funext z
    exact ZMod.natCast_zmod_val z
  rw [hcomp, Sym.map_id, Sym.map_id] at hc
  exact hc

lemma sym_one_inj {M N : Sym ℕ 1}
    (h : Depth5Bands.symSum M = Depth5Bands.symSum N) : M = N := by
  obtain ⟨a, t, ht⟩ := M.exists_eq_cons_of_succ
  obtain ⟨b, u, hu⟩ := N.exists_eq_cons_of_succ
  have ht0 : t = ∅ := Sym.eq_nil_of_card_zero t
  have hu0 : u = ∅ := Sym.eq_nil_of_card_zero u
  subst t
  subst u
  rw [ht, hu] at h ⊢
  change a + (0 : Multiset ℕ).sum = b + (0 : Multiset ℕ).sum at h
  simp only [Multiset.sum_zero, add_zero] at h
  subst b
  rfl

end

end Paper15
end NumericalSemigroup

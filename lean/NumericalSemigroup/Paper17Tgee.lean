import NumericalSemigroup.Paper17Q2

set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-!
# Paper 17, `thm:tgeewitness`: an almost symmetric semigroup with `t = e`

The semigroup `S = ℕ \ G` with
`G = [1,12] ∪ {14,16,17,20,21,22,23,24,25,27,40}` is constructed explicitly
from its finite gap set.  All invariants are verified by finite checks on the
literal gap set (kernel `decide`), using only the project `NS` API.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17

noncomputable section

/-- The gap set of the genus-23 almost symmetric witness. -/
abbrev tgeeGaps : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 21, 22, 23, 24, 25, 27, 40}

/-- The numerical semigroup `ℕ \ G`. -/
noncomputable def tgeeNS : NS where
  carrier := {x | x ∉ tgeeGaps}
  zero_mem := by
    change (0 : ℕ) ∉ tgeeGaps
    decide
  add_mem := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    intro hsum
    have hsum_le : a + b ≤ 40 := by
      have : ∀ z ∈ tgeeGaps, z ≤ 40 := by decide
      exact this (a + b) hsum
    have ha_lt : a < 41 := by omega
    have hb_lt : b < 41 := by omega
    have hclosed : ∀ x ∈ Finset.range 41, ∀ y ∈ Finset.range 41,
        x ∉ tgeeGaps → y ∉ tgeeGaps → x + y ∉ tgeeGaps := by decide
    exact hclosed a (Finset.mem_range.mpr ha_lt) b (Finset.mem_range.mpr hb_lt) ha hb hsum
  finite_compl := by
    apply Set.Finite.subset (Set.finite_lt_nat 41)
    intro x hx
    change x < 41
    have hle : ∀ z ∈ tgeeGaps, z ≤ 40 := by decide
    have hxG : x ∈ tgeeGaps := by
      by_contra hnot
      exact hx hnot
    have := hle x hxG
    omega
  exists_gap := by
    refine ⟨1, ?_⟩
    simp only [Set.mem_setOf_eq, not_not]
    decide

lemma tgee_mem_iff (x : ℕ) : x ∈ tgeeNS ↔ x ∉ tgeeGaps := by
  change x ∈ tgeeNS.carrier ↔ x ∉ tgeeGaps
  rfl

lemma tgee_mult : tgeeNS.mult = 13 := by
  apply le_antisymm
  · apply tgeeNS.mult_le
    · change (13 : ℕ) ∉ tgeeGaps
      decide
    · norm_num
  · by_contra hlt
    have hlt' : tgeeNS.mult < 13 := Nat.lt_of_not_le hlt
    have hmem : tgeeNS.mult ∈ tgeeNS := tgeeNS.mult_mem
    rw [tgee_mem_iff] at hmem
    have hsmall : ∀ x ∈ Finset.range 13, 0 < x → x ∈ tgeeGaps := by decide
    exact hmem (hsmall tgeeNS.mult (Finset.mem_range.mpr hlt') tgeeNS.mult_pos)

lemma tgee_gapsFinset : tgeeNS.gapsFinset = tgeeGaps := by
  ext x
  rw [tgeeNS.mem_gapsFinset, tgee_mem_iff]
  constructor
  · intro h
    by_contra hnot
    exact h hnot
  · intro h hmem
    exact hmem h

lemma tgee_frob : tgeeNS.frob = 40 := by
  have hmem40 : (40 : ℕ) ∈ tgeeGaps := by decide
  have hle : ∀ x ∈ tgeeGaps, x ≤ 40 := by decide
  have hmax : tgeeNS.gapsFinset.max' tgeeNS.gapsFinset_nonempty = 40 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rw [tgee_gapsFinset] at hx
      exact hle x hx
    · apply Finset.le_max'
      rw [tgee_gapsFinset]
      exact hmem40
  exact hmax

lemma tgee_conductor : tgeeNS.conductor = 41 := by
  unfold NS.conductor
  rw [tgee_frob]

lemma tgee_q : tgeeNS.q = 4 := by
  unfold NS.q
  rw [tgee_conductor, tgee_mult]

lemma tgee_rho : tgeeNS.rho = 11 := by
  unfold NS.rho
  rw [tgee_q, tgee_mult, tgee_conductor]

lemma tgee_genus : tgeeNS.genus = 23 := by
  unfold NS.genus
  rw [tgee_gapsFinset]
  decide

/-- The Apéry set of the witness. -/
abbrev tgeeAperyList : Finset ℕ := {0, 53, 15, 29, 30, 18, 19, 33, 34, 35, 36, 37, 38}

lemma tgee_apery : tgeeNS.apery = tgeeAperyList := by
  have hcheck : ∀ z < 54,
      (z ∉ tgeeGaps ∧ (z < 13 ∨ z - 13 ∈ tgeeGaps)) ↔ z ∈ tgeeAperyList := by decide
  ext x
  rw [tgeeNS.mem_apery]
  unfold NS.IsApery
  rw [tgee_mult]
  constructor
  · intro hx
    have hx54 : x < 54 := by
      by_contra hge
      have hge' : 54 ≤ x := Nat.le_of_not_gt hge
      rcases hx.2 with hlt | hsub
      · omega
      · have hG : x - 13 ∈ tgeeGaps := by
          by_contra hnotG
          apply hsub
          rw [tgee_mem_iff]
          exact hnotG
        have hle : x - 13 ≤ 40 := (by decide : ∀ w ∈ tgeeGaps, w ≤ 40) _ hG
        omega
    have hxG : x ∉ tgeeGaps := by
      rw [tgee_mem_iff] at hx
      exact hx.1
    rcases hx with ⟨hxS, h13 | hsub⟩
    · exact (hcheck x hx54).mp ⟨hxG, Or.inl h13⟩
    · have hG : x - 13 ∈ tgeeGaps := by
        by_contra hnotG
        apply hsub
        rw [tgee_mem_iff]
        exact hnotG
      exact (hcheck x hx54).mp ⟨hxG, Or.inr hG⟩
  · intro hxmem
    have hx54 : x < 54 := by
      have : ∀ w ∈ tgeeAperyList, w < 54 := by decide
      exact this x hxmem
    rcases (hcheck x hx54).mpr hxmem with ⟨hxG, h13 | hG⟩
    · have hxS : x ∈ tgeeNS := by rw [tgee_mem_iff]; exact hxG
      exact ⟨hxS, Or.inl h13⟩
    · have hxS : x ∈ tgeeNS := by rw [tgee_mem_iff]; exact hxG
      refine ⟨hxS, Or.inr ?_⟩
      intro hmem
      rw [tgee_mem_iff] at hmem
      exact hmem hG

/-! ## Primitives and the type -/

/-- Explicit primitive set of the witness. -/
abbrev tgeePrimList : Finset ℕ := {13, 15, 18, 19, 29, 35}

/-- Bounded primitive test (equivalent to `NS.IsPrimitive` below 54). -/
abbrev tgeeIsPrimBounded (x : ℕ) : Prop :=
  x ∉ tgeeGaps ∧ 0 < x ∧
    ∀ y ∈ Finset.range 54, ∀ z ∈ Finset.range 54,
      y ∉ tgeeGaps → z ∉ tgeeGaps → 0 < y → 0 < z → x ≠ y + z

lemma tgee_isPrimBounded_iff {x : ℕ} (hx : x < 54) :
    tgeeNS.IsPrimitive x ↔ tgeeIsPrimBounded x := by
  unfold NS.IsPrimitive tgeeIsPrimBounded
  constructor
  · rintro ⟨hxS, hxpos, hno⟩
    refine ⟨hxS, hxpos, ?_⟩
    intro y hy z hz hyG hzG hyp hzp heq
    exact hno y z (by simpa [tgee_mem_iff] using hyG)
      (by simpa [tgee_mem_iff] using hzG) hyp hzp heq
  · rintro ⟨hxS, hxpos, hno⟩
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hyS hzS hyp hzp heq
    have hyeq : y ∉ tgeeGaps := hyS
    have hzeq : z ∉ tgeeGaps := hzS
    have hy_lt : y < 54 := by omega
    have hz_lt : z < 54 := by omega
    exact hno y (Finset.mem_range.mpr hy_lt) z (Finset.mem_range.mpr hz_lt)
      hyeq hzeq hyp hzp heq

lemma tgee_primitives : tgeeNS.primitives = tgeePrimList := by
  ext x
  constructor
  · intro hx
    have hprim := (tgeeNS.mem_primitives).mp hx
    have hlt : x < tgeeNS.conductor + tgeeNS.mult :=
      tgeeNS.primitive_lt_conductor_add_mult hprim
    rw [tgee_conductor, tgee_mult] at hlt
    have hcheck : ∀ z ∈ Finset.range 54, tgeeIsPrimBounded z ↔ z ∈ tgeePrimList := by decide
    exact (hcheck x (Finset.mem_range.mpr hlt)).mp ((tgee_isPrimBounded_iff hlt).mp hprim)
  · intro hx
    have hxlt : x < 54 := by
      have : ∀ z ∈ tgeePrimList, z < 54 := by decide
      exact this x hx
    have hcheck : ∀ z ∈ Finset.range 54, tgeeIsPrimBounded z ↔ z ∈ tgeePrimList := by decide
    exact (tgeeNS.mem_primitives).mpr
      ((tgee_isPrimBounded_iff hxlt).mpr ((hcheck x (Finset.mem_range.mpr hxlt)).mpr hx))

lemma tgee_embeddingDim : tgeeNS.embeddingDim = 6 := by
  unfold NS.embeddingDim
  rw [tgee_primitives]
  decide

lemma tgee_numPleft : tgeeNS.Pleft.card = 6 := by
  have hprim := tgee_primitives
  have hc := tgee_conductor
  unfold NS.Pleft
  rw [hprim]
  -- filter the explicit primitive list by < 41
  have hfilter : tgeePrimList.filter (fun x => x < tgeeNS.conductor) = tgeePrimList := by
    rw [hc]
    decide
  rw [hfilter]
  decide

lemma tgee_numPq : tgeeNS.p tgeeNS.q = 0 := by
  classical
  unfold NS.p NS.Plevel
  rw [tgee_q, tgee_primitives]
  have hlevel : tgeeNS.levelFinset 4 = Finset.Ico 41 54 := by
    rw [← tgee_q, tgeeNS.levelFinset_q_eq, tgee_conductor, tgee_mult]
  rw [hlevel]
  have hfilt : (Finset.Ico 41 54).filter (fun n => n ∈ tgeePrimList) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    rcases hx with ⟨⟨hlo, hhi⟩, hmem⟩
    have h2 : x = 13 ∨ x = 15 ∨ x = 18 ∨ x = 19 ∨ x = 29 ∨ x = 35 := by
      simpa [tgeePrimList, Finset.mem_insert, Finset.mem_singleton] using hmem
    omega
  rw [hfilt]
  rfl

/-! ## The type via the finite pseudo-Frobenius list -/

/-- Explicit pseudo-Frobenius set of the witness. -/
abbrev tgeePFList : Finset ℕ := {16, 17, 20, 23, 24, 40}

lemma tgee_PF : Paper16.PF tgeeNS = tgeePFList := by
  ext x
  rw [Paper16.mem_PF]
  constructor
  · rintro ⟨hxgap, hxall⟩
    have hx_le : x ≤ tgeeNS.frob := tgeeNS.le_frob hxgap
    rw [tgee_frob] at hx_le
    have hxG : x ∈ tgeeGaps := by
      by_contra hnot
      exact hxgap (by rwa [tgee_mem_iff])
    have hcheck : ∀ z ∈ Finset.range 41,
        (z ∈ tgeeGaps ∧ ∀ s ∈ Finset.range 41, s ∉ tgeeGaps → 0 < s →
          z + s ∉ tgeeGaps) ↔ z ∈ tgeePFList := by decide
    have hbounded : x ∈ tgeeGaps ∧
        ∀ s ∈ Finset.range 41, s ∉ tgeeGaps → 0 < s → x + s ∉ tgeeGaps := by
      refine ⟨hxG, ?_⟩
      intro s hslt hsG hspos
      have hsS : s ∈ tgeeNS := by rw [tgee_mem_iff]; exact hsG
      have hsumS := hxall s hsS hspos
      rw [tgee_mem_iff] at hsumS
      exact hsumS
    exact (hcheck x (Finset.mem_range.mpr (by omega))).mp hbounded
  · intro hx
    have hxG : x ∈ tgeeGaps := by
      have : ∀ z ∈ tgeePFList, z ∈ tgeeGaps := by decide
      exact this x hx
    have hx_le40 : x ≤ 40 := by
      have : ∀ z ∈ tgeePFList, z ≤ 40 := by decide
      exact this x hx
    have hcheck : ∀ z ∈ Finset.range 41,
        (z ∈ tgeeGaps ∧ ∀ s ∈ Finset.range 41, s ∉ tgeeGaps → 0 < s →
          z + s ∉ tgeeGaps) ↔ z ∈ tgeePFList := by decide
    have hbounded := (hcheck x (Finset.mem_range.mpr (by omega))).mpr hx
    refine ⟨?_, ?_⟩
    · intro hmem
      have hmem' : x ∈ tgeeNS := hmem
      rw [tgee_mem_iff] at hmem'
      exact hmem' hxG
    · intro s hsS hspos
      rw [tgee_mem_iff] at hsS
      by_cases hs41 : s < 41
      · have hsG : x + s ∉ tgeeGaps := hbounded.2 s (Finset.mem_range.mpr hs41) hsS hspos
        rw [tgee_mem_iff]
        exact hsG
      · have hsge : 41 ≤ s := Nat.le_of_not_gt hs41
        intro hsum
        have hle : x + s ≤ 40 := (by decide : ∀ w ∈ tgeeGaps, w ≤ 40) (x + s) hsum
        omega

lemma tgee_type : Paper16.type tgeeNS = 6 := by
  unfold Paper16.type
  rw [tgee_PF]
  decide

/-! ## Levels and the final witness theorem -/

lemma tgee_Xlevel0 : tgeeNS.Xlevel 0 = {0} := by
  ext x
  rw [NS.mem_Xlevel, tgee_apery]
  simp only [NS.inLevel, tgee_mult, tgee_rho,
    tgeeAperyList, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, h1, h2⟩
    omega
  · intro hx
    subst hx
    refine ⟨?_, ?_, ?_⟩ <;> decide

lemma tgee_Xlevel1 : tgeeNS.Xlevel 1 = ∅ := by
  ext x
  rw [NS.mem_Xlevel, tgee_apery]
  constructor
  · rintro ⟨hm, hlev⟩
    simp only [tgeeAperyList, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [NS.inLevel, tgee_mult, tgee_rho] at hlev
    have hfalse : False := by omega
    exact hfalse.elim
  · intro hx
    exact (Finset.notMem_empty x hx).elim

lemma tgee_Xlevel2 : tgeeNS.Xlevel 2 = {15, 18, 19} := by
  ext x
  rw [NS.mem_Xlevel, tgee_apery]
  simp only [NS.inLevel, tgee_mult, tgee_rho,
    tgeeAperyList, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, h1, h2⟩
    omega
  · intro hx
    refine ⟨?_, ?_, ?_⟩ <;> omega

lemma tgee_Xlevel3 : tgeeNS.Xlevel 3 = {29, 30, 33, 34, 35, 36, 37, 38} := by
  ext x
  rw [NS.mem_Xlevel, tgee_apery]
  simp only [NS.inLevel, tgee_mult, tgee_rho,
    tgeeAperyList, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, h1, h2⟩
    omega
  · intro hx
    refine ⟨?_, ?_, ?_⟩ <;> omega

lemma tgee_Xlevel4 : tgeeNS.Xlevel 4 = {53} := by
  ext x
  rw [NS.mem_Xlevel, tgee_apery]
  simp only [NS.inLevel, tgee_mult, tgee_rho,
    tgeeAperyList, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, h1, h2⟩
    omega
  · intro hx
    subst hx
    refine ⟨?_, ?_, ?_⟩ <;> decide

lemma tgee_alpha4 : tgeeNS.alpha tgeeNS.q = 1 := by
  have hq := tgee_q
  unfold NS.alpha
  rw [if_neg (by omega : ¬ tgeeNS.q < tgeeNS.q), if_pos rfl]
  unfold NS.XqMinusP
  rw [hq, tgee_Xlevel4, tgee_primitives]
  decide

lemma tgee_Lcard : tgeeNS.L.card = 18 := by
  classical
  unfold NS.L
  rw [tgee_conductor]
  have hfilter : (Finset.range 41).filter (fun n => n ∈ tgeeNS) =
      (Finset.range 41).filter (fun n => n ∉ tgeeGaps) := by
    apply Finset.filter_congr
    intro x hx
    exact tgee_mem_iff x
  rw [hfilter]
  decide

lemma tgee_dq : tgeeNS.dq = 13 := by
  -- dq = m - p_q = 13 - 0
  have h := tgeeNS.p_q_add_dq
  rw [tgee_numPq, tgee_mult] at h
  omega

/-- **`thm:tgeewitness`**: the genus-23 almost symmetric semigroup with
`t = e = 6` and `W₀ = W = 67`. -/
theorem thm_tgeewitness :
    IsAlmostSym tgeeNS ∧
    tgeeNS.mult = 13 ∧ tgeeNS.conductor = 41 ∧ tgeeNS.frob = 40 ∧
    tgeeNS.q = 4 ∧ tgeeNS.rho = 11 ∧ tgeeNS.embeddingDim = 6 ∧
    Paper16.type tgeeNS = 6 ∧ tgeeNS.Pleft.card = 6 ∧
    tgeeNS.p tgeeNS.q = 0 ∧ tgeeNS.L.card = 18 ∧
    (tgeeNS.Xlevel tgeeNS.q).card = 1 ∧ tgeeNS.alpha tgeeNS.q = 1 ∧
    tgeeNS.W0 = 67 ∧ tgeeNS.W = 67 := by
  have hG := tgee_gapsFinset
  have hF := tgee_frob
  have hc := tgee_conductor
  have hm := tgee_mult
  have hq := tgee_q
  have hrho := tgee_rho
  have hgen := tgee_genus
  have he := tgee_embeddingDim
  have ht := tgee_type
  have hn := tgee_numPleft
  have hpq := tgee_numPq
  have hL := tgee_Lcard
  have hdq := tgee_dq
  have hX4 : (tgeeNS.Xlevel tgeeNS.q).card = 1 := by
    rw [hq, tgee_Xlevel4]; decide
  have ha4 := tgee_alpha4
  have hW0 : tgeeNS.W0 = 67 := by
    rw [W0_eq, hn, hL, hc, hpq, hq]
    norm_num
  have hW : tgeeNS.W = 67 := by
    rw [W_eq, he, hL, hc]
    norm_num
  have halmost : IsAlmostSym tgeeNS := by
    unfold IsAlmostSym
    rw [hgen, hF, ht]
  exact ⟨halmost, hm, hc, hF, hq, hrho, he, ht, hn, hpq, hL, hX4, ha4, hW0, hW⟩

end

end Paper17
end NumericalSemigroup

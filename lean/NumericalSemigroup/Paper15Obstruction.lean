import NumericalSemigroup.Paper15LPFamily
/-!
# Paper 15: additive structure of concentrated level-one semigroups

This file proves the absorption lemma of Section `sec:formal` directly from
`NumericalSemigroup.Basic` and the existing general level API.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The data of the offset set in `IsLevelOneConcentrated`, with the
existential quantifier removed. -/
def LevelOneOffsets (S : NS) (Δ : Finset ℕ) : Prop :=
  1 ≤ Δ.card ∧
  (∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho) ∧
  S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d))

lemma LevelOneOffsets.concentrated {S : NS} {Δ : Finset ℕ}
    (h : LevelOneOffsets S Δ) : IsLevelOneConcentrated S := by
  exact ⟨Δ, h.1, h.2.1, h.2.2⟩

lemma levelOneOffsets_of_concentrated {S : NS}
    (h : IsLevelOneConcentrated S) : ∃ Δ, LevelOneOffsets S Δ := h

lemma alpha_two_eq_empty {S : NS} (hq : 2 < S.q) (hα : S.alpha 2 = 0) :
    S.Xlevel 2 = ∅ := by
  apply Finset.card_eq_zero.mp
  simpa [NS.alpha, hq] using hα

/-- Pair form of absorption.  The least Apéry representative in the residue
of `a+b` cannot have level two, and its level-one interval identifies it as
`m+(a+b)`. -/
lemma absorption_pair {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0)
    {a b : ℕ} (ha : a ∈ Δ) (hb : b ∈ Δ)
    (hs : a + b < S.mult - S.rho) : a + b ∈ Δ := by
  let s := a + b
  have hapos := (hΔ.2.1 a ha).1
  have hbpos := (hΔ.2.1 b hb).1
  have hspos : 0 < s := by dsimp [s]; omega
  have hsτ : s < S.mult - S.rho := hs
  have hsrho : s + S.rho < S.mult := Nat.lt_sub_iff_add_lt.mp hsτ
  have hsm : s < S.mult := by omega
  have hm := S.mult_pos
  have haP : S.mult + a ∈ S.Pleft := by
    rw [hΔ.2.2, Finset.mem_insert]
    exact Or.inr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hbP : S.mult + b ∈ S.Pleft := by
    rw [hΔ.2.2, Finset.mem_insert]
    exact Or.inr (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  have haS : S.mult + a ∈ S :=
    ((S.mem_primitives).1 ((S.mem_Pleft).1 haP).1).1
  have hbS : S.mult + b ∈ S :=
    ((S.mem_primitives).1 ((S.mem_Pleft).1 hbP).1).1
  let x := 2 * S.mult + s
  have hxS : x ∈ S := by
    have h := S.add_mem haS hbS
    have heq : x = (S.mult + a) + (S.mult + b) := by
      dsimp [x, s]
      ring
    rw [heq]
    exact h
  have hxmod : x % S.mult = s := by
    simp [x, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hsm]
  let r : Fin S.mult := ⟨s, hsm⟩
  let w := S.aperyRep r
  have hwS : w ∈ S := (S.aperyRep_spec r).1
  have hwmod : w % S.mult = s := S.aperyRep_mod r
  have hwle : w ≤ x := S.aperyRep_le r hxS hxmod
  have hsw : s ≤ w := S.aperyRep_ge_residue r
  have hwpos : 0 < w := by omega
  have hmw : S.mult ≤ w := by
    by_contra hnot
    have hw0 : w = 0 := S.eq_zero_of_mem_lt_mult hwS (Nat.lt_of_not_ge hnot)
    omega
  have hwupper : w < 3 * S.mult - S.rho := by
    dsimp [x] at hwle
    omega
  have hwAp : w ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
  obtain ⟨j, hjq, hj⟩ := Paper28Section2.exists_level_of_apery hwAp
  have hj1 : j = 1 := by
    have hj0 : j ≠ 0 := by
      intro hj0
      subst j
      have hu := hj.2
      simp only [zero_add, one_mul, Nat.zero_mul, Nat.zero_sub] at hu
      omega
    have hj2 : j ≠ 2 := by
      intro hj2
      subst j
      have hwX : w ∈ S.Xlevel 2 := (S.mem_Xlevel).2 ⟨hwAp, hj⟩
      have he := alpha_two_eq_empty (by omega) hα
      rw [he] at hwX
      simpa using hwX
    have hjle : j ≤ 2 := by
      by_contra hnot
      have hj3 : 3 ≤ j := by omega
      have hmul : 3 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj3
      have hlo := hj.1
      have hsub : 3 * S.mult - S.rho ≤ j * S.mult - S.rho :=
        Nat.sub_le_sub_right hmul S.rho
      omega
    omega
  subst j
  have hwX1 : w ∈ S.Xlevel 1 := (S.mem_Xlevel).2 ⟨hwAp, hj⟩
  have hw2m : w < 2 * S.mult := by
    have hu := hj.2
    omega
  have hklo : 1 ≤ w / S.mult := (Nat.le_div_iff_mul_le hm).2 (by simpa using hmw)
  have hkhi : w / S.mult < 2 := (Nat.div_lt_iff_lt_mul hm).2 hw2m
  have hrep := S.aperyRep_eq_residue_add_mul r
  have hweq : w = S.mult + s := by
    dsimp [w, r] at hrep ⊢
    have hk : w / S.mult = 1 := by omega
    rw [hk] at hrep
    omega
  have hwP : w ∈ S.Pleft := Depth5Gen.Xlevel_one_subset_Pleft (by omega) hwX1
  rw [hweq, hΔ.2.2, Finset.mem_insert] at hwP
  rcases hwP with heq | him
  · omega
  · rcases Finset.mem_image.mp him with ⟨d, hd, heq⟩
    have hds : d = s := by omega
    simpa [hds, s] using hd

/-- **Lemma `lem:absorption`.**  If `α₂=0`, every nonempty list of elements
of `Δ` whose sum is below `τ=m-ρ` has its sum in `Δ`. -/
theorem lem_absorption {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0)
    (l : List ℕ) (hl : 1 ≤ l.length) (hd : ∀ d ∈ l, d ∈ Δ)
    (hs : l.sum < S.mult - S.rho) : l.sum ∈ Δ := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
      by_cases ht : t = []
      · subst t
        simpa using hd a (by simp)
      · have hlen : 1 ≤ t.length := List.length_pos_iff_ne_nil.mpr ht
        have hsumt : t.sum < S.mult - S.rho := by
          simp only [List.sum_cons] at hs
          omega
        have htΔ : t.sum ∈ Δ := ih hlen (fun d h => hd d (by simp [h])) hsumt
        have haΔ : a ∈ Δ := hd a (by simp)
        have hp := absorption_pair hΔ hq hα haΔ htΔ (by
          simp only [List.sum_cons] at hs
          exact hs)
        simpa using hp

/-- The same absorption lemma starting from the packaged concentration
predicate. -/
theorem lem_absorption_of_concentrated {S : NS}
    (hcone : IsLevelOneConcentrated S) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0) :
    ∃ Δ, LevelOneOffsets S Δ ∧
      ∀ (l : List ℕ), 1 ≤ l.length → (∀ d ∈ l, d ∈ Δ) →
        l.sum < S.mult - S.rho → l.sum ∈ Δ := by
  rcases hcone with ⟨Δ, hΔ⟩
  exact ⟨Δ, hΔ, fun l => lem_absorption hΔ hq hα l⟩


lemma levelOnePleft_eq_firstLevelPrims {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) :
    S.Pleft = Section5.firstLevelPrims S := by
  have hP1 := levelOne_Plevel_one_eq_Pleft S hq hΔ.concentrated
  ext x
  constructor
  · intro hx
    have hxP1 : x ∈ S.Plevel 1 := by rw [hP1]; exact hx
    rw [GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one] at hxP1
    exact hxP1
  · intro hx
    rw [Section5.firstLevelPrims, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · rw [hΔ.2.2]
      exact Finset.mem_insert_self _ _
    · exact Depth5Gen.Xlevel_one_subset_Pleft (by omega) hx

lemma offset_of_mem_Xlevel_one {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) {u : ℕ}
    (hu : u ∈ S.Xlevel 1) : ∃ d ∈ Δ, u = S.mult + d := by
  have huP := Depth5Gen.Xlevel_one_subset_Pleft (by omega) hu
  rw [hΔ.2.2, Finset.mem_insert] at huP
  rcases huP with hum | him
  · exfalso
    exact GeneralQ4Reductions.mult_not_mem_Xlevel_one S (hum ▸ hu)
  · rcases Finset.mem_image.mp him with ⟨d, hd, heq⟩
    exact ⟨d, hd, heq.symm⟩

/-- An unordered pair with repetition, as used in the level-three count. -/
def offsetPair (a b : ℕ) : Sym ℕ 2 := a ::ₛ b ::ₛ Sym.nil

lemma symSum_offsetPair (a b : ℕ) :
    Depth5Bands.symSum (offsetPair a b) = a + b := by
  simp [offsetPair, Depth5Bands.symSum, Sym.coe_cons]

lemma offsetPair_mem_sym {Δ : Finset ℕ} {a b : ℕ}
    (ha : a ∈ Δ) (hb : b ∈ Δ) : offsetPair a b ∈ Δ.sym 2 := by
  rw [Finset.mem_sym_iff]
  intro d hd
  simp [offsetPair] at hd
  rcases hd with rfl | rfl
  · exact ha
  · exact hb

/-- The absorbed pair multisets in `lem:level3`. -/
noncomputable def absorbedPairs (S : NS) (Δ : Finset ℕ) : Finset (Sym ℕ 2) := by
  classical
  exact (Δ.sym 2).filter (fun M => Depth5Bands.symSum M < S.mult - S.rho)

/-- The nonabsorbed pair multisets, the witness capacity for level three. -/
noncomputable def nonabsorbedPairs (S : NS) (Δ : Finset ℕ) : Finset (Sym ℕ 2) := by
  classical
  exact (Δ.sym 2).filter (fun M => S.mult - S.rho ≤ Depth5Bands.symSum M)

lemma card_absorbed_add_nonabsorbed (S : NS) (Δ : Finset ℕ) :
    (absorbedPairs S Δ).card + (nonabsorbedPairs S Δ).card =
      (Δ.card + 1).choose 2 := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Δ.sym 2) (fun M => Depth5Bands.symSum M < S.mult - S.rho)
  have hc : (Δ.sym 2).card = (Δ.card + 1).choose 2 := by
    have hc0 := Depth5Bands.card_sym Δ 2
    have harith : Δ.card + 2 - 1 = Δ.card + 1 := by omega
    rw [harith] at hc0
    exact hc0
  rw [← hc]
  simpa only [absorbedPairs, nonabsorbedPairs, not_lt] using h


lemma level3_pair_rep {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0)
    {x : ℕ} (hx : x ∈ S.Xlevel 3) :
    ∃ M ∈ Δ.sym 2,
      S.mult - S.rho ≤ Depth5Bands.symSum M ∧
      Depth5Bands.symSum M < (S.mult - S.rho) + S.mult ∧
      x = 2 * S.mult + Depth5Bands.symSum M := by
  have hconc := levelOnePleft_eq_firstLevelPrims hΔ hq
  have hnon : x ∉ S.primitives :=
    Depth5Bands.not_primitive_of_aperyLevel_lt_q hconc (by omega) (by omega) hx
  obtain ⟨r, hr2, hr3, hxr⟩ := Depth5Bands.exists_exact_X1 hconc (by omega) hx hnon
  have hr : r = 2 ∨ r = 3 := by omega
  have hlev := ((S.mem_Xlevel).1 hx).2
  have hrho := S.rho_lt_mult
  rcases hr with rfl | rfl
  · rw [show 2 = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    rcases hxr with ⟨y, hy, a, ha, hxy⟩
    have hyX := Section5.mem_sumExact_one.mp hy
    obtain ⟨d, hd, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hyX
    obtain ⟨e, he, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst x
    refine ⟨offsetPair d e, offsetPair_mem_sym hd he, ?_, ?_, ?_⟩
    · rw [symSum_offsetPair]
      dsimp [NS.inLevel] at hlev
      omega
    · rw [symSum_offsetPair]
      dsimp [NS.inLevel] at hlev
      omega
    · rw [symSum_offsetPair]
      ring
  · exfalso
    rw [show 3 = 2 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    rcases hxr with ⟨y, hy, a, ha, hxy⟩
    rw [show 2 = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hy
    rcases hy with ⟨z, hz, b, hb, hyz⟩
    have hzX := Section5.mem_sumExact_one.mp hz
    obtain ⟨d, hd, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hzX
    obtain ⟨e, he, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hb
    obtain ⟨f, hf, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst x
    subst y
    have hsτ : d + e + f < S.mult - S.rho := by
      dsimp [NS.inLevel] at hlev
      omega
    have hsΔ : d + e + f ∈ Δ := by
      have h := lem_absorption hΔ hq hα [d, e, f] (by norm_num)
        (by
          intro g hg
          simp only [List.mem_cons, List.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl | hg
          · exact hd
          · exact he
          · exact hf
          · simp at hg)
        (by simpa [Nat.add_assoc] using hsτ)
      simpa [Nat.add_assoc] using h
    have hmsS : S.mult + (d + e + f) ∈ S := by
      have hP : S.mult + (d + e + f) ∈ S.Pleft := by
        rw [hΔ.2.2, Finset.mem_insert]
        exact Or.inr (Finset.mem_image.mpr ⟨d + e + f, hsΔ, rfl⟩)
      exact ((S.mem_primitives).1 ((S.mem_Pleft).1 hP).1).1
    have hxAp := (S.mem_apery).1 ((S.mem_Xlevel).1 hx).1
    have hxm : ((S.mult + d) + (S.mult + e)) + (S.mult + f) - S.mult ∈ S := by
      have hadd := S.add_mem hmsS S.mult_mem
      have heq : ((S.mult + d) + (S.mult + e)) + (S.mult + f) - S.mult =
          S.mult + (d + e + f) + S.mult := by
        ring_nf
        omega
      rw [heq]
      exact hadd
    exact (hxAp.2.resolve_left (by omega)) hxm


/-- The level-three element associated with a pair multiset. -/
def pairValue (S : NS) {r : ℕ} (M : Sym ℕ r) : ℕ :=
  2 * S.mult + Depth5Bands.symSum M

lemma Xlevel_three_subset_pairImage {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0) :
    S.Xlevel 3 ⊆ (nonabsorbedPairs S Δ).image (pairValue S) := by
  intro x hx
  obtain ⟨M, hM, hτ, hup, rfl⟩ := level3_pair_rep hΔ hq hα hx
  exact Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨hM, hτ⟩, rfl⟩

lemma apery_eq_of_mod_eq {S : NS} {x y : ℕ}
    (hx : x ∈ S.apery) (hy : y ∈ S.apery)
    (hmod : x % S.mult = y % S.mult) : x = y := by
  let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  obtain ⟨z, hz, huniq⟩ := S.apery_one_per_residue r
  have hxz : x = z := huniq x ⟨hx, rfl⟩
  have hyz : y = z := huniq y ⟨hy, hmod.symm⟩
  exact hxz.trans hyz.symm

/-- The upper-bound part of **Lemma `lem:level3`**. -/
theorem lem_level3_bound {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0) :
    S.alpha 3 ≤ (Δ.card + 1).choose 2 - (absorbedPairs S Δ).card := by
  have hsub := Xlevel_three_subset_pairImage hΔ hq hα
  have hcard : (S.Xlevel 3).card ≤ (nonabsorbedPairs S Δ).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hpartition := card_absorbed_add_nonabsorbed S Δ
  have hnon : (nonabsorbedPairs S Δ).card =
      (Δ.card + 1).choose 2 - (absorbedPairs S Δ).card := by omega
  have hα3 : S.alpha 3 = (S.Xlevel 3).card := by
    simp [NS.alpha, show 3 < S.q by omega]
  rw [hα3, ← hnon]
  exact hcard

/-- **Lemma `lem:level3`**, including the saturation consequences when
`α₃=C₂`.  The last three clauses say that pair sums are distinct modulo `m`
and are exactly the level-three Apéry residues. -/
theorem lem_level3 {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hα : S.alpha 2 = 0) :
    S.alpha 3 ≤ (Δ.card + 1).choose 2 - (absorbedPairs S Δ).card ∧
    (S.alpha 3 = (Δ.card + 1).choose 2 →
      (absorbedPairs S Δ).card = 0 ∧
      (∀ M ∈ Δ.sym 2,
        S.mult - S.rho ≤ Depth5Bands.symSum M ∧
        Depth5Bands.symSum M < (S.mult - S.rho) + S.mult) ∧
      (∀ M ∈ Δ.sym 2, ∀ N ∈ Δ.sym 2,
        Depth5Bands.symSum M % S.mult = Depth5Bands.symSum N % S.mult → M = N) ∧
      (∀ M ∈ Δ.sym 2, pairValue S M ∈ S.Xlevel 3) ∧
      (∀ x ∈ S.Xlevel 3, ∃ M ∈ Δ.sym 2, x = pairValue S M)) := by
  refine ⟨lem_level3_bound hΔ hq hα, ?_⟩
  intro heq
  have hsub := Xlevel_three_subset_pairImage hΔ hq hα
  have hpartition := card_absorbed_add_nonabsorbed S Δ
  have hα3 : S.alpha 3 = (S.Xlevel 3).card := by
    simp [NS.alpha, show 3 < S.q by omega]
  have hXcard : (S.Xlevel 3).card = (Δ.card + 1).choose 2 := by
    rw [← hα3]
    exact heq
  have hcard : (S.Xlevel 3).card ≤ (nonabsorbedPairs S Δ).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hnoncard : (nonabsorbedPairs S Δ).card = (Δ.card + 1).choose 2 := by
    omega
  have hPabs : (absorbedPairs S Δ).card = 0 := by omega
  have hsymcard : (Δ.sym 2).card = (Δ.card + 1).choose 2 := by
    have hc0 := Depth5Bands.card_sym Δ 2
    have harith : Δ.card + 2 - 1 = Δ.card + 1 := by omega
    rw [harith] at hc0
    exact hc0
  have hGsym : nonabsorbedPairs S Δ = Δ.sym 2 := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    change (Δ.sym 2).card ≤ (nonabsorbedPairs S Δ).card
    rw [hsymcard, hnoncard]
  have hImageEq : S.Xlevel 3 = (nonabsorbedPairs S Δ).image (pairValue S) := by
    apply Finset.eq_of_subset_of_card_le hsub
    calc
      ((nonabsorbedPairs S Δ).image (pairValue S)).card ≤
          (nonabsorbedPairs S Δ).card := Finset.card_image_le
      _ = (Δ.card + 1).choose 2 := hnoncard
      _ = (S.Xlevel 3).card := hXcard.symm
  have hImageCard : ((nonabsorbedPairs S Δ).image (pairValue S)).card =
      (nonabsorbedPairs S Δ).card := by
    rw [← hImageEq, hXcard, hnoncard]
  have hinj : Set.InjOn (fun M : Sym ℕ 2 => pairValue S M)
      (↑(nonabsorbedPairs S Δ) : Set (Sym ℕ 2)) :=
    Finset.card_image_iff.mp hImageCard
  have hvalue : ∀ M ∈ Δ.sym 2, pairValue S M ∈ S.Xlevel 3 := by
    intro M hM
    have hMG : M ∈ nonabsorbedPairs S Δ := by rw [hGsym]; exact hM
    rw [hImageEq]
    exact Finset.mem_image.mpr ⟨M, hMG, rfl⟩
  refine ⟨hPabs, ?_, ?_, hvalue, ?_⟩
  · intro M hM
    have hMG : M ∈ nonabsorbedPairs S Δ := by rw [hGsym]; exact hM
    have hlo := (Finset.mem_filter.mp hMG).2
    have hlev := ((S.mem_Xlevel).1 (hvalue M hM)).2
    refine ⟨hlo, ?_⟩
    dsimp [NS.inLevel, pairValue] at hlev
    have hrho := S.rho_lt_mult
    omega
  · intro M hM N hN hmod
    have hMG : M ∈ nonabsorbedPairs S Δ := by rw [hGsym]; exact hM
    have hNG : N ∈ nonabsorbedPairs S Δ := by rw [hGsym]; exact hN
    have hvmod : pairValue S M % S.mult = pairValue S N % S.mult := by
      simp [pairValue, Nat.add_mod, Nat.mul_mod, hmod]
    have hveq : pairValue S M = pairValue S N := apery_eq_of_mod_eq
      ((S.mem_Xlevel).1 (hvalue M hM)).1 ((S.mem_Xlevel).1 (hvalue N hN)).1 hvmod
    exact hinj hMG hNG hveq
  · intro x hx
    obtain ⟨M, hM, hlo, hup, hxM⟩ := level3_pair_rep hΔ hq hα hx
    exact ⟨M, hM, hxM⟩

end
end Paper15
end NumericalSemigroup

import NumericalSemigroup.Paper15Obstruction
/-!
# Paper 15: the level-three witness capacity

The proof uses the residue Apéry table `Paper9.aperyW` and its Kunz
coordinates.  A level-three decomposable Apéry element is covered either by
an unordered pair of coordinate-one residues or by a coordinate-one and a
low coordinate-two residue.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

lemma apery_residue_pos {S : NS} {x : ℕ} (hx : x ∈ S.apery) (hxpos : 0 < x) :
    1 ≤ x % S.mult := by
  by_contra h
  have hz : x % S.mult = 0 := by omega
  have hid := Paper9.aperyW_mod_eq_of_mem_apery hx
  rw [hz, Paper9.aperyW_zero] at hid
  omega

/-- Level of a nonzero Apéry table entry in terms of its Kunz coordinate. -/
lemma level_aperyW (S : NS) {r : ℕ} (hr : r < S.mult) :
    Paper28Section2.levelOf S (Paper9.aperyW S r) =
      Paper9.kunzK S r + if r < S.mult - S.rho then 0 else 1 := by
  unfold Paper28Section2.levelOf
  rw [Paper9.aperyW_eq_residue_add_mul_kunzK hr]
  have hm := S.mult_pos
  rw [show r + S.mult * Paper9.kunzK S r + S.rho =
      S.mult * Paper9.kunzK S r + (r + S.rho) by ring,
    Nat.mul_add_div hm]
  by_cases hlow : r < S.mult - S.rho
  · have hlt : r + S.rho < S.mult := by omega
    rw [if_pos hlow]
    have hz : (r + S.rho) / S.mult = 0 := by
      apply Nat.div_eq_of_lt_le (by omega)
      simpa using hlt
    rw [hz]
  · have hrho := S.rho_lt_mult
    have hone : (r + S.rho) / S.mult = 1 := by
      apply Nat.div_eq_of_lt_le (by omega)
      omega
    rw [if_neg hlow, hone]

/-- Residues of Kunz coordinate one (the paper's `X₁` index set). -/
noncomputable def KunzOne (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range S.mult).filter (fun r => 1 ≤ r ∧ Paper9.kunzK S r = 1)

/-- Low residues of Kunz coordinate two (the paper's `A₂`). -/
noncomputable def KunzTwoLow (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range (S.mult - S.rho)).filter
    (fun r => 1 ≤ r ∧ Paper9.kunzK S r = 2)

/-- Sum of the two Apéry table entries indexed by a symmetric pair. -/
def aperyPairSum (S : NS) {r : ℕ} (M : Sym ℕ r) : ℕ :=
  ((M : Multiset ℕ).map (Paper9.aperyW S)).sum

lemma aperyPairSum_pair (S : NS) (a b : ℕ) :
    aperyPairSum S (offsetPair a b) = Paper9.aperyW S a + Paper9.aperyW S b := by
  simp [aperyPairSum, offsetPair, Sym.coe_cons]

lemma level3_residue_decomposition {S : NS}
    (hq : 4 ≤ S.q) (hp3 : S.p 3 = 0) {x : ℕ} (hx : x ∈ S.Xlevel 3) :
    (∃ M ∈ KunzOne S |>.sym 2, x = aperyPairSum S M) ∨
    (∃ a ∈ KunzOne S, ∃ b ∈ KunzTwoLow S,
      x = Paper9.aperyW S a + Paper9.aperyW S b) := by
  have hx' := (S.mem_Xlevel).1 hx
  have hxAp := hx'.1
  have hxS := (S.mem_apery).1 hxAp |>.1
  have hlev := hx'.2
  have hm := S.mult_pos
  have hrho := S.rho_lt_mult
  have hxpos : 0 < x := by
    have hlo := hlev.1
    omega
  have hxnon : x ∉ S.primitives := by
    intro hp
    have hxP : x ∈ S.Plevel 3 := (S.mem_Plevel).2 ⟨hxS, hlev, hp⟩
    have he : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
    rw [he] at hxP
    simpa using hxP
  have hxnon' : ¬ S.IsPrimitive x := fun h => hxnon ((S.mem_primitives).2 h)
  have hxD : x ∈ Paper7.Dset S :=
    (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2 hxnon'
  let r := x % S.mult
  have hrm : r < S.mult := Nat.mod_lt x hm
  have hr1 : 1 ≤ r := apery_residue_pos hxAp hxpos
  have hxW : Paper9.aperyW S r = x := Paper9.aperyW_mod_eq_of_mem_apery hxAp
  have hrD : r ∈ Paper9.decomposableResidues S := by
    rw [Paper9.mem_decomposableResidues]
    exact ⟨hr1, hrm, hxW.symm ▸ hxD⟩
  obtain ⟨⟨i, j⟩, hi1, hij, hjm, hsum⟩ := Paper9.exists_ordered_apery_witness hrD
  have him : i < S.mult := lt_of_le_of_lt hij hjm
  have hj1 : 1 ≤ j := by omega
  have hsumx : Paper9.aperyW S i + Paper9.aperyW S j = x := hsum.trans hxW
  have hmodr : r = (i + j) % S.mult := by
    calc
      r = Paper9.aperyW S r % S.mult := (Paper9.aperyW_mod hrm).symm
      _ = (Paper9.aperyW S i + Paper9.aperyW S j) % S.mult := by rw [hsum]
      _ = (i + j) % S.mult := by
        simp [Nat.add_mod, Paper9.aperyW_mod him, Paper9.aperyW_mod hjm]
  let δ := if S.mult ≤ i + j then 1 else 0
  have hres : i + j = r + δ * S.mult := by
    by_cases hw : S.mult ≤ i + j
    · have hlt : i + j < 2 * S.mult := by omega
      have hmod : (i + j) % S.mult = i + j - S.mult := by
        rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
      rw [hmodr, hmod]
      simp [δ, hw]
    · have hlt : i + j < S.mult := by omega
      rw [hmodr, Nat.mod_eq_of_lt hlt]
      simp [δ, hw]
  let ki := Paper9.kunzK S i
  let kj := Paper9.kunzK S j
  let kr := Paper9.kunzK S r
  have hki : 1 ≤ ki := Paper9.kunzK_pos_of_pos hi1 him
  have hkj : 1 ≤ kj := Paper9.kunzK_pos_of_pos hj1 hjm
  have hcoord : kr = ki + kj + δ := by
    have hsum0 := hsumx
    rw [← hxW, Paper9.aperyW_eq_residue_add_mul_kunzK him,
      Paper9.aperyW_eq_residue_add_mul_kunzK hjm,
      Paper9.aperyW_eq_residue_add_mul_kunzK hrm] at hsum0
    change i + S.mult * ki + (j + S.mult * kj) = r + S.mult * kr at hsum0
    have hmul : S.mult * kr = S.mult * (ki + kj + δ) := by
      nlinarith [hres, hsum0]
    exact Nat.eq_of_mul_eq_mul_left hm hmul
  have hlevel : kr + (if r < S.mult - S.rho then 0 else 1) = 3 := by
    have hl := (Paper28Section2.inLevel_iff_levelOf S 3 x).1 hlev
    rw [← hxW, level_aperyW S hrm] at hl
    exact hl
  have hδ : δ = 0 ∨ δ = 1 := by
    dsimp [δ]
    split_ifs <;> simp
  by_cases h11 : ki = 1 ∧ kj = 1
  · left
    refine ⟨offsetPair i j, ?_, ?_⟩
    · rw [Finset.mem_sym_iff]
      intro a ha
      simp [offsetPair] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hi1, h11.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj1, h11.2⟩
    · rw [aperyPairSum_pair]
      exact hsumx.symm
  · right
    have hkijs : 3 ≤ ki + kj := by
      by_contra hnot
      apply h11
      constructor <;> omega
    have hkr3 : kr = 3 := by
      by_cases hlow : r < S.mult - S.rho
      · simp [hlow] at hlevel
        exact hlevel
      · simp [hlow] at hlevel
        rcases hδ with hδ0 | hδ1 <;> omega
    have hlow : r < S.mult - S.rho := by
      by_contra hnot
      simp [hnot] at hlevel
      omega
    have hδ0 : δ = 0 := by
      rcases hδ with h | h
      · exact h
      · omega
    have hres0 : i + j = r := by
      rw [hδ0] at hres
      simpa using hres
    have hir : i < r := by omega
    have hjr : j < r := by omega
    have htypes : (ki = 1 ∧ kj = 2) ∨ (ki = 2 ∧ kj = 1) := by
      have hkile : ki ≤ 2 := by omega
      have hkjle : kj ≤ 2 := by omega
      omega
    rcases htypes with ht | ht
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hi1, ht.1⟩,
        j, ?_, hsumx.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj1, ht.2⟩
    · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj1, ht.2⟩,
        i, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi1, ht.1⟩
      · rw [Nat.add_comm]
        exact hsumx.symm


/-- All level-three elements arising from two coordinate-one residues. -/
noncomputable def level3PairImage (S : NS) : Finset ℕ :=
  ((KunzOne S).sym 2).image (aperyPairSum S)

/-- All level-three elements arising from a coordinate-one residue and a low
coordinate-two residue. -/
noncomputable def level3MixedImage (S : NS) : Finset ℕ :=
  ((KunzOne S).product (KunzTwoLow S)).image
    (fun p => Paper9.aperyW S p.1 + Paper9.aperyW S p.2)

lemma Xlevel_three_subset_witnessImages {S : NS}
    (hq : 4 ≤ S.q) (hp3 : S.p 3 = 0) :
    S.Xlevel 3 ⊆ level3PairImage S ∪ level3MixedImage S := by
  intro x hx
  rcases level3_residue_decomposition hq hp3 hx with h | h
  · rcases h with ⟨M, hM, hxM⟩
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨M, hM, hxM.symm⟩
  · rcases h with ⟨a, ha, b, hb, hxab⟩
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hxab.symm⟩

/-- The first, witness-set form of **Proposition `prop:level3capacity`**. -/
theorem prop_level3capacity_first {S : NS}
    (hq : 4 ≤ S.q) (hp3 : S.p 3 = 0) :
    S.alpha 3 ≤ ((KunzOne S).card + 1).choose 2 +
      (KunzOne S).card * (KunzTwoLow S).card := by
  have hsub := Xlevel_three_subset_witnessImages hq hp3
  have hα3 : S.alpha 3 = (S.Xlevel 3).card := by
    simp [NS.alpha, show 3 < S.q by omega]
  rw [hα3]
  calc
    (S.Xlevel 3).card ≤ (level3PairImage S ∪ level3MixedImage S).card :=
      Finset.card_le_card hsub
    _ ≤ (level3PairImage S).card + (level3MixedImage S).card :=
      Finset.card_union_le _ _
    _ ≤ ((KunzOne S).sym 2).card +
        ((KunzOne S).product (KunzTwoLow S)).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = ((KunzOne S).card + 1).choose 2 +
        (KunzOne S).card * (KunzTwoLow S).card := by
      change ((KunzOne S).sym 2).card +
        ((KunzOne S) ×ˢ (KunzTwoLow S)).card = _
      rw [Finset.card_product, Depth5Bands.card_sym]
      have hn : (KunzOne S).card + 2 - 1 = (KunzOne S).card + 1 := by omega
      rw [hn]


/-- Nonzero residues whose Apéry table entry has level `j`. -/
noncomputable def ResidueLevel (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range S.mult).filter (fun r =>
    1 ≤ r ∧ Paper28Section2.levelOf S (Paper9.aperyW S r) = j)

/-- High coordinate-one residues; this is the paper's `b₁` set. -/
noncomputable def KunzOneHigh (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range S.mult).filter (fun r =>
    S.mult - S.rho ≤ r ∧ 1 ≤ r ∧ Paper9.kunzK S r = 1)

lemma Xlevel_eq_image_residueLevel {S : NS} {j : ℕ} (hj : 1 ≤ j) :
    S.Xlevel j = (ResidueLevel S j).image (Paper9.aperyW S) := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    have hxS := (S.mem_apery).1 hx'.1 |>.1
    have hlo := hx'.2.1
    have hmul : 1 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj
    have hrho := S.rho_lt_mult
    have hxpos : 0 < x := by omega
    have hrm : x % S.mult < S.mult := Nat.mod_lt x S.mult_pos
    have hr1 := apery_residue_pos hx'.1 hxpos
    have hW := Paper9.aperyW_mod_eq_of_mem_apery hx'.1
    refine Finset.mem_image.mpr ⟨x % S.mult, ?_, hW⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hr1, ?_⟩
    rw [hW]
    exact (Paper28Section2.inLevel_iff_levelOf S j x).1 hx'.2
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    rcases Finset.mem_filter.mp hr with ⟨hrm, hr1, hlev⟩
    exact (S.mem_Xlevel).2 ⟨Paper9.aperyW_apery (Finset.mem_range.mp hrm),
      (Paper28Section2.inLevel_iff_levelOf S _ _).2 hlev⟩

lemma alpha_eq_card_residueLevel {S : NS} {j : ℕ}
    (hj : 1 ≤ j) (hjq : j < S.q) :
    S.alpha j = (ResidueLevel S j).card := by
  rw [S.alpha_eq_card_Xlevel hjq, Xlevel_eq_image_residueLevel hj]
  apply Finset.card_image_of_injOn
  intro r hr s hs heq
  have hrm := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hsm := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  calc
    r = Paper9.aperyW S r % S.mult := (Paper9.aperyW_mod hrm).symm
    _ = Paper9.aperyW S s % S.mult := by rw [heq]
    _ = s := Paper9.aperyW_mod hsm

lemma KunzOne_eq_levelOne_union_high (S : NS) :
    KunzOne S = ResidueLevel S 1 ∪ KunzOneHigh S := by
  ext r
  constructor
  · intro hr
    rcases Finset.mem_filter.mp hr with ⟨hrm, hr1, hk⟩
    by_cases hlow : r < S.mult - S.rho
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hrm, hr1, ?_⟩
      rw [level_aperyW S (Finset.mem_range.mp hrm), if_pos hlow, hk]
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hrm, by omega, hr1, hk⟩
  · intro hr
    rcases Finset.mem_union.mp hr with hr | hr
    · rcases Finset.mem_filter.mp hr with ⟨hrm, hr1, hlev⟩
      rw [level_aperyW S (Finset.mem_range.mp hrm)] at hlev
      have hkpos := Paper9.kunzK_pos_of_pos hr1 (Finset.mem_range.mp hrm)
      have hk : Paper9.kunzK S r = 1 := by
        by_cases hlow : r < S.mult - S.rho
        · simp [hlow] at hlev
          exact hlev
        · simp [hlow] at hlev
          omega
      exact Finset.mem_filter.mpr ⟨hrm, hr1, hk⟩
    · rcases Finset.mem_filter.mp hr with ⟨hrm, hhigh, hr1, hk⟩
      exact Finset.mem_filter.mpr ⟨hrm, hr1, hk⟩

lemma disjoint_levelOne_high (S : NS) :
    Disjoint (ResidueLevel S 1) (KunzOneHigh S) := by
  rw [Finset.disjoint_left]
  intro r hr hh
  rcases Finset.mem_filter.mp hr with ⟨hrm, hr1, hlev⟩
  rcases Finset.mem_filter.mp hh with ⟨-, hhigh, -, -⟩
  rw [level_aperyW S (Finset.mem_range.mp hrm)] at hlev
  have hkpos := Paper9.kunzK_pos_of_pos hr1 (Finset.mem_range.mp hrm)
  have hlow : r < S.mult - S.rho := by
    by_contra hnot
    simp [hnot] at hlev
    omega
  omega

lemma card_KunzOne {S : NS} (hq : 4 ≤ S.q) :
    (KunzOne S).card = S.alpha 1 + (KunzOneHigh S).card := by
  rw [KunzOne_eq_levelOne_union_high,
    Finset.card_union_of_disjoint (disjoint_levelOne_high S),
    ← alpha_eq_card_residueLevel (by omega : 1 ≤ 1) (by omega : 1 < S.q)]

lemma ResidueLevel_two_eq_low_union_high (S : NS) :
    ResidueLevel S 2 = KunzTwoLow S ∪ KunzOneHigh S := by
  ext r
  constructor
  · intro hr
    rcases Finset.mem_filter.mp hr with ⟨hrm, hr1, hlev⟩
    rw [level_aperyW S (Finset.mem_range.mp hrm)] at hlev
    have hkpos := Paper9.kunzK_pos_of_pos hr1 (Finset.mem_range.mp hrm)
    by_cases hlow : r < S.mult - S.rho
    · apply Finset.mem_union_left
      simp [hlow] at hlev
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlow, hr1, hlev⟩
    · apply Finset.mem_union_right
      simp [hlow] at hlev
      exact Finset.mem_filter.mpr ⟨hrm, by omega, hr1, by omega⟩
  · intro hr
    rcases Finset.mem_union.mp hr with hr | hr
    · rcases Finset.mem_filter.mp hr with ⟨hrlow, hr1, hk⟩
      have hlow : r < S.mult - S.rho := Finset.mem_range.mp hrlow
      have hrm : r < S.mult := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hr1, ?_⟩
      rw [level_aperyW S hrm, if_pos hlow, hk]
    · rcases Finset.mem_filter.mp hr with ⟨hrm, hhigh, hr1, hk⟩
      have hlow : ¬ r < S.mult - S.rho := by omega
      refine Finset.mem_filter.mpr ⟨hrm, hr1, ?_⟩
      rw [level_aperyW S (Finset.mem_range.mp hrm), if_neg hlow, hk]

lemma disjoint_twoLow_high (S : NS) :
    Disjoint (KunzTwoLow S) (KunzOneHigh S) := by
  rw [Finset.disjoint_left]
  intro r hr hh
  have hlow := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hhigh := (Finset.mem_filter.mp hh).2.1
  omega

lemma alpha_two_eq_twoLow_add_high {S : NS} (hq : 4 ≤ S.q) :
    S.alpha 2 = (KunzTwoLow S).card + (KunzOneHigh S).card := by
  rw [alpha_eq_card_residueLevel (by omega : 1 ≤ 2) (by omega : 2 < S.q),
    ResidueLevel_two_eq_low_union_high,
    Finset.card_union_of_disjoint (disjoint_twoLow_high S)]

/-- **Proposition `prop:level3capacity`**, in both equivalent forms from the
paper. -/
theorem prop_level3capacity {S : NS}
    (hq : 4 ≤ S.q) (hp3 : S.p 3 = 0) :
    S.alpha 3 ≤ ((KunzOne S).card + 1).choose 2 +
        (KunzOne S).card * (KunzTwoLow S).card ∧
      S.alpha 3 ≤ (S.alpha 1 + (KunzOneHigh S).card + 1).choose 2 +
        (S.alpha 1 + (KunzOneHigh S).card) *
          (S.alpha 2 - (KunzOneHigh S).card) := by
  refine ⟨prop_level3capacity_first hq hp3, ?_⟩
  have h := prop_level3capacity_first hq hp3
  have hn := card_KunzOne hq
  have ha := alpha_two_eq_twoLow_add_high hq
  have hlow : (KunzTwoLow S).card = S.alpha 2 - (KunzOneHigh S).card := by omega
  rw [hn, hlow] at h
  exact h

end
end Paper15
end NumericalSemigroup

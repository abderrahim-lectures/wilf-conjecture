import NumericalSemigroup.Paper15Recalled
import NumericalSemigroup.Paper9LevelPair
import NumericalSemigroup.Paper9Bottleneck

/-! # Paper 15: the pairwise capacity condition (N5) -/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15
namespace FrontierCapacity

noncomputable section

/-- Addition on the unordered pair `Sym2 ℕ`. -/
def pairSum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => a + b, Nat.add_comm⟩

lemma pairSum_mk (a b : ℕ) : pairSum s(a, b) = a + b := by
  simp [pairSum, Sym2.lift_mk]

/-- The represented sums from levels `j,k`, unordered when the levels agree. -/
def levelSumset (S : NS) (j k : ℕ) : Finset ℕ :=
  if j = k then (S.Xlevel j).sym2.image pairSum
  else ((S.Xlevel j) ×ˢ (S.Xlevel k)).image (fun z => z.1 + z.2)

lemma mem_levelSumset_of_le {S : NS} {j k z : ℕ} (hjk : j ≤ k)
    {a b : ℕ} (ha : a ∈ S.Xlevel j) (hb : b ∈ S.Xlevel k)
    (hz : z = a + b) : z ∈ levelSumset S j k := by
  by_cases h : j = k
  · subst k
    unfold levelSumset
    simp only [ite_eq_left, Finset.mem_image]
    exact ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, by
      rw [pairSum_mk, hz]⟩
  · have hlt : j < k := by omega
    unfold levelSumset
    simp only [if_neg h, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hz.symm⟩

lemma levelSumset_card_le (S : NS) {j k : ℕ} (hj : j < S.q) (hk : k < S.q) :
    (levelSumset S j k).card ≤ pairPiNS S j k := by
  by_cases h : j = k
  · subst k
    unfold levelSumset pairPiNS
    simp only [ite_eq_left]
    calc
      ((S.Xlevel j).sym2.image pairSum).card ≤ (S.Xlevel j).sym2.card :=
        Finset.card_image_le
      _ = Nat.choose ((S.Xlevel j).card + 1) 2 := Finset.card_sym2 _
      _ = Nat.choose (S.alpha j + 1) 2 := by
        rw [Paper7.alpha_eq_Xlevel_card S hj]
  · unfold levelSumset pairPiNS
    simp only [if_neg h]
    calc
      (((S.Xlevel j) ×ˢ (S.Xlevel k)).image (fun z => z.1 + z.2)).card ≤
          ((S.Xlevel j) ×ˢ (S.Xlevel k)).card := Finset.card_image_le
      _ = (S.Xlevel j).card * (S.Xlevel k).card := Finset.card_product _ _
      _ = S.alpha j * S.alpha k := by
        rw [Paper7.alpha_eq_Xlevel_card S hj, Paper7.alpha_eq_Xlevel_card S hk]

/-- All represented pair sums with `j ≤ k` and `j+k=d`. -/
def pairUnionAt (S : NS) (d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (S.q - 1)).biUnion (fun j =>
    (Finset.Icc j (S.q - 1)).biUnion (fun k =>
      if j + k = d then levelSumset S j k else ∅))

lemma pairUnionAt_card_le (S : NS) (d : ℕ) :
    (pairUnionAt S d).card ≤ pairCapNS S S.q d := by
  classical
  unfold pairUnionAt pairCapNS
  calc
    ((Finset.Icc 1 (S.q - 1)).biUnion (fun j =>
      (Finset.Icc j (S.q - 1)).biUnion (fun k =>
        if j + k = d then levelSumset S j k else ∅))).card ≤
      ∑ j ∈ Finset.Icc 1 (S.q - 1),
        ((Finset.Icc j (S.q - 1)).biUnion (fun k =>
          if j + k = d then levelSumset S j k else ∅)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 (S.q - 1), ∑ k ∈ Finset.Icc j (S.q - 1),
        (if j + k = d then levelSumset S j k else ∅).card := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 (S.q - 1), ∑ k ∈ Finset.Icc j (S.q - 1),
        if j + k = d then pairPiNS S j k else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : j + k = d
      · rw [if_pos h]
        have hj' := Finset.mem_Icc.mp hj
        have hk' := Finset.mem_Icc.mp hk
        have hjq : j < S.q := by have := S.q_pos; omega
        have hkq : k < S.q := by have := S.q_pos; omega
        simpa only [h, if_pos] using levelSumset_card_le (j := j) (k := k) S hjq hkq
      · simp [h]

/-- Decomposable Apéry elements at level `s` having a pair representation of
carry exactly `κ`. -/
def decompCarry (S : NS) (s : ℕ) (κ : ℤ) : Finset ℕ := by
  classical
  exact (Paper9.decompAt S s).filter (fun z =>
    ∃ i j a b : ℕ, 1 ≤ i ∧ i < S.q ∧ 1 ≤ j ∧ j < S.q ∧
      a ∈ S.Xlevel i ∧ b ∈ S.Xlevel j ∧ z = a + b ∧
      Paper9.carry S i j a b = κ)

lemma mem_decompCarry {S : NS} {s z : ℕ} {κ : ℤ} :
    z ∈ decompCarry S s κ ↔ z ∈ Paper9.decompAt S s ∧
      ∃ i j a b : ℕ, 1 ≤ i ∧ i < S.q ∧ 1 ≤ j ∧ j < S.q ∧
        a ∈ S.Xlevel i ∧ b ∈ S.Xlevel j ∧ z = a + b ∧
        Paper9.carry S i j a b = κ := by
  classical
  unfold decompCarry
  rw [Finset.mem_filter]

/-- A decomposable Apéry element at level `2 ≤ s ≤ q` has a pair
representation with carry in `{-1,0,1}`. -/
lemma exists_pair_of_mem_decompAt {S : NS} {s z : ℕ}
    (hs2 : 2 ≤ s) (hsq : s ≤ S.q) (hz : z ∈ Paper9.decompAt S s) :
    ∃ i j a b : ℕ, 1 ≤ i ∧ i < S.q ∧ 1 ≤ j ∧ j < S.q ∧
      a ∈ S.Xlevel i ∧ b ∈ S.Xlevel j ∧ z = a + b ∧
      Paper9.carry S i j a b ∈ ({-1, 0, 1} : Set ℤ) ∧
      (i : ℤ) + (j : ℤ) + Paper9.carry S i j a b = (s : ℤ) := by
  classical
  rcases Finset.mem_filter.mp hz with ⟨hzX, hznotprim⟩
  rcases (S.mem_Xlevel).1 hzX with ⟨hzap, hzlev⟩
  have hzS : z ∈ S := ((S.mem_apery).1 hzap).1
  have hzpos : 0 < z := Paper9.Xlevel_pos_of_one_le (by omega) hzX
  have hzD : z ∈ Paper7.Dset S :=
    (Paper7.mem_Dset_iff_not_isPrimitive hzS hzpos).2
      (by intro hp; exact hznotprim ((S.mem_primitives).2 hp))
  obtain ⟨a, b, hap, hbp, hapos, hbpos, hzab⟩ :=
    Paper9.lem_apersum_exists hzap hzD
  obtain ⟨i, hiq, hilev⟩ := Paper28Section2.exists_level_of_apery (S := S) hap
  obtain ⟨j, hjq, hjlev⟩ := Paper28Section2.exists_level_of_apery (S := S) hbp
  have haX : a ∈ S.Xlevel i := (S.mem_Xlevel).2 ⟨hap, hilev⟩
  have hbX : b ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hbp, hjlev⟩
  have hi1 : 1 ≤ i := by
    have h := Paper9.levelOf_pos_of_pos hap hapos
    have heq : Paper28Section2.levelOf S a = i :=
      (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
    omega
  have hj1 : 1 ≤ j := by
    have h := Paper9.levelOf_pos_of_pos hbp hbpos
    have heq : Paper28Section2.levelOf S b = j :=
      (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
    omega
  have hzupper : z < (s + 1) * S.mult - S.rho := hzlev.2
  have hbm : S.mult ≤ b := S.mult_le ((S.mem_apery).1 hbp).1 hbpos
  have ham : S.mult ≤ a := S.mult_le ((S.mem_apery).1 hap).1 hapos
  have ha_lt_c : a < S.conductor := by
    have hck : (s + 1) * S.mult - S.rho ≤ S.conductor + S.mult := by
      have hs' : s + 1 ≤ S.q + 1 := by omega
      have hmul := Nat.mul_le_mul_right S.mult hs'
      calc
        (s + 1) * S.mult - S.rho ≤ (S.q + 1) * S.mult - S.rho :=
          Nat.sub_le_sub_right hmul S.rho
        _ = S.conductor + S.mult := S.q_succ_mul_sub_rho
    omega
  have hb_lt_c : b < S.conductor := by
    have hck : (s + 1) * S.mult - S.rho ≤ S.conductor + S.mult := by
      have hs' : s + 1 ≤ S.q + 1 := by omega
      have hmul := Nat.mul_le_mul_right S.mult hs'
      calc
        (s + 1) * S.mult - S.rho ≤ (S.q + 1) * S.mult - S.rho :=
          Nat.sub_le_sub_right hmul S.rho
        _ = S.conductor + S.mult := S.q_succ_mul_sub_rho
    omega
  have hi_lt_q : i < S.q := by
    have h := Paper9.levelOf_lt_q_of_apery_lt_conductor hap ha_lt_c
    have heq : Paper28Section2.levelOf S a = i :=
      (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
    omega
  have hj_lt_q : j < S.q := by
    have h := Paper9.levelOf_lt_q_of_apery_lt_conductor hbp hb_lt_c
    have heq : Paper28Section2.levelOf S b = j :=
      (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
    omega
  have hc := Paper9.lem_carry S hi1 hj1 haX hbX
  have hzlev_eq : Paper28Section2.levelOf S z = s :=
    (Paper28Section2.inLevel_iff_levelOf S s z).mp hzlev
  have hsum : (i : ℤ) + (j : ℤ) + Paper9.carry S i j a b = (s : ℤ) := by
    rw [← hc.2.1, ← hzab, hzlev_eq]
  exact ⟨i, j, a, b, hi1, hi_lt_q, hj1, hj_lt_q, haX, hbX, hzab,
    hc.1, hsum⟩

lemma decompAt_subset_carry_union {S : NS} {s : ℕ}
    (hs2 : 2 ≤ s) (hsq : s ≤ S.q) :
    Paper9.decompAt S s ⊆ decompCarry S s (-1) ∪ decompCarry S s 0 ∪
      decompCarry S s 1 := by
  intro z hz
  obtain ⟨i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, hzab, hκ, hsum⟩ :=
    exists_pair_of_mem_decompAt hs2 hsq hz
  have hκ' : Paper9.carry S i j a b = -1 ∨ Paper9.carry S i j a b = 0 ∨
      Paper9.carry S i j a b = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hκ
  rcases hκ' with h | h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_decompCarry.mpr ⟨hz, i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, hzab, h⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_decompCarry.mpr ⟨hz, i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, hzab, h⟩))
  · exact Finset.mem_union_right _
      (mem_decompCarry.mpr ⟨hz, i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, hzab, h⟩)

lemma carry_comm (S : NS) (i j a b : ℕ) :
    Paper9.carry S i j a b = Paper9.carry S j i b a := by
  unfold Paper9.carry Paper9.shiftCoord
  congr 2
  ring

lemma decompCarry_subset_pairUnionAt_neg_one {S : NS} {s : ℕ} :
    decompCarry S s (-1) ⊆ pairUnionAt S (s + 1) := by
  intro z hz
  rcases mem_decompCarry.mp hz with ⟨hzD, i, j, a, b, hi1, hiq, hj1, hjq,
    ha, hb, hzab, hκ⟩
  have hc := Paper9.lem_carry S hi1 hj1 ha hb
  have hlev : Paper28Section2.levelOf S z = s := by
    have hz' := (Finset.mem_filter.mp hzD).1
    exact (Paper28Section2.inLevel_iff_levelOf S s z).mp ((S.mem_Xlevel).1 hz').2
  have hsum : (i : ℤ) + (j : ℤ) + (-1 : ℤ) = (s : ℤ) := by
    rw [← hκ, ← hc.2.1, ← hzab, hlev]
  have hij : i + j = s + 1 := by exact_mod_cast (show
    ((i + j : ℕ) : ℤ) = (s + 1 : ℕ) by push_cast; linarith)
  by_cases hle : i ≤ j
  · unfold pairUnionAt
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hle, by omega⟩, ?_⟩
    simp only [hij, if_pos]
    exact mem_levelSumset_of_le hle ha hb hzab
  · have hle : j ≤ i := by omega
    have hκ' : Paper9.carry S j i b a = -1 := by rw [← carry_comm, hκ]
    unfold pairUnionAt
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_Icc.mpr ⟨hle, by omega⟩, ?_⟩
    simp only [show j + i = s + 1 by omega, if_pos]
    exact mem_levelSumset_of_le hle hb ha (by rw [Nat.add_comm, ← hzab])

lemma decompCarry_subset_pairUnionAt_zero {S : NS} {s : ℕ} :
    decompCarry S s 0 ⊆ pairUnionAt S s := by
  intro z hz
  rcases mem_decompCarry.mp hz with ⟨hzD, i, j, a, b, hi1, hiq, hj1, hjq,
    ha, hb, hzab, hκ⟩
  have hc := Paper9.lem_carry S hi1 hj1 ha hb
  have hlev : Paper28Section2.levelOf S z = s := by
    have hz' := (Finset.mem_filter.mp hzD).1
    exact (Paper28Section2.inLevel_iff_levelOf S s z).mp ((S.mem_Xlevel).1 hz').2
  have hsum : (i : ℤ) + (j : ℤ) + (0 : ℤ) = (s : ℤ) := by
    rw [← hκ, ← hc.2.1, ← hzab, hlev]
  have hij : i + j = s := by exact_mod_cast (show
    ((i + j : ℕ) : ℤ) = (s : ℕ) by push_cast; linarith)
  by_cases hle : i ≤ j
  · unfold pairUnionAt
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hle, by omega⟩, ?_⟩
    simp only [hij, if_pos]
    exact mem_levelSumset_of_le hle ha hb hzab
  · have hle : j ≤ i := by omega
    unfold pairUnionAt
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_Icc.mpr ⟨hle, by omega⟩, ?_⟩
    simp only [show j + i = s by omega, if_pos]
    exact mem_levelSumset_of_le hle hb ha (by rw [Nat.add_comm, ← hzab])

lemma decompCarry_subset_pairUnionAt_one {S : NS} {s : ℕ} :
    decompCarry S s 1 ⊆ pairUnionAt S (s - 1) := by
  intro z hz
  rcases mem_decompCarry.mp hz with ⟨hzD, i, j, a, b, hi1, hiq, hj1, hjq,
    ha, hb, hzab, hκ⟩
  have hc := Paper9.lem_carry S hi1 hj1 ha hb
  have hlev : Paper28Section2.levelOf S z = s := by
    have hz' := (Finset.mem_filter.mp hzD).1
    exact (Paper28Section2.inLevel_iff_levelOf S s z).mp ((S.mem_Xlevel).1 hz').2
  have hsum : (i : ℤ) + (j : ℤ) + (1 : ℤ) = (s : ℤ) := by
    rw [← hκ, ← hc.2.1, ← hzab, hlev]
  have hij : i + j = s - 1 := by
    have hZ : ((i + j : ℕ) : ℤ) + 1 = (s : ℤ) := by push_cast; linarith
    have hs : 1 ≤ s := by exact_mod_cast (show (1 : ℤ) ≤ (s : ℤ) by
      have : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
      have : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
      linarith)
    omega
  by_cases hle : i ≤ j
  · unfold pairUnionAt
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hle, by omega⟩, ?_⟩
    simp only [hij, if_pos]
    exact mem_levelSumset_of_le hle ha hb hzab
  · have hle : j ≤ i := by omega
    unfold pairUnionAt
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_Icc.mpr ⟨hle, by omega⟩, ?_⟩
    simp only [show j + i = s - 1 by omega, if_pos]
    exact mem_levelSumset_of_le hle hb ha (by rw [Nat.add_comm, ← hzab])


/-- The integer offset `z-sm` of an element at level `s`. -/
def levelOffset (S : NS) (s z : ℕ) : ℤ :=
  (z : ℤ) - (s : ℤ) * (S.mult : ℤ)

lemma carry_interval_lower (S : NS) {i j a b : ℕ} (κ : ℤ)
    (hκ : Paper9.carry S i j a b = κ) :
    κ * (S.mult : ℤ) ≤ Paper9.shiftCoord S i a + Paper9.shiftCoord S j b +
      (S.rho : ℤ) := by
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  apply (Int.le_ediv_iff_mul_le hm).mp
  rw [← hκ]
  exact le_rfl

lemma carry_interval_upper (S : NS) {i j a b : ℕ} (κ : ℤ)
    (hκ : Paper9.carry S i j a b = κ) :
    Paper9.shiftCoord S i a + Paper9.shiftCoord S j b + (S.rho : ℤ) <
      (κ + 1) * (S.mult : ℤ) := by
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  apply (Int.ediv_lt_iff_lt_mul hm).mp
  change Paper9.carry S i j a b < κ + 1
  rw [hκ]
  exact lt_add_one κ

lemma offset_eq_of_mem_decompCarry {S : NS} {s z : ℕ} {κ : ℤ}
    (hz : z ∈ decompCarry S s κ) :
    ∃ i j a b : ℕ, 1 ≤ i ∧ i < S.q ∧ 1 ≤ j ∧ j < S.q ∧
      a ∈ S.Xlevel i ∧ b ∈ S.Xlevel j ∧
      levelOffset S s z = Paper9.shiftCoord S i a + Paper9.shiftCoord S j b -
        κ * (S.mult : ℤ) ∧ Paper9.carry S i j a b = κ := by
  rcases mem_decompCarry.mp hz with ⟨hzD, i, j, a, b, hi1, hiq, hj1, hjq,
    ha, hb, hzab, hκ⟩
  have hc := Paper9.lem_carry S hi1 hj1 ha hb
  have hlev : Paper28Section2.levelOf S z = s := by
    have hz' := (Finset.mem_filter.mp hzD).1
    exact (Paper28Section2.inLevel_iff_levelOf S s z).mp ((S.mem_Xlevel).1 hz').2
  have hs : (s : ℤ) = (i : ℤ) + (j : ℤ) + κ := by
    rw [← hκ, ← hc.2.1, ← hzab, hlev]
  refine ⟨i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, ?_, hκ⟩
  unfold levelOffset Paper9.shiftCoord
  rw [hzab, hs]
  push_cast
  ring

lemma offset_bounds_neg_one {S : NS} {s z : ℕ}
    (hz : z ∈ decompCarry S s (-1)) :
    (S.mult : ℤ) - 2 * (S.rho : ℤ) ≤ levelOffset S s z ∧
    levelOffset S s z ≤ (S.mult : ℤ) - (S.rho : ℤ) - 1 := by
  obtain ⟨i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, heq, hκ⟩ :=
    offset_eq_of_mem_decompCarry hz
  have hl := carry_interval_lower S (-1) hκ
  have hu := carry_interval_upper S (-1) hκ
  have ht := Paper9.shiftCoord_bounds ha
  have hu' := Paper9.shiftCoord_bounds hb
  have htneg : Paper9.shiftCoord S i a < 0 := by
    by_contra hnot
    have ht0 : 0 ≤ Paper9.shiftCoord S i a := le_of_not_gt hnot
    linarith
  have huneg : Paper9.shiftCoord S j b < 0 := by
    by_contra hnot
    have hu0 : 0 ≤ Paper9.shiftCoord S j b := le_of_not_gt hnot
    linarith
  rw [heq]
  constructor <;> linarith

lemma offset_bounds_zero {S : NS} {s z : ℕ}
    (hz : z ∈ decompCarry S s 0) :
    -((S.rho : ℤ)) ≤ levelOffset S s z ∧
    levelOffset S s z ≤ (S.mult : ℤ) - (S.rho : ℤ) - 1 := by
  obtain ⟨i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, heq, hκ⟩ :=
    offset_eq_of_mem_decompCarry hz
  have hl := carry_interval_lower S 0 hκ
  have hu := carry_interval_upper S 0 hκ
  rw [heq]
  constructor <;> linarith

lemma offset_bounds_one {S : NS} {s z : ℕ}
    (hz : z ∈ decompCarry S s 1) :
    -((S.rho : ℤ)) ≤ levelOffset S s z ∧
    levelOffset S s z ≤ (S.mult : ℤ) - 2 * (S.rho : ℤ) - 2 := by
  obtain ⟨i, j, a, b, hi1, hiq, hj1, hjq, ha, hb, heq, hκ⟩ :=
    offset_eq_of_mem_decompCarry hz
  have hl := carry_interval_lower S 1 hκ
  have ht := Paper9.shiftCoord_bounds ha
  have hu := Paper9.shiftCoord_bounds hb
  rw [heq]
  constructor <;> linarith

lemma decompCarry_card_le_interval {S : NS} {s : ℕ} {κ lo hi : ℤ}
    (h : ∀ z ∈ decompCarry S s κ, lo ≤ levelOffset S s z ∧
      levelOffset S s z ≤ hi) :
    (decompCarry S s κ).card ≤ (hi + 1 - lo).toNat := by
  classical
  let f : ℕ → ℤ := levelOffset S s
  have hmaps : Set.MapsTo f (↑(decompCarry S s κ) : Set ℕ)
      (↑(Finset.Icc lo hi) : Set ℤ) := by
    intro z hz
    have hz' : z ∈ decompCarry S s κ := by simpa using hz
    exact Finset.mem_Icc.mpr (h z hz')
  have hinj : Set.InjOn f (↑(decompCarry S s κ) : Set ℕ) := by
    intro a ha b hb hab
    dsimp [f, levelOffset] at hab
    have hz : (a : ℤ) = (b : ℤ) := by linarith
    exact_mod_cast hz
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Int.card_Icc] at hc
  exact hc

lemma decompCarry_neg_card_le_rho (S : NS) (s : ℕ) :
    (decompCarry S s (-1)).card ≤ S.rho := by
  have h := decompCarry_card_le_interval (S := S) (s := s) (κ := -1)
    (lo := (S.mult : ℤ) - 2 * (S.rho : ℤ))
    (hi := (S.mult : ℤ) - (S.rho : ℤ) - 1)
    (fun z hz => offset_bounds_neg_one hz)
  have heq : ((S.mult : ℤ) - (S.rho : ℤ) - 1) + 1 -
      ((S.mult : ℤ) - 2 * (S.rho : ℤ)) = (S.rho : ℤ) := by ring
  rw [heq] at h
  simpa using h

lemma decompCarry_zero_card_le_mult (S : NS) (s : ℕ) :
    (decompCarry S s 0).card ≤ S.mult := by
  have h := decompCarry_card_le_interval (S := S) (s := s) (κ := 0)
    (lo := -((S.rho : ℤ))) (hi := (S.mult : ℤ) - (S.rho : ℤ) - 1)
    (fun z hz => offset_bounds_zero hz)
  have heq : ((S.mult : ℤ) - (S.rho : ℤ) - 1) + 1 -
      (-((S.rho : ℤ))) = (S.mult : ℤ) := by ring
  rw [heq] at h
  simpa using h

lemma decompCarry_one_card_le_window (S : NS) (s : ℕ) :
    (decompCarry S s 1).card ≤ S.mult - S.rho - 1 := by
  have hr := S.rho_lt_mult
  have hcast : ((S.mult - S.rho - 1 : ℕ) : ℤ) =
      (S.mult : ℤ) - (S.rho : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.mult - S.rho),
      Nat.cast_sub (le_of_lt hr)]
    norm_num
  have h := decompCarry_card_le_interval (S := S) (s := s) (κ := 1)
    (lo := -((S.rho : ℤ)))
    (hi := (S.mult : ℤ) - 2 * (S.rho : ℤ) - 2)
    (fun z hz => offset_bounds_one hz)
  have heq : ((S.mult : ℤ) - 2 * (S.rho : ℤ) - 2) + 1 -
      (-((S.rho : ℤ))) = ((S.mult - S.rho - 1 : ℕ) : ℤ) := by
    rw [hcast]
    ring
  rw [heq] at h
  simpa using h

lemma decompAt_card_le_capNS (S : NS) {s : ℕ}
    (hs2 : 2 ≤ s) (hsq : s ≤ S.q) :
    (Paper9.decompAt S s).card ≤ capNS S s := by
  classical
  have hsub := decompAt_subset_carry_union (S := S) hs2 hsq
  have hsplit : (Paper9.decompAt S s).card ≤
      (decompCarry S s (-1)).card + (decompCarry S s 0).card +
        (decompCarry S s 1).card := by
    calc
      (Paper9.decompAt S s).card ≤
          (decompCarry S s (-1) ∪ decompCarry S s 0 ∪ decompCarry S s 1).card :=
        Finset.card_le_card hsub
      _ ≤ (decompCarry S s (-1) ∪ decompCarry S s 0).card +
          (decompCarry S s 1).card := Finset.card_union_le _ _
      _ ≤ (decompCarry S s (-1)).card + (decompCarry S s 0).card +
          (decompCarry S s 1).card := by
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hn_pair : (decompCarry S s (-1)).card ≤ pairCapNS S S.q (s + 1) :=
    (Finset.card_le_card decompCarry_subset_pairUnionAt_neg_one).trans
      (pairUnionAt_card_le S (s + 1))
  have hz_pair : (decompCarry S s 0).card ≤ pairCapNS S S.q s :=
    (Finset.card_le_card decompCarry_subset_pairUnionAt_zero).trans
      (pairUnionAt_card_le S s)
  have ho_pair : (decompCarry S s 1).card ≤ pairCapNS S S.q (s - 1) :=
    (Finset.card_le_card decompCarry_subset_pairUnionAt_one).trans
      (pairUnionAt_card_le S (s - 1))
  have hn := le_min (decompCarry_neg_card_le_rho S s) hn_pair
  have hz := le_min (decompCarry_zero_card_le_mult S s) hz_pair
  have ho := le_min (decompCarry_one_card_le_window S s) ho_pair
  have hsum := Nat.add_le_add (Nat.add_le_add hn hz) ho
  have hsne : s + 1 ≠ 2 := by omega
  unfold capNS
  simp only [hsne, if_false]
  exact hsplit.trans hsum

/-- **Lemma `prop:N5`.** The exact carry-and-pair capacity bound at every
interior level and at the top level. -/
theorem prop_N5 (S : NS) (hq : 2 ≤ S.q) :
    (∀ s, 2 ≤ s → s ≤ S.q - 1 → S.alpha s - S.p s ≤ capNS S s) ∧
      S.alpha S.q ≤ capNS S S.q := by
  constructor
  · intro s hs2 hs
    have heta : S.alpha s - S.p s = Paper9.eta S s := by
      unfold Paper9.eta
      rw [if_neg (by omega : s ≠ S.q)]
    rw [heta, Paper9.eta_eq_card_decomp S hs2 (by omega)]
    exact decompAt_card_le_capNS S hs2 (by omega)
  · have heta : S.alpha S.q = Paper9.eta S S.q := by
      unfold Paper9.eta
      rw [if_pos rfl]
    rw [heta, Paper9.eta_eq_card_decomp S hq (le_refl S.q)]
    exact decompAt_card_le_capNS S hq (le_refl S.q)

end
end FrontierCapacity
end Paper15
end NumericalSemigroup

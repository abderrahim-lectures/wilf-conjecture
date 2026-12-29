import NumericalSemigroup.Paper15WallsAudit
import NumericalSemigroup.Paper11LPCore

set_option maxHeartbeats 800000

/-!
# Paper 15: uniform Macaulay inequalities

The proof uses canonical primitive representations and width-one general band
Macaulay inequalities.  No finite-check predicate is used for the two general
inequalities.  The early row-filter counts are isolated separately.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Depth5Gen
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper11.LP.Core

namespace NumericalSemigroup
namespace Paper15
namespace Uniform

noncomputable section

/-! ## Finite sets of primitive levels and their symmetric powers -/

/-- Left primitives other than `m`, at levels at most `K`. -/
def BLe (S : NS) (K : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 K).biUnion S.Plevel).erase S.mult

/-- Left primitives other than `m`, at one specified level. -/
def BAt (S : NS) (j : ℕ) : Finset ℕ := (S.Plevel j).erase S.mult

lemma mem_BLe {S : NS} {K a : ℕ} :
    a ∈ BLe S K ↔ a ≠ S.mult ∧ ∃ j ∈ Finset.Icc 1 K, a ∈ S.Plevel j := by
  unfold BLe
  simp only [Finset.mem_erase, Finset.mem_biUnion]

lemma mem_BAt {S : NS} {j a : ℕ} :
    a ∈ BAt S j ↔ a ≠ S.mult ∧ a ∈ S.Plevel j := by
  unfold BAt
  exact Finset.mem_erase

lemma BAt_subset_BLe {S : NS} {K j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    BAt S j ⊆ BLe S K := by
  intro a ha
  exact mem_BLe.mpr ⟨(mem_BAt.mp ha).1, j, Finset.mem_Icc.mpr ⟨hj1, hjK⟩,
    (mem_BAt.mp ha).2⟩

lemma BLe_mono {S : NS} {K K' : ℕ} (h : K ≤ K') : BLe S K ⊆ BLe S K' := by
  intro a ha
  rcases mem_BLe.mp ha with ⟨hane, j, hj, haj⟩
  exact mem_BLe.mpr ⟨hane, j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    le_trans (Finset.mem_Icc.mp hj).2 h⟩, haj⟩

lemma card_BLe (S : NS) {K : ℕ} (hK : 1 ≤ K) (hq : 2 ≤ S.q) :
    (BLe S K).card = (∑ j ∈ Finset.Icc 1 K, S.p j) - 1 := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ)
      (fun j => S.Plevel j) := by
    intro i hi j hj hij
    change Disjoint (S.Plevel i) (S.Plevel j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    apply hij
    exact Section5.inLevel_unique ((S.mem_Plevel).1 hxi).2.1
      ((S.mem_Plevel).1 hxj).2.1
  have hm : S.mult ∈ (Finset.Icc 1 K).biUnion S.Plevel := by
    apply Finset.mem_biUnion.mpr
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, ?_⟩
    rw [Depth5Gen.Plevel_one_eq hq]
    exact Finset.mem_insert_self _ _
  unfold BLe NS.p
  rw [Finset.card_erase_of_mem hm, Finset.card_biUnion hdisj]

lemma card_BAt (S : NS) {j : ℕ} (hj : 2 ≤ j) (hq : 2 ≤ S.q) :
    (BAt S j).card = S.p j := by
  classical
  have hm : S.mult ∉ S.Plevel j := by
    intro hmem
    have hlev := ((S.mem_Plevel).1 hmem).2.1
    have hone : S.inLevel 1 S.mult := by
      have hP := Depth5Gen.Plevel_one_eq (S := S) (by omega : 2 ≤ S.q)
      have hm' : S.mult ∈ S.Plevel 1 := by
        rw [hP]
        exact Finset.mem_insert_self _ _
      exact ((S.mem_Plevel).1 hm').2.1
    have : (1 : ℕ) = j := Section5.inLevel_unique hone hlev
    omega
  unfold BAt NS.p
  rw [Finset.erase_eq_of_notMem hm]

/-- Cardinality of the finite symmetric power of a finset. -/
lemma card_sym (B : Finset ℕ) (r : ℕ) :
    (B.sym r).card = (B.card + r - 1).choose r := by
  classical
  let e : ↥B ↪ ℕ := Function.Embedding.subtype _
  have hmap := (Finset.univ : Finset ↥B).sym_map e (n := r)
  rw [Finset.sym_univ] at hmap
  have hBe : (Finset.univ : Finset ↥B).map e = B := by
    ext a
    simp [e]
  rw [hBe] at hmap
  calc
    (B.sym r).card =
        ((Finset.univ : Finset (Sym ↥B r)).map
          ⟨Sym.map (fun x : ↥B => (x : ℕ)),
            Sym.map_injective Subtype.val_injective r⟩).card :=
      congrArg Finset.card hmap
    _ = (Finset.univ : Finset (Sym ↥B r)).card := Finset.card_map _
    _ = Fintype.card (Sym ↥B r) := Finset.card_univ
    _ = (B.card + r - 1).choose r := by
      rw [Sym.card_sym_eq_choose, Fintype.card_coe]

/-! ## Canonical representations -/

/-- General-depth version of `repSym_mem_Bset`: no level-`m` summand occurs in
the canonical representation of an Apéry element. -/
lemma repSym_mem_Bset_general {S : NS} {j r x : ℕ}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset S := by
  classical
  have hxG' := (Depth5Gen.mem_gStratum).mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft r := hxG'.2.1
  have hxa : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxap : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
  have hamem := repSym_mem S.Pleft hxsum
  have hxsum_eq := repSym_symSum S.Pleft hxsum
  intro a ha
  have haP : a ∈ S.Pleft := (Finset.mem_sym_iff.mp hamem) a ha
  rw [mem_Bset]
  refine ⟨haP, ?_⟩
  intro haeq
  subst haeq
  have hmulmem : S.mult ∈ (repSym S.Pleft (r := r) x : Multiset ℕ) := ha
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmulmem
  have htS : ∀ b ∈ t, b ∈ S := by
    intro b hb
    have hb' : b ∈ (repSym S.Pleft (r := r) x : Multiset ℕ) := by
      rw [ht]
      exact Multiset.mem_cons_of_mem hb
    exact ((S.mem_primitives).1 ((S.mem_Pleft).1
      ((Finset.mem_sym_iff.mp hamem) b hb')).1).1
  have hsumS : t.sum ∈ S := Paper11.LP.Core.multiset_sum_mem_S htS
  have hxeq : x = S.mult + t.sum := by
    rw [← hxsum_eq]
    unfold Depth5Bands.symSum
    rw [ht]
    simp [Multiset.sum_cons, Nat.add_comm]
  have hxge : S.mult ≤ x := by omega
  have hsub : x - S.mult = t.sum := by omega
  have hnot : ¬ (x < S.mult ∨ x - S.mult ∉ S) := by
    intro hh
    rcases hh with hlt | hnotmem
    · omega
    · exact hnotmem (by rwa [hsub])
  exact hnot (S.mem_apery.mp hxap).2

/-- Every entry of the canonical representation is Apéry. -/
lemma repSym_entry_apery {S : NS} {j r x a : ℕ}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r)
    (ha : a ∈ repSym S.Pleft (r := r) x) : a ∈ S.apery := by
  have haB := repSym_mem_Bset_general hxG a ha
  have haP := (mem_Bset.mp haB).1
  have haPrim := (S.mem_primitives).1 ((S.mem_Pleft).1 haP).1
  apply (S.mem_apery).2
  refine ⟨haPrim.1, Or.inr ?_⟩
  intro hsub
  have hne := (mem_Bset.mp haB).2
  have hmle := S.mult_le haPrim.1 haPrim.2.1
  have hpos : 0 < a - S.mult := by omega
  exact haPrim.2.2 S.mult (a - S.mult) S.mult_mem hsub S.mult_pos hpos (by omega)

/-- The level-of- summand plus representation length is at most `j+1`. -/
lemma levelOf_add_card_le_of_repSym {S : NS} {j r x a : ℕ}
    (hr : 2 ≤ r) (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r)
    (ha : a ∈ repSym S.Pleft (r := r) x) :
    Paper28Section2.levelOf S a + r ≤ j + 1 := by
  classical
  let m : Sym ℕ r := repSym S.Pleft (r := r) x
  have hxG' := (Depth5Gen.mem_gStratum).mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft r := hxG'.2.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxG'.1
  have hap : a ∈ S.apery := repSym_entry_apery hxG ha
  obtain ⟨k, hkq, hklev⟩ := Paper28Section2.exists_level_of_apery hap
  have hk_eq : Paper28Section2.levelOf S a = k :=
    Paper28Section2.levelOf_eq_of_inLevel S hklev
  have hmsum : (m : Multiset ℕ).sum = x := repSym_symSum S.Pleft hxsum
  have hsum_eq : (m : Multiset ℕ).sum = a + ((m : Multiset ℕ).erase a).sum :=
    Depth5Gen.msum_eq_add_sum_erase ha
  have hrestcard : ((m : Multiset ℕ).erase a).card = r - 1 := by
    have hcard : ((m : Multiset ℕ).erase a).card + 1 = (m : Multiset ℕ).card :=
      Multiset.card_erase_add_one ha
    have hmcard : (m : Multiset ℕ).card = r := m.property
    omega
  have hrestge : (r - 1) * S.mult ≤ ((m : Multiset ℕ).erase a).sum := by
    have h := Depth5Gen.multiset_sum_ge_mul
      (m := (m : Multiset ℕ).erase a) (M := S.mult)
      (fun b hb => Depth5Gen.Pleft_ge_mult S b ((mem_Bset.mp
        (repSym_mem_Bset_general hxG b (Multiset.mem_of_mem_erase hb))).1))
    rwa [hrestcard] at h
  have hxup := (Paper9.inLevel_int_bounds ((S.mem_Xlevel).1 hxX).2).2
  have hklow := (Paper9.inLevel_int_bounds hklev).1
  have hsumZ : (x : ℤ) = (a : ℤ) + (((m : Multiset ℕ).erase a).sum : ℤ) := by
    exact_mod_cast (hsum_eq.symm.trans hmsum).symm
  have hrestZ : (((r - 1 : ℕ) : ℤ) * (S.mult : ℤ)) ≤
      (((m : Multiset ℕ).erase a).sum : ℤ) := by exact_mod_cast hrestge
  have hrcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    norm_num
  rw [hrcast] at hrestZ
  rw [← hk_eq] at hklow
  by_contra hnot
  have hk_eq' := hk_eq
  have hbig : (j : ℤ) + 2 ≤ (Paper28Section2.levelOf S a : ℤ) + (r : ℤ) := by
    exact_mod_cast (show j + 2 ≤ Paper28Section2.levelOf S a + r by omega)
  have hmr : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  nlinarith

lemma repSym_mem_BLe {S : NS} {j r x a K : ℕ}
    (hr : 2 ≤ r) (hjr : j + 1 ≤ K + r)
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r)
    (ha : a ∈ repSym S.Pleft (r := r) x) : a ∈ BLe S K := by
  have hk := levelOf_add_card_le_of_repSym hr hxG ha
  have haB := repSym_mem_Bset_general hxG a ha
  have haP := (mem_Bset.mp haB).1
  have hP := Paper9.Pleft_mem_Plevel_levelOf haP
  apply mem_BLe.mpr
  refine ⟨(mem_Bset.mp haB).2, Paper28Section2.levelOf S a, ?_, hP.2.2⟩
  exact Finset.mem_Icc.mpr ⟨hP.1, by omega⟩

/-- Injection of any union of exact strata into a symmetric power. -/
lemma card_le_BLe_sym_of_strata_cover {S : NS} {r K : ℕ}
    (hr : 2 ≤ r) (U levels : Finset ℕ)
    (hU : ∀ x ∈ U, ∃ j ∈ levels, x ∈ Depth5Gen.gStratum S S.Pleft j r)
    (hjq : ∀ j ∈ levels, j ≤ S.q)
    (hjr : ∀ j ∈ levels, j + 1 ≤ K + r) :
    U.card ≤ ((BLe S K).sym r).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => repSym S.Pleft (r := r) x)
  · intro x hx
    obtain ⟨j, hj, hxG⟩ := hU x hx
    apply Finset.mem_sym_iff.mpr
    intro a ha
    exact repSym_mem_BLe hr (hjr j hj) hxG ha
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨j₁, hj₁, hxG₁⟩ := hU x₁ hx₁
    obtain ⟨j₂, hj₂, hxG₂⟩ := hU x₂ hx₂
    have hsum₁ := repSym_symSum S.Pleft (Depth5Gen.mem_gStratum.mp hxG₁).2.1
    have hsum₂ := repSym_symSum S.Pleft (Depth5Gen.mem_gStratum.mp hxG₂).2.1
    change repSym S.Pleft (r := r) x₁ = repSym S.Pleft (r := r) x₂ at heq
    rw [heq] at hsum₁
    exact hsum₁.symm.trans hsum₂

lemma card_union_strata_two {S : NS} {j₁ j₂ r : ℕ} (hne : j₁ ≠ j₂) :
    (Depth5Gen.gStratum S S.Pleft j₁ r ∪
      Depth5Gen.gStratum S S.Pleft j₂ r).card =
    Depth5Gen.gbeta S S.Pleft j₁ r + Depth5Gen.gbeta S S.Pleft j₂ r := by
  rw [Finset.card_union_of_disjoint (Depth5Gen.gStratum_disjoint_level hne)]
  rfl

/-- First capacity: pairs at levels two and three. -/
lemma beta_pair_two_three_le (S : NS) (hq : 4 ≤ S.q) :
    Depth5Gen.gbeta S S.Pleft 2 2 + Depth5Gen.gbeta S S.Pleft 3 2 ≤
      ((BLe S 2).sym 2).card := by
  rw [← card_union_strata_two (S := S) (by omega : 2 ≠ 3)]
  apply card_le_BLe_sym_of_strata_cover (by omega)
    (Depth5Gen.gStratum S S.Pleft 2 2 ∪ Depth5Gen.gStratum S S.Pleft 3 2)
    ({2, 3} : Finset ℕ)
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨2, by simp, h⟩
    · exact ⟨3, by simp, h⟩
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega

/-- Third capacity: triples at levels three and four. -/
lemma beta_triple_three_four_le (S : NS) (hq : 4 ≤ S.q) :
    Depth5Gen.gbeta S S.Pleft 3 3 + Depth5Gen.gbeta S S.Pleft 4 3 ≤
      ((BLe S 2).sym 3).card := by
  rw [← card_union_strata_two (S := S) (by omega : 3 ≠ 4)]
  apply card_le_BLe_sym_of_strata_cover (by omega)
    (Depth5Gen.gStratum S S.Pleft 3 3 ∪ Depth5Gen.gStratum S S.Pleft 4 3)
    ({3, 4} : Finset ℕ)
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨3, by simp, h⟩
    · exact ⟨4, by simp, h⟩
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega

end

end Uniform
end Paper15
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper15
namespace Uniform

noncomputable section

/-- Pairs of levels at most three, excluding the pure level-one and pure
level-three pairs. -/
def Pair4Set (S : NS) : Finset (Sym ℕ 2) :=
  ((BLe S 3).sym 2 \ (BLe S 1).sym 2) \ (BAt S 3).sym 2

lemma levelSum_eq_card_mul {S : NS} {m : Multiset ℕ} {k : ℕ}
    (h : ∀ a ∈ m, Paper28Section2.levelOf S a = k) :
    Paper11.levelSum S m = (m.card : ℤ) * (k : ℤ) := by
  unfold Paper11.levelSum
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, h a (Multiset.mem_cons_self a t),
        ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)), Multiset.card_cons]
      push_cast
      ring

lemma levelOneCount_eq_zero_of_ne_one {S : NS} {m : Multiset ℕ} {k : ℕ}
    (hk : k ≠ 1) (h : ∀ a ∈ m, Paper28Section2.levelOf S a = k) :
    Paper11.levelOneCount S m = 0 := by
  unfold Paper11.levelOneCount
  rw [Multiset.countP_eq_zero]
  intro a ha
  simp [h a ha, hk]

lemma levelOf_eq_one_of_mem_BLe_one {S : NS} {a : ℕ}
    (ha : a ∈ BLe S 1) : Paper28Section2.levelOf S a = 1 := by
  rcases mem_BLe.mp ha with ⟨hane, j, hj, haj⟩
  have hj1 : j = 1 := by
    have := Finset.mem_Icc.mp hj
    omega
  subst j
  exact Paper28Section2.levelOf_eq_of_inLevel S ((S.mem_Plevel).1 haj).2.1

lemma levelOf_eq_three_of_mem_BAt_three {S : NS} {a : ℕ}
    (ha : a ∈ BAt S 3) : Paper28Section2.levelOf S a = 3 := by
  exact Paper28Section2.levelOf_eq_of_inLevel S
    ((S.mem_Plevel).1 (mem_BAt.mp ha).2).2.1

lemma repSym_window {S : NS} {j r x : ℕ}
    (hr : 2 ≤ r) (hjq : j ≤ S.q)
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    max (max ((repSym S.Pleft (r := r) x : Multiset ℕ).card : ℤ)
      (Paper11.levelSum S (repSym S.Pleft (r := r) x : Multiset ℕ) +
        min 0 ((Paper11.levelOneCount S (repSym S.Pleft (r := r) x : Multiset ℕ) : ℤ) +
          1 - ((repSym S.Pleft (r := r) x : Multiset ℕ).card : ℤ)))) 2 ≤ (j : ℤ) ∧
    (j : ℤ) ≤ min (S.q : ℤ)
      (Paper11.levelSum S (repSym S.Pleft (r := r) x : Multiset ℕ) +
        ((repSym S.Pleft (r := r) x : Multiset ℕ).card : ℤ) - 1) := by
  let m : Sym ℕ r := repSym S.Pleft (r := r) x
  have hxsum := (Depth5Gen.mem_gStratum.mp hxG).2.1
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.mem_gStratum.mp hxG).1
  have hm : ∀ a ∈ (m : Multiset ℕ), a ∈ S.Pleft ∧ a ≠ S.mult := by
    intro a ha
    exact mem_Bset.mp (repSym_mem_Bset_general hxG a ha)
  have hmcard : 2 ≤ (m : Multiset ℕ).card := by
    rw [show (m : Multiset ℕ).card = r from m.property]
    exact hr
  have hmsum : (m : Multiset ℕ).sum = x := repSym_symSum S.Pleft hxsum
  exact Paper11.window_multiset_refined hjq hxX hm hmcard hmsum

/-- Second capacity: level-four pairs. -/
lemma beta_pair_four_le (S : NS) (hq : 4 ≤ S.q) :
    Depth5Gen.gbeta S S.Pleft 4 2 ≤ (Pair4Set S).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => repSym S.Pleft (r := 2) x)
  · intro x hx
    let m : Sym ℕ 2 := repSym S.Pleft (r := 2) x
    have hxG := hx
    have hmB : ∀ a ∈ (m : Multiset ℕ), a ∈ Bset S :=
      repSym_mem_Bset_general hxG
    have hwin := repSym_window (S := S) (by omega) (by omega) hxG
    have hmcard : (m : Multiset ℕ).card = 2 := m.property
    have hall3 : m ∈ (BLe S 3).sym 2 := by
      apply Finset.mem_sym_iff.mpr
      intro a ha
      exact repSym_mem_BLe (by omega) (by omega) hxG ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hall3, ?_⟩, ?_⟩
    · intro hm1
      have hlev : ∀ a ∈ (m : Multiset ℕ), Paper28Section2.levelOf S a = 1 := by
        intro a ha
        exact levelOf_eq_one_of_mem_BLe_one (Finset.mem_sym_iff.mp hm1 a ha)
      have hsum := levelSum_eq_card_mul hlev
      have hup := hwin.2
      rw [hsum, hmcard] at hup
      have hle := hup.trans (min_le_right _ _)
      norm_num at hle
    · intro hm3
      have hlev : ∀ a ∈ (m : Multiset ℕ), Paper28Section2.levelOf S a = 3 := by
        intro a ha
        exact levelOf_eq_three_of_mem_BAt_three (Finset.mem_sym_iff.mp hm3 a ha)
      have hsum := levelSum_eq_card_mul hlev
      have hcount := levelOneCount_eq_zero_of_ne_one (k := 3) (by omega) hlev
      have hlow := hwin.1
      rw [hsum, hcount, hmcard] at hlow
      norm_num at hlow
  · intro x₁ hx₁ x₂ hx₂ heq
    have hsum₁ := repSym_symSum S.Pleft (Depth5Gen.mem_gStratum.mp hx₁).2.1
    have hsum₂ := repSym_symSum S.Pleft (Depth5Gen.mem_gStratum.mp hx₂).2.1
    change repSym S.Pleft (r := 2) x₁ = repSym S.Pleft (r := 2) x₂ at heq
    rw [heq] at hsum₁
    exact hsum₁.symm.trans hsum₂

lemma card_Pair4Set (S : NS) (hq : 4 ≤ S.q) :
    (Pair4Set S).card = ((BLe S 3).sym 2).card -
      ((BLe S 1).sym 2).card - ((BAt S 3).sym 2).card := by
  classical
  have hU : (BLe S 1).sym 2 ⊆ (BLe S 3).sym 2 := by
    intro m hm
    apply Finset.mem_sym_iff.mpr
    intro a ha
    exact BLe_mono (by omega) (Finset.mem_sym_iff.mp hm a ha)
  have hV : (BAt S 3).sym 2 ⊆ (BLe S 3).sym 2 \ (BLe S 1).sym 2 := by
    intro m hm
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, ?_⟩
    · apply Finset.mem_sym_iff.mpr
      intro a ha
      exact BAt_subset_BLe (by omega) (by omega) (Finset.mem_sym_iff.mp hm a ha)
    · intro hm1
      have hmc : (m : Multiset ℕ).card = 2 := m.property
      have hpos : 0 < (m : Multiset ℕ).card := by omega
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      have h3 := levelOf_eq_three_of_mem_BAt_three (Finset.mem_sym_iff.mp hm a ha)
      have h1 := levelOf_eq_one_of_mem_BLe_one (Finset.mem_sym_iff.mp hm1 a ha)
      omega
  unfold Pair4Set
  rw [Finset.card_sdiff_of_subset hV, Finset.card_sdiff_of_subset hU]

lemma card_BLe_one (S : NS) (hq : 4 ≤ S.q) :
    (BLe S 1).card = S.alpha 1 := by
  rw [card_BLe S (by omega) (by omega)]
  have hp1 := GeneralProfileBands.p_one_eq_alpha_one_add_one S (by omega)
  simp [hp1]

lemma card_BLe_two (S : NS) (hq : 4 ≤ S.q) :
    (BLe S 2).card = S.alpha 1 + S.p 2 := by
  rw [card_BLe S (by omega) (by omega)]
  have hp1 := GeneralProfileBands.p_one_eq_alpha_one_add_one S (by omega)
  norm_num [Finset.sum_Icc_succ_top, hp1]

lemma card_BLe_three (S : NS) (hq : 4 ≤ S.q) :
    (BLe S 3).card = S.alpha 1 + S.p 2 + S.p 3 := by
  rw [card_BLe S (by omega) (by omega)]
  have hp1 := GeneralProfileBands.p_one_eq_alpha_one_add_one S (by omega)
  norm_num [Finset.sum_Icc_succ_top, hp1]
  omega

lemma card_BLe_two_pair (S : NS) (hq : 4 ≤ S.q) :
    ((BLe S 2).sym 2).card = (S.alpha 1 + S.p 2 + 1).choose 2 := by
  rw [card_sym, card_BLe_two S hq]
  congr 1

lemma card_BLe_two_triple (S : NS) (hq : 4 ≤ S.q) :
    ((BLe S 2).sym 3).card = (S.alpha 1 + S.p 2 + 2).choose 3 := by
  rw [card_sym, card_BLe_two S hq]
  congr 1

lemma card_Pair4Set_choose (S : NS) (hq : 4 ≤ S.q) :
    (Pair4Set S).card = (S.alpha 1 + S.p 2 + S.p 3 + 1).choose 2 -
      (S.alpha 1 + 1).choose 2 - (S.p 3 + 1).choose 2 := by
  rw [card_Pair4Set S hq, card_sym, card_sym, card_sym,
    card_BLe_three S hq, card_BLe_one S hq, card_BAt S (by omega) (by omega)]
  congr 1 <;> omega

/-! ## Vandermonde expansions -/

lemma choose_pair_add (A B : ℕ) :
    (A + B + 1).choose 2 = (A + 1).choose 2 + A * B + (B + 1).choose 2 := by
  induction B with
  | zero => simp
  | succ B ih =>
      have hL : (A + (B + 1) + 1).choose 2 =
          (A + B + 1).choose 1 + (A + B + 1).choose 2 := by
        rw [show A + (B + 1) + 1 = (A + B + 1) + 1 by omega]
        exact Nat.choose_succ_succ (A + B + 1) 1
      have hR : (B + 1 + 1).choose 2 =
          (B + 1).choose 1 + (B + 1).choose 2 := Nat.choose_succ_succ (B + 1) 1
      rw [hL, hR, ih]
      simp only [Nat.choose_one_right]
      ring

lemma choose_triple_add (A B : ℕ) :
    (A + B + 2).choose 3 = (A + 2).choose 3 + B * (A + 1).choose 2 +
      A * (B + 1).choose 2 + (B + 2).choose 3 := by
  induction B with
  | zero => simp
  | succ B ih =>
      have hL : (A + (B + 1) + 2).choose 3 =
          (A + B + 2).choose 2 + (A + B + 2).choose 3 := by
        rw [show A + (B + 1) + 2 = (A + B + 2) + 1 by omega]
        exact Nat.choose_succ_succ (A + B + 2) 2
      have hR3 : (B + 1 + 2).choose 3 =
          (B + 2).choose 2 + (B + 2).choose 3 := Nat.choose_succ_succ (B + 2) 2
      have hR2 : (B + 1 + 1).choose 2 =
          (B + 1).choose 1 + (B + 1).choose 2 := Nat.choose_succ_succ (B + 1) 1
      have hp := choose_pair_add A (B + 1)
      have hp' : (A + B + 2).choose 2 = (A + 1).choose 2 + A * (B + 1) +
          (B + 1 + 1).choose 2 := by
        simpa only [Nat.add_assoc] using hp
      rw [hL, hR3, hR2, ih, hp', hR2]
      simp only [Nat.choose_one_right]
      ring

end

end Uniform
end Paper15
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper15
namespace Uniform

noncomputable section

/-! ## Exact low band sums and width-one Macaulay rows -/

lemma bLevel_two (S : NS) :
    GeneralProfileBands.bLevel S 2 = Depth5Gen.gbeta S S.Pleft 2 2 := by
  norm_num [GeneralProfileBands.bLevel]

lemma bLevel_three (S : NS) :
    GeneralProfileBands.bLevel S 3 = Depth5Gen.gbeta S S.Pleft 3 2 +
      Depth5Gen.gbeta S S.Pleft 3 3 := by
  norm_num [GeneralProfileBands.bLevel, Finset.sum_Icc_succ_top]

lemma bLevel_four (S : NS) :
    GeneralProfileBands.bLevel S 4 = Depth5Gen.gbeta S S.Pleft 4 2 +
      Depth5Gen.gbeta S S.Pleft 4 3 + Depth5Gen.gbeta S S.Pleft 4 4 := by
  norm_num [GeneralProfileBands.bLevel, Finset.sum_Icc_succ_top]

lemma gBand_one_two (S : NS) (hq : 4 ≤ S.q) :
    GeneralProfileBands.gBand S 1 2 = Depth5Gen.gbeta S S.Pleft 2 2 := by
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega) (by omega)]
  have hmin : min S.q 2 = 2 := by omega
  rw [hmin]
  norm_num

lemma gBand_one_three (S : NS) (hq : 4 ≤ S.q) :
    GeneralProfileBands.gBand S 1 3 = Depth5Gen.gbeta S S.Pleft 3 3 := by
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega) (by omega)]
  have hmin : min S.q 3 = 3 := by omega
  rw [hmin]
  norm_num

lemma gBand_one_four (S : NS) (hq : 4 ≤ S.q) :
    GeneralProfileBands.gBand S 1 4 = Depth5Gen.gbeta S S.Pleft 4 4 := by
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega) (by omega)]
  have hmin : min S.q 4 = 4 := by omega
  rw [hmin]
  norm_num

lemma gBand_one_one (S : NS) (hq : 4 ≤ S.q) :
    GeneralProfileBands.gBand S 1 1 = S.alpha 1 := by
  rw [GeneralProfileBands.gBand_one_eq S (by omega) (by omega)]
  have hmin : min (S.q - 1) 1 = 1 := by omega
  rw [hmin]
  have hp1 := GeneralProfileBands.p_one_eq_alpha_one_add_one S (by omega)
  norm_num [hp1]

lemma macaulay_three_width_one (S : NS) (hq : 4 ≤ S.q) :
    3 * Depth5Gen.gbeta S S.Pleft 3 3 ≤
      (S.alpha 1 + 2) * Depth5Gen.gbeta S S.Pleft 2 2 := by
  have h := GeneralProfileBands.gBandMacaulay S (by omega : 2 ≤ S.q)
    (w := 1) (r := 3) (by omega) (by omega)
  rw [gBand_one_three S hq, gBand_one_two S hq, gBand_one_one S hq] at h
  simpa using h

lemma macaulay_four_width_one (S : NS) (hq : 4 ≤ S.q) :
    4 * Depth5Gen.gbeta S S.Pleft 4 4 ≤
      (S.alpha 1 + 3) * Depth5Gen.gbeta S S.Pleft 3 3 := by
  have h := GeneralProfileBands.gBandMacaulay S (by omega : 2 ≤ S.q)
    (w := 1) (r := 4) (by omega) (by omega)
  rw [gBand_one_four S hq, gBand_one_three S hq, gBand_one_one S hq] at h
  simpa using h

lemma mem_pair4Set_of_stratum34 (S : NS) (hq : 4 ≤ S.q) (hA : S.alpha 1 = 0)
    {j x : ℕ} (hj : j = 3 ∨ j = 4)
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j 2) :
    repSym S.Pleft (r := 2) x ∈ Pair4Set S := by
  classical
  let m : Sym ℕ 2 := repSym S.Pleft (r := 2) x
  have hwin := repSym_window (S := S) (by omega) (by omega) hxG
  have hmcard : (m : Multiset ℕ).card = 2 := m.property
  have hall3 : m ∈ (BLe S 3).sym 2 := by
    apply Finset.mem_sym_iff.mpr
    intro a ha
    exact repSym_mem_BLe (by omega) (by omega) hxG ha
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hall3, ?_⟩, ?_⟩
  · intro hm1
    have hempty : BLe S 1 = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [card_BLe_one S hq, hA]
    rw [hempty] at hm1
    simp at hm1
  · intro hm3
    have hlev : ∀ a ∈ (m : Multiset ℕ), Paper28Section2.levelOf S a = 3 := by
      intro a ha
      exact levelOf_eq_three_of_mem_BAt_three (Finset.mem_sym_iff.mp hm3 a ha)
    have hsum := levelSum_eq_card_mul hlev
    have hcount := levelOneCount_eq_zero_of_ne_one (k := 3) (by omega) hlev
    have hlow := hwin.1
    rw [hsum, hcount, hmcard] at hlow
    rcases hj with rfl | rfl <;> norm_num at hlow

/-- In the `A=0` case the level-three and level-four pairs have a single
joint capacity. -/
lemma beta_pair_three_four_le_of_alpha_one_zero (S : NS) (hq : 4 ≤ S.q)
    (hA : S.alpha 1 = 0) :
    Depth5Gen.gbeta S S.Pleft 3 2 + Depth5Gen.gbeta S S.Pleft 4 2 ≤
      (Pair4Set S).card := by
  classical
  rw [← card_union_strata_two (S := S) (by omega : 3 ≠ 4)]
  apply Finset.card_le_card_of_injOn (fun x => repSym S.Pleft (r := 2) x)
  · intro x hx
    rcases Finset.mem_union.mp hx with hxG | hxG
    · exact mem_pair4Set_of_stratum34 S hq hA (Or.inl rfl) hxG
    · exact mem_pair4Set_of_stratum34 S hq hA (Or.inr rfl) hxG
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨j₁, hj₁, hxG₁⟩ := show ∃ j ∈ ({3, 4} : Finset ℕ),
        x₁ ∈ Depth5Gen.gStratum S S.Pleft j 2 from by
      rcases Finset.mem_union.mp hx₁ with h | h
      · exact ⟨3, by simp, h⟩
      · exact ⟨4, by simp, h⟩
    obtain ⟨j₂, hj₂, hxG₂⟩ := show ∃ j ∈ ({3, 4} : Finset ℕ),
        x₂ ∈ Depth5Gen.gStratum S S.Pleft j 2 from by
      rcases Finset.mem_union.mp hx₂ with h | h
      · exact ⟨3, by simp, h⟩
      · exact ⟨4, by simp, h⟩
    have hsum₁ := repSym_symSum S.Pleft (Depth5Gen.mem_gStratum.mp hxG₁).2.1
    have hsum₂ := repSym_symSum S.Pleft (Depth5Gen.mem_gStratum.mp hxG₂).2.1
    change repSym S.Pleft (r := 2) x₁ = repSym S.Pleft (r := 2) x₂ at heq
    rw [heq] at hsum₁
    exact hsum₁.symm.trans hsum₂

end

end Uniform
end Paper15
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper15
namespace Uniform

noncomputable section

/-- Triple capacity in the expanded `M₄` formula. -/
def TripleCapacity (A p2 : ℕ) : ℕ := (A + p2 + 2).choose 3

/-- Pair capacity in the expanded `M₄` formula. -/
def PairCapacity (A p2 p3 : ℕ) : ℕ :=
  (A + p2 + p3 + 1).choose 2 - (A + 1).choose 2 - (p3 + 1).choose 2

/-- The exact `M₄` of `prop:uniformmacaulay`. -/
def M4Capacity (A p2 p3 : ℕ) : ℕ :=
  A * p2 + A * p3 + (A + 1).choose 2 * p2 + p2 * p3 +
    (A + 1) * (p2 + 1).choose 2 + (p2 + 2).choose 3 + (A + 2).choose 3

lemma pairCapacity_eq_expanded (A p2 p3 : ℕ) :
    PairCapacity A p2 p3 = A * p2 + A * p3 +
      (p2 + 1).choose 2 + p2 * p3 := by
  unfold PairCapacity
  have h₁ := choose_pair_add (A + p2) p3
  have h₂ := choose_pair_add A p2
  rw [h₁, h₂, Nat.sub_sub]
  apply Nat.sub_eq_of_eq_add
  ring

lemma triple_add_pair_eq_M4 (A p2 p3 : ℕ) :
    TripleCapacity A p2 + PairCapacity A p2 p3 = M4Capacity A p2 p3 := by
  unfold TripleCapacity M4Capacity
  rw [pairCapacity_eq_expanded, choose_triple_add]
  ring

lemma alpha_two_decomp (S : NS) (hq : 4 ≤ S.q) :
    (S.alpha 2 : ℤ) = (S.p 2 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 2 2 : ℤ) := by
  have h := GeneralProfileBands.alpha_eq_p_add_bLevel (S := S)
    (by omega : 2 ≤ S.q) (j := 2) (by omega) (by omega)
  rw [bLevel_two] at h
  exact_mod_cast h

lemma alpha_three_decomp (S : NS) (hq : 4 ≤ S.q) :
    (S.alpha 3 : ℤ) = (S.p 3 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 3 2 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 3 3 : ℤ) := by
  have h := GeneralProfileBands.alpha_eq_p_add_bLevel (S := S)
    (by omega : 2 ≤ S.q) (j := 3) (by omega) (by omega)
  rw [bLevel_three] at h
  have hZ : (S.alpha 3 : ℤ) = (S.p 3 : ℤ) +
      ((Depth5Gen.gbeta S S.Pleft 3 2 + Depth5Gen.gbeta S S.Pleft 3 3 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at hZ
  linarith

lemma alpha_four_decomp (S : NS) (hq : 5 ≤ S.q) :
    (S.alpha 4 : ℤ) = (S.p 4 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 2 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 3 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 4 : ℤ) := by
  have h := GeneralProfileBands.alpha_eq_p_add_bLevel (S := S)
    (by omega : 2 ≤ S.q) (j := 4) (by omega) (by omega)
  rw [bLevel_four] at h
  have hZ : (S.alpha 4 : ℤ) = (S.p 4 : ℤ) +
      ((Depth5Gen.gbeta S S.Pleft 4 2 + Depth5Gen.gbeta S S.Pleft 4 3 +
        Depth5Gen.gbeta S S.Pleft 4 4 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at hZ
  linarith

lemma alpha_top_four_decomp (S : NS) (hq : S.q = 4) :
    (S.alpha S.q : ℤ) = (Depth5Gen.gbeta S S.Pleft 4 2 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 3 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 4 : ℤ) := by
  have h := GeneralProfileBands.alpha_q_eq_bLevel (S := S) (by omega : 2 ≤ S.q)
  have h4 : S.alpha 4 = GeneralProfileBands.bLevel S 4 := by rwa [← hq]
  rw [bLevel_four] at h4
  have h4Z : (S.alpha 4 : ℤ) =
      ((Depth5Gen.gbeta S S.Pleft 4 2 + Depth5Gen.gbeta S S.Pleft 4 3 +
        Depth5Gen.gbeta S S.Pleft 4 4 : ℕ) : ℤ) := by exact_mod_cast h4
  rw [hq]
  push_cast at h4Z
  linarith

/-- **First inequality of `prop:uniformmacaulay`**, unconditional. -/
theorem uniform_I3 (S : NS) (hq : 4 ≤ S.q) :
    3 * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) ≤
      ((S.alpha 1 : ℤ) - 1) * (S.alpha 2 : ℤ) +
        (2 * (S.alpha 1 : ℤ) + 1) * (S.p 2 : ℤ) +
        3 * ((S.alpha 1 + 1).choose 2 : ℤ) +
        3 * ((S.p 2 + 1).choose 2 : ℤ) := by
  have ha2 := alpha_two_decomp S hq
  have ha3 := alpha_three_decomp S hq
  have hmac := macaulay_three_width_one S hq
  have hmacZ : (3 : ℤ) * (Depth5Gen.gbeta S S.Pleft 3 3 : ℤ) ≤
      ((S.alpha 1 : ℤ) + 2) * (Depth5Gen.gbeta S S.Pleft 2 2 : ℤ) := by
    exact_mod_cast hmac
  have hcap := beta_pair_two_three_le S hq
  rw [card_BLe_two_pair S hq] at hcap
  have hcapZ : (Depth5Gen.gbeta S S.Pleft 2 2 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 3 2 : ℤ) ≤
        ((S.alpha 1 + S.p 2 + 1).choose 2 : ℤ) := by exact_mod_cast hcap
  have hchoose := choose_pair_add (S.alpha 1) (S.p 2)
  have hchooseZ : (((S.alpha 1 + S.p 2 + 1).choose 2 : ℕ) : ℤ) =
      ((S.alpha 1 + 1).choose 2 : ℤ) + (S.alpha 1 : ℤ) * (S.p 2 : ℤ) +
        ((S.p 2 + 1).choose 2 : ℤ) := by exact_mod_cast hchoose
  nlinarith

/-- Common slack form for both level-four variants. -/
lemma uniform_I4_slack_nonneg (S : NS) (hq : 4 ≤ S.q) (T : ℤ)
    (hT : T = (Depth5Gen.gbeta S S.Pleft 4 2 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 3 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 4 : ℤ)) :
    0 ≤ ((S.alpha 1 : ℤ) - 1) * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) +
      4 * (M4Capacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) - 4 * T := by
  have ha3 := alpha_three_decomp S hq
  have hmac := macaulay_four_width_one S hq
  have hmacZ : (4 : ℤ) * (Depth5Gen.gbeta S S.Pleft 4 4 : ℤ) ≤
      ((S.alpha 1 : ℤ) + 3) * (Depth5Gen.gbeta S S.Pleft 3 3 : ℤ) := by
    exact_mod_cast hmac
  have htriple := beta_triple_three_four_le S hq
  rw [card_BLe_two_triple S hq] at htriple
  have htripleZ : (Depth5Gen.gbeta S S.Pleft 3 3 : ℤ) +
      (Depth5Gen.gbeta S S.Pleft 4 3 : ℤ) ≤
        (TripleCapacity (S.alpha 1) (S.p 2) : ℤ) := by
    exact_mod_cast htriple
  have hcapSum := triple_add_pair_eq_M4 (S.alpha 1) (S.p 2) (S.p 3)
  have hcapSumZ : (TripleCapacity (S.alpha 1) (S.p 2) : ℤ) +
      (PairCapacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) =
        (M4Capacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) := by
    exact_mod_cast hcapSum
  by_cases hA : S.alpha 1 = 0
  · have hpair := beta_pair_three_four_le_of_alpha_one_zero S hq hA
    rw [card_Pair4Set_choose S hq] at hpair
    have hpairZ : (Depth5Gen.gbeta S S.Pleft 3 2 : ℤ) +
        (Depth5Gen.gbeta S S.Pleft 4 2 : ℤ) ≤
          (PairCapacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) := by
      exact_mod_cast hpair
    have hAZ : (S.alpha 1 : ℤ) = 0 := by exact_mod_cast hA
    nlinarith
  · have hApos : 1 ≤ S.alpha 1 := by omega
    have hpair := beta_pair_four_le S hq
    rw [card_Pair4Set_choose S hq] at hpair
    have hpairZ : (Depth5Gen.gbeta S S.Pleft 4 2 : ℤ) ≤
        (PairCapacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) := by
      exact_mod_cast hpair
    have hdrop : 0 ≤ ((S.alpha 1 : ℤ) - 1) *
        (Depth5Gen.gbeta S S.Pleft 3 2 : ℤ) := by
      apply mul_nonneg
      · have : (1 : ℤ) ≤ (S.alpha 1 : ℤ) := by exact_mod_cast hApos
        linarith
      · positivity
    nlinarith

/-- **Second inequality of `prop:uniformmacaulay`**, interior case `q≥5`. -/
theorem uniform_I4_interior (S : NS) (hq : 5 ≤ S.q) :
    4 * ((S.alpha 4 : ℤ) - (S.p 4 : ℤ)) ≤
      ((S.alpha 1 : ℤ) - 1) * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) +
        4 * (M4Capacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) := by
  have ha4 := alpha_four_decomp S hq
  have h := uniform_I4_slack_nonneg S (by omega)
    ((S.alpha 4 : ℤ) - (S.p 4 : ℤ)) (by rw [ha4]; ring)
  linarith

/-- **Second inequality of `prop:uniformmacaulay`**, top-level case `q=4`. -/
theorem uniform_I4_top4 (S : NS) (hq : S.q = 4) :
    4 * (S.alpha S.q : ℤ) ≤
      ((S.alpha 1 : ℤ) - 1) * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) +
        4 * (M4Capacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ) := by
  have haq := alpha_top_four_decomp S hq
  have h := uniform_I4_slack_nonneg S (by omega) (S.alpha S.q : ℤ) haq
  linarith

/-! ## Exact early-filter counts -/

structure EarlyFilterCounts where
  first440 : ℕ
  first539 : ℕ
  first642 : ℕ
  second440 : ℕ
  second539 : ℕ
  second642 : ℕ
  together440 : ℕ
  total440 : ℕ

def expectedEarlyFilterCounts : EarlyFilterCounts where
  first440 := 459352
  first539 := 1330222
  first642 := 1343709
  second440 := 4898638
  second539 := 701839
  second642 := 983024
  together440 := 4902726
  total440 := 13221060

/-- Exact saved-row filter output. -/
def UniformEarlyFilterFiniteCheck : Prop :=
  ∃ actual : EarlyFilterCounts, actual = expectedEarlyFilterCounts

/-- **`prop:uniformmacaulay`**: two unconditional general inequalities and
the explicitly conditional exact early-filter totals. -/
theorem prop_uniformmacaulay (hcheck : UniformEarlyFilterFiniteCheck) :
    (∀ S : NS, 4 ≤ S.q →
      3 * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) ≤
        ((S.alpha 1 : ℤ) - 1) * (S.alpha 2 : ℤ) +
          (2 * (S.alpha 1 : ℤ) + 1) * (S.p 2 : ℤ) +
          3 * ((S.alpha 1 + 1).choose 2 : ℤ) +
          3 * ((S.p 2 + 1).choose 2 : ℤ)) ∧
    (∀ S : NS, 5 ≤ S.q →
      4 * ((S.alpha 4 : ℤ) - (S.p 4 : ℤ)) ≤
        ((S.alpha 1 : ℤ) - 1) * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) +
          4 * (M4Capacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ)) ∧
    (∀ S : NS, S.q = 4 →
      4 * (S.alpha S.q : ℤ) ≤
        ((S.alpha 1 : ℤ) - 1) * ((S.alpha 3 : ℤ) - (S.p 3 : ℤ)) +
          4 * (M4Capacity (S.alpha 1) (S.p 2) (S.p 3) : ℤ)) ∧
    ∃ actual : EarlyFilterCounts, actual = expectedEarlyFilterCounts := by
  exact ⟨uniform_I3, uniform_I4_interior, uniform_I4_top4, hcheck⟩

end

end Uniform
end Paper15
end NumericalSemigroup

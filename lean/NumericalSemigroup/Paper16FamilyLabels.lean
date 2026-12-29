import NumericalSemigroup.Paper16Structure
import NumericalSemigroup.Paper16Recalled
import NumericalSemigroup.Paper16HeightTwoGeneral
import NumericalSemigroup.Paper16M4Family
import NumericalSemigroup.Paper16M4FamilyCount
import NumericalSemigroup.Paper16M4Witnesses
import NumericalSemigroup.Paper16M4DepthTwoNS

open scoped BigOperators
open Finset
open _root_.Paper16
set_option maxHeartbeats 800000

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma QType_lt_iff_strict (S : NS) (x y : QType S) :
    x < y ↔ x.1 < y.1 ∧ y.1 - x.1 ∈ S := by
  rw [Qlt_iff]
  constructor
  · rintro ⟨hle, hne⟩
    have hle' : x.1 ≤ y.1 := SLe_le hle
    have hlt : x.1 < y.1 := lt_of_le_of_ne hle' (fun h => hne (Subtype.ext h))
    exact ⟨hlt, (Qle_iff_sub_mem hle').mp hle⟩
  · rintro ⟨hlt, hdiff⟩
    have hle : Qle S x y := (Qle_iff_sub_mem (le_of_lt hlt)).mpr hdiff
    exact ⟨hle, by intro h; exact (ne_of_lt hlt) (congrArg Subtype.val h)⟩

/-- Any Apéry poset of depth at most two is a height-two poset in the sense
of `PredecessorsMinimal`. -/
lemma predecessorsMinimal_of_q_le_two (S : NS) (hq : S.q ≤ 2) :
    PredecessorsMinimal (QType S) := by
  intro a x hax hxnot
  intro b hba
  by_contra hnot
  have hba_ne : b ≠ a := by
    intro h; subst b; exact hnot le_rfl
  have hblt : b < a := lt_of_le_of_ne hba hba_ne
  have h1 := prop_level S hblt
  have h2 := prop_level S hax
  have hb1 := Qlevel_ge_one S b
  have ha1 := Qlevel_ge_one S a
  have hxle := Qlevel_le_q S x
  omega

lemma family_qtype_lt_iff (a b : ℕ) (ha : 0 < a) (x y : QType (familyNS a b ha)) :
    x < y ↔ StrictSemigroupOrder (familyNS a b ha) x.1 y.1 := by
  rw [QType_lt_iff_strict]
  rfl

lemma family_q_cases (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (x : QType (familyNS a b ha)) :
    (∃ i ∈ Finset.Icc 1 a, x.1 = (a + b + 1) + i) ∨
    (∃ j ∈ Finset.Icc 1 b, x.1 = 2 * (a + b + 1) + a + j) := by
  have hx : x.1 ∈ familyApery a b := by
    rw [← familyNS_apery a b ha hb]
    exact x.2.1
  have hx0 : x.1 ≠ 0 := x.2.2
  simp only [familyApery, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image] at hx
  rcases hx with hx | hx
  · exact (hx0 hx).elim
  rcases hx with hx | hx
  · rcases hx with ⟨i, hi, hix⟩
    exact Or.inl ⟨i, hi, hix.symm⟩
  · rcases hx with ⟨j, hj, hjx⟩
    exact Or.inr ⟨j, hj, hjx.symm⟩

lemma family_lt_levels (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {x y : QType (familyNS a b ha)} (hxy : x < y) :
    (∃ i ∈ Finset.Icc 1 a, x.1 = (a + b + 1) + i) ∧
    (∃ j ∈ Finset.Icc 1 b, y.1 = 2 * (a + b + 1) + a + j) := by
  have hs := (family_qtype_lt_iff a b ha x y).mp hxy
  rcases family_q_cases a b ha hb x with hx | hx <;>
    rcases family_q_cases a b ha hb y with hy | hy
  · rcases hx with ⟨i, hi, hix⟩
    rcases hy with ⟨j, hj, hjy⟩
    exfalso
    have hlt : x.1 < y.1 := hs.1
    have hmem : StrictSemigroupOrder (familyNS a b ha) x.1 y.1 := hs
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hd : y.1 - x.1 = j - i := by omega
    have hdlt : j - i < a + b + 1 := by omega
    exact (family_no_same_level_comparability a b ha hlt hd hdlt) hmem
  · exact ⟨hx, hy⟩
  · exfalso
    rcases hx with ⟨i, hi, hix⟩
    rcases hy with ⟨j, hj, hjy⟩
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hlt : x.1 < y.1 := hs.1
    omega
  · rcases hx with ⟨i, hi, hix⟩
    rcases hy with ⟨j, hj, hjy⟩
    exfalso
    have hlt : x.1 < y.1 := hs.1
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hd : y.1 - x.1 = j - i := by omega
    have hdlt : j - i < a + b + 1 := by omega
    exact (family_no_same_level_comparability a b ha hlt hd hdlt) hs

def familyFirstQ (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 a) : QType (familyNS a b ha) := by
  have hi' := Finset.mem_Icc.mp hi
  refine ⟨(a + b + 1) + i, ?_, ?_⟩
  · rw [familyNS_apery a b ha hb]
    simp only [familyApery, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · omega

def familySecondQ (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 b) : QType (familyNS a b ha) := by
  have hj' := Finset.mem_Icc.mp hj
  refine ⟨2 * (a + b + 1) + a + j, ?_, ?_⟩
  · rw [familyNS_apery a b ha hb]
    simp only [familyApery, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  · omega

lemma family_strictComparable_card (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Finset.univ.filter (fun p : QType (familyNS a b ha) × QType (familyNS a b ha) =>
      p.1 < p.2)).card = familyE a b := by
  classical
  unfold familyE
  symm
  apply Finset.card_bij
    (fun p hp =>
      (familyFirstQ a b ha hb p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
       familySecondQ a b ha hb p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprod := Finset.mem_product.mp hp'.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [family_qtype_lt_iff]
    exact (family_comparability_iff a b ha hprod.1 hprod.2).mpr hp'.2
  · intro p hp q hq heq
    have hprod_p := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hprod_q := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    apply Prod.ext
    · have hv := congrArg (fun z : QType (familyNS a b ha) => z.1)
        (congrArg Prod.fst heq)
      dsimp [familyFirstQ] at hv
      have hp1 := Finset.mem_Icc.mp hprod_p.1
      have hq1 := Finset.mem_Icc.mp hprod_q.1
      omega
    · have hv := congrArg (fun z : QType (familyNS a b ha) => z.1)
        (congrArg Prod.snd heq)
      dsimp [familySecondQ] at hv
      have hp2 := Finset.mem_Icc.mp hprod_p.2
      have hq2 := Finset.mem_Icc.mp hprod_q.2
      omega
  · intro z hz
    have hlt : z.1 < z.2 := (Finset.mem_filter.mp hz).2
    have hlev := family_lt_levels a b ha hb hlt
    rcases hlev.1 with ⟨i, hi, hix⟩
    rcases hlev.2 with ⟨j, hj, hjx⟩
    have hstrict : StrictSemigroupOrder (familyNS a b ha) z.1.1 z.2.1 :=
      (family_qtype_lt_iff a b ha z.1 z.2).mp hlt
    have hcomp : j ≤ i := by
      apply (family_comparability_iff a b ha hi hj).mp
      rw [← hix, ← hjx]
      exact hstrict
    refine ⟨(i, j), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hcomp⟩
    · apply Prod.ext
      · apply Subtype.ext
        change (a + b + 1) + i = z.1.1
        exact hix.symm
      · apply Subtype.ext
        change 2 * (a + b + 1) + a + j = z.2.1
        exact hjx.symm

/-- **Paper 16, `thm:depth2mu`** for the explicit family `S_{m,b}`:
`muhat(Q(S)) = m - 2 - E`. -/
theorem thm_depth2mu_family (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    muHat (P := QType (familyNS a b ha)) =
      ((a + b + 1 : ℕ) : ℤ) - 2 - (familyE a b : ℤ) := by
  have hq : (familyNS a b ha).q ≤ 2 := by
    have hq2 := familyNS_q a b ha hb
    omega
  have hP : PredecessorsMinimal (QType (familyNS a b ha)) :=
    predecessorsMinimal_of_q_le_two (familyNS a b ha) hq
  have h := heightTwo_muHat hP
  rw [family_strictComparable_card a b ha hb] at h
  rw [Q_card, familyNS_mult] at h
  have hcast : (((a + b + 1) - 1 : ℕ) : ℤ) = ((a + b + 1 : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a + b + 1)]
    norm_num
  rw [hcast] at h
  linarith

end

end Paper16
end NumericalSemigroup

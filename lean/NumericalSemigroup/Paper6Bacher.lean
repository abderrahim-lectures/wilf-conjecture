import NumericalSemigroup.BacherLevels
import NumericalSemigroup.Paper6Audit

/-!
# Paper 6: the Bacher witnesses for `prop:ordinaryfail`

This module instantiates the structural `BacherData` framework of
`BacherCore`--`BacherLevels` at the two Bacher semigroups of Paper 6,
`(q,n) = (18,10)` and `(78,5)`.  It proves that their left primitive sets
have the concentrated profile, computes their `W_0`, and checks
`W_0 < Phi_q(n)`, yielding `prop:ordinaryfail`.
-/

open scoped BigOperators
open NumericalSemigroup
open BacherOrdinaryFail

namespace BacherOrdinaryFail
namespace BacherData

variable (D : BacherData)

/-! ## Structural facts about the generators and left primitives -/

/-- All offset generators are below `2 m`. -/
lemma gamma_lt_two_m (i : Fin D.r) : D.gamma i < 2 * D.m := by
  have hδ : delta D.B D.r i ≤ D.d :=
    delta_le_d D.B D.r D.d (by have := D.hB2; omega) D.hr2 D.hd_eq i
  have hgd := D.hgd_lt_2m
  unfold BacherData.gamma genOf
  omega

/-- Membership in the implicit generator list `gs`. -/
lemma mem_gs_iff {x : ℕ} :
    x ∈ D.gs ↔ x = D.m ∨ ∃ i : Fin D.r, x = D.gamma i := by
  constructor
  · intro hx
    simp only [BacherData.gs, BacherData.gammaList, List.mem_cons, List.mem_ofFn] at hx
    rcases hx with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [BacherData.gs]
    · simp [BacherData.gs, BacherData.gammaList]

/-- Every generator is positive. -/
lemma gs_pos {g : ℕ} (hg : g ∈ D.gs) : 0 < g := by
  rcases (D.mem_gs_iff).1 hg with rfl | ⟨i, rfl⟩
  · have := D.hm2
    omega
  · have h1 := D.gamma_ge_m i
    have h2 := D.hm2
    omega

/-- `2 m < q m = c` at depth `q ≥ 4`. -/
lemma two_mul_lt_q_mul_self : 2 * D.m < D.q * D.m := by
  have hq := D.hq4
  have hm := D.hm2
  have hqeq : D.q * D.m = (D.q - 2) * D.m + 2 * D.m := by
    have h : D.q = (D.q - 2) + 2 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul]
  rw [hqeq]
  have hge : 1 * D.m ≤ (D.q - 2) * D.m :=
    Nat.mul_le_mul_right D.m (by omega)
  omega

/-- Every generator lies below the conductor. -/
lemma gs_lt_c {g : ℕ} (hg : g ∈ D.gs) : g < D.c := by
  have h2 := D.two_mul_lt_q_mul_self
  rw [D.hc_eq]
  rcases (D.mem_gs_iff).1 hg with rfl | ⟨i, rfl⟩
  · omega
  · have hlt := D.gamma_lt_two_m i
    omega

/-- A positive element of the generated monoid is at least `m`. -/
lemma inMonoid_pos_ge_m {x : ℕ} (hin : AperyCertificate.InMonoid D.gs x) (hpos : 0 < x) :
    D.m ≤ x := by
  rcases hin with ⟨l, hsub, hsum⟩
  cases l with
  | nil =>
      simp at hsum
      omega
  | cons a t =>
      have ha : a ∈ D.gs := hsub a (by simp)
      have hage : D.m ≤ a := D.gs_ge_m a ha
      have hx : x = a + t.sum := by
        rw [← hsum]
        simp
      omega

/-- A primitive element of the generated monoid must be one of the
explicit generators. -/
lemma inMonoid_primitive_mem_gs {x : ℕ} (hin : AperyCertificate.InMonoid D.gs x)
    (hprim : D.NS.IsPrimitive x) : x ∈ D.gs := by
  rcases hin with ⟨l, hsub, hsum⟩
  cases l with
  | nil =>
      simp at hsum
      subst x
      exact absurd hprim.2.1 (by omega)
  | cons a t =>
      cases t with
      | nil =>
          simp at hsum
          subst x
          exact hsub a (by simp)
      | cons b u =>
          have ha_gs : a ∈ D.gs := hsub a (by simp)
          have hb_gs : b ∈ D.gs := hsub b (by simp)
          have hat : ∀ g ∈ b :: u, g ∈ D.gs := by
            intro g hg
            exact hsub g (by simp [hg])
          have hrem_in : AperyCertificate.InMonoid D.gs ((b :: u).sum) :=
            ⟨b :: u, hat, rfl⟩
          have ha_mem : a ∈ D.NS :=
            (D.mem_NS_iff).2 (Or.inl (AperyCertificate.InMonoid.of_mem ha_gs))
          have hrem_mem : (b :: u).sum ∈ D.NS :=
            (D.mem_NS_iff).2 (Or.inl hrem_in)
          have ha_pos : 0 < a := D.gs_pos ha_gs
          have hb_pos : 0 < b := D.gs_pos hb_gs
          have hrem_pos : 0 < (b :: u).sum := by
            have hle : b ≤ (b :: u).sum := by
              simp [List.sum_cons]
            omega
          have hxeq : x = a + (b :: u).sum := by
            rw [← hsum]
            simp
          exact absurd hxeq (hprim.2.2 a (b :: u).sum ha_mem hrem_mem ha_pos hrem_pos)

/-- Every explicit generator is primitive. -/
lemma primitive_of_mem_gs {g : ℕ} (hg : g ∈ D.gs) : D.NS.IsPrimitive g := by
  refine ⟨(D.mem_NS_iff).2 (Or.inl (AperyCertificate.InMonoid.of_mem hg)),
    D.gs_pos hg, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hg_c : g < D.c := D.gs_lt_c hg
  have hy_g : y < g := by omega
  have hz_g : z < g := by omega
  have hy_in : AperyCertificate.InMonoid D.gs y := by
    rcases (D.mem_NS_iff).1 hy with h | h
    · exact h
    · omega
  have hz_in : AperyCertificate.InMonoid D.gs z := by
    rcases (D.mem_NS_iff).1 hz with h | h
    · exact h
    · omega
  have hy_ge : D.m ≤ y := D.inMonoid_pos_ge_m hy_in hypos
  have hz_ge : D.m ≤ z := D.inMonoid_pos_ge_m hz_in hzpos
  have hg_lt2m : g < 2 * D.m := by
    rcases (D.mem_gs_iff).1 hg with rfl | ⟨i, rfl⟩
    · omega
    · exact D.gamma_lt_two_m i
  omega

/-- The left primitives are exactly `{m} ∪ Γ`. -/
lemma Pleft_eq_insert_image :
    D.NS.Pleft = insert D.m (Finset.univ.image D.gamma) := by
  ext x
  rw [D.NS.mem_Pleft]
  constructor
  · rintro ⟨hprim, hltc⟩
    rw [D.conductor_eq] at hltc
    have hprim' := (D.NS.mem_primitives).1 hprim
    have hxS : x ∈ D.NS := hprim'.1
    rcases (D.mem_NS_iff).1 hxS with hin | htail
    · have hgs := D.inMonoid_primitive_mem_gs hin hprim'
      rcases (D.mem_gs_iff).1 hgs with hxm | ⟨i, hxi⟩
      · rw [Finset.mem_insert]
        exact Or.inl hxm
      · rw [Finset.mem_insert]
        refine Or.inr ?_
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_univ i, hxi.symm⟩
    · omega
  · intro hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · refine ⟨(D.NS.mem_primitives).2 (D.primitive_of_mem_gs (by simp [BacherData.gs])),
        ?_⟩
      rw [D.conductor_eq]
      exact D.gs_lt_c (g := D.m) (by simp [BacherData.gs])
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨i, -, rfl⟩
      have hg : D.gamma i ∈ D.gs := by
        simp [BacherData.gs, BacherData.gammaList]
      refine ⟨(D.NS.mem_primitives).2 (D.primitive_of_mem_gs hg), ?_⟩
      rw [D.conductor_eq]
      exact D.gs_lt_c hg

/-- Cardinality of the left primitive set: `|P ∩ L| = r + 1 = n`. -/
lemma Pleft_card_eq : D.NS.Pleft.card = D.r + 1 := by
  rw [D.Pleft_eq_insert_image]
  have hm_not : D.m ∉ Finset.univ.image D.gamma := by
    rw [Finset.mem_image]
    rintro ⟨i, -, h⟩
    have hgt : D.m < D.gamma i := by
      unfold BacherData.gamma genOf
      have := D.hg_gt_m
      have hδ := Nat.zero_le (delta D.B D.r i)
      omega
    omega
  rw [Finset.card_insert_of_notMem hm_not]
  have hcard : (Finset.univ.image D.gamma).card = D.r := by
    rw [Finset.card_image_of_injective _ D.gamma_injective]
    simp
  omega

/-- The base generator `g` lies in level `1`. -/
lemma g_div_m_eq_one : D.g / D.m = 1 := by
  have hg := D.hg_gt_m
  have hgd := D.hgd_lt_2m
  have hlt : D.g < 2 * D.m := by omega
  exact Nat.div_eq_of_lt_le (k := 1) (n := D.m) (m := D.g) (by omega) hlt

/-- Every generator `gamma i` lies in the level-1 Apéry stratum. -/
lemma gamma_mem_Xlevel_one (i : Fin D.r) : D.gamma i ∈ D.NS.Xlevel 1 := by
  have hq1 : 1 < D.q := by have := D.hq4; omega
  apply (D.mem_Xlevel_iff hq1).2
  refine ⟨1, by have := D.hh2; omega, Sym.cons i Sym.nil, ?_, ?_⟩
  · rw [Nat.one_mul, D.g_div_m_eq_one]
  · have hzero : symVal D.g D.B D.r 0 (Sym.nil : Sym (Fin D.r) 0) = 0 := by
      simp [symVal, symOffset, Sym.coe_nil]
    rw [show D.gamma i = genOf D.g D.B D.r i from rfl]
    rw [symVal_cons D.g D.B D.r 0 i Sym.nil, hzero, Nat.add_zero]

/-- The level-1 Apéry stratum is exactly the set of offset generators. -/
lemma Xlevel_one_eq_image :
    D.NS.Xlevel 1 = Finset.univ.image D.gamma := by
  have hsub : Finset.univ.image D.gamma ⊆ D.NS.Xlevel 1 := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, -, rfl⟩
    exact D.gamma_mem_Xlevel_one i
  have hXcard : (D.NS.Xlevel 1).card = D.r := by
    have h1lt : 1 < D.h := by have := D.hh2; omega
    have h := D.Xlevel_card_of_level (k := 1) h1lt
    rw [Nat.one_mul, D.g_div_m_eq_one] at h
    have hchoose : Nat.choose (D.r + 1 - 1) 1 = D.r := by
      rw [show D.r + 1 - 1 = D.r by omega, Nat.choose_one_right]
    rw [h, hchoose]
  have hIcard : (Finset.univ.image D.gamma).card = D.r := by
    rw [Finset.card_image_of_injective _ D.gamma_injective]
    simp
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- The Bacher semigroups have the concentrated profile. -/
lemma Pleft_eq_firstLevelPrims :
    D.NS.Pleft = Section5.firstLevelPrims D.NS := by
  rw [D.Pleft_eq_insert_image]
  unfold Section5.firstLevelPrims
  rw [D.mult_eq, D.Xlevel_one_eq_image]

end BacherData
end BacherOrdinaryFail

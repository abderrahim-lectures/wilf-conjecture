import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.Paper16TwoGen
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper32FamiliesTwoGen
import NumericalSemigroup.BoundedWilf

/-!
# Paper 17, direction D8: symmetric and almost symmetric semigroups

All declarations in this file are local to `Paper17D8`.  The standard
pseudo-Frobenius set and type are those of `NumericalSemigroup.Paper16`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17D8

open Paper16

noncomputable section

/-- The pseudo-Frobenius elements in the top interval `[c-m,c-1]`. -/
noncomputable def D8TopPF (S : NS) : Finset ℕ := by
  classical
  exact (PF S).filter (fun f => S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1)

/-- Membership in `D8TopPF` is pseudo-Frobenius membership plus the two
interval bounds from the paper. -/
lemma D8mem_topPF {S : NS} {f : ℕ} :
    f ∈ D8TopPF S ↔ f ∈ PF S ∧
      S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1 := by
  classical
  unfold D8TopPF
  simp only [Finset.mem_filter]

/-- Every Apéry element of the top level is maximal in the nonzero Apéry
poset: a larger Apéry element would differ by a positive element below the
multiplicity. -/
lemma D8top_apery_mem_maximalQ (S : NS) {x : ℕ}
    (hx : x ∈ S.Xlevel S.q) : x ∈ S.maximalQ := by
  classical
  have hx' := (S.mem_Xlevel).1 hx
  have hxc := (S.inLevel_q_iff).1 hx'.2
  have hxpos : 0 < x := by
    have hc := S.conductor_pos
    omega
  rw [NS.maximalQ, Finset.mem_filter]
  refine ⟨(NS.mem_Q).2 ⟨hx'.1, Nat.ne_of_gt hxpos⟩, ?_⟩
  rintro ⟨z, hzQ, hxz, hzxS⟩
  have hzA := ((NS.mem_Q).1 hzQ).1
  have hzle := S.apery_le_frob_add_mult hzA
  have hzxpos : 0 < z - x := by omega
  have hmle := S.mult_le hzxS hzxpos
  unfold NS.conductor at hxc
  omega

/-- Subtracting the multiplicity identifies the top Apéry level with the
pseudo-Frobenius numbers in `[c-m,c-1]`. -/
lemma D8top_apery_eq_image_topPF (S : NS) (hq : 2 ≤ S.q) :
    S.Xlevel S.q = (D8TopPF S).image (fun f => f + S.mult) := by
  classical
  ext x
  constructor
  · intro hx
    have hxmax := D8top_apery_mem_maximalQ S hx
    obtain ⟨f, hfPF, hfx⟩ := (maximalQ_iff_PF_add_mult S x).1 hxmax
    have hx' := (S.mem_Xlevel).1 hx
    have hxc := (S.inLevel_q_iff).1 hx'.2
    have hmc : S.mult < S.conductor := S.conductor_gt_mult_of_q_ge_two hq
    have hf_bounds : S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1 := by
      omega
    apply Finset.mem_image.2
    exact ⟨f, (D8mem_topPF).2 ⟨hfPF, hf_bounds⟩, hfx.symm⟩
  · intro hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
    have hf' := (D8mem_topPF).1 hf
    have hmax : f + S.mult ∈ S.maximalQ :=
      (maximalQ_iff_PF_add_mult S (f + S.mult)).2 ⟨f, hf'.1, rfl⟩
    have hA : f + S.mult ∈ S.apery := ((NS.mem_Q).1 (Finset.mem_filter.1 hmax).1).1
    apply (S.mem_Xlevel).2
    refine ⟨hA, (S.inLevel_q_iff).2 ?_⟩
    have hmc : S.mult < S.conductor := S.conductor_gt_mult_of_q_ge_two hq
    omega

/-- The cardinality of the top Apéry level equals the number of
pseudo-Frobenius numbers in `[c-m,c-1]`. -/
lemma D8card_top_apery (S : NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card = (D8TopPF S).card := by
  classical
  rw [D8top_apery_eq_image_topPF S hq]
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.add_right_cancel hab

/-- The top-level count is bounded by the type. -/
lemma D8card_top_apery_le_type (S : NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card ≤ type S := by
  rw [D8card_top_apery S hq]
  unfold D8TopPF type
  exact Finset.card_filter_le _ _

/-- The maximal Apéry element `F+m` belongs to the top level. -/
lemma D8frob_add_mult_mem_top_apery (S : NS) :
    S.frob + S.mult ∈ S.Xlevel S.q := by
  apply (S.mem_Xlevel).2
  refine ⟨S.frob_add_mult_apery, (S.inLevel_q_iff).2 ?_⟩
  unfold NS.conductor
  have hm := S.mult_pos
  omega

/-- **Paper 17, `lem:levelfacts`**.  The first inequality is the existing
weighted-level consequence of Proposition 4.5; the remaining identities use
the split of the top Apéry level into primitive and decomposable elements. -/
theorem D8lem_levelfacts (S : NS) (hq : 2 ≤ S.q) :
    S.q ≤ S.L.card ∧
    S.p S.q ≤ (S.Xlevel S.q).card ∧
    S.alpha S.q = (S.Xlevel S.q).card - S.p S.q ∧
    (S.Xlevel S.q).card = (D8TopPF S).card ∧
    (S.Xlevel S.q).card ≤ type S := by
  have hL : S.q ≤ S.L.card := Paper28Section2.q_le_L_card S
  have hp : S.p S.q ≤ (S.Xlevel S.q).card := by
    rw [S.p_q_eq_card_Xlevel_inter_primitives hq]
    exact Finset.card_le_card (Finset.inter_subset_left)
  have hsplit := S.card_Xlevel_q_split
  have hpq := S.p_q_eq_card_Xlevel_inter_primitives hq
  have ha : S.alpha S.q = S.XqMinusP.card := by
    unfold NS.alpha
    simp
  have halpha : S.alpha S.q = (S.Xlevel S.q).card - S.p S.q := by
    rw [ha, hpq] at *
    omega
  exact ⟨hL, hp, halpha, D8card_top_apery S hq, D8card_top_apery_le_type S hq⟩

/-- The recalled D'Anna--Moscariello bound, kept as an explicit proposition
rather than admitted as a global axiom. -/
def D8DAnnaMoscarielloBound (S : NS) : Prop :=
  2 ≤ S.embeddingDim →
    type S ≤ (S.embeddingDim - 2) * (S.L.card - S.q + 1) + 2

/-- **Paper 17, `lem:danna`**, with the external recalled result supplied
explicitly as a hypothesis. -/
theorem D8lem_danna (S : NS) (he : 2 ≤ S.embeddingDim)
    (h : D8DAnnaMoscarielloBound S) :
    type S ≤ (S.embeddingDim - 2) * (S.L.card - S.q + 1) + 2 := h he

/-- **Paper 17, `prop:q2bound`**.  This is a direct restatement of the
already-proved depth-two estimate in `BoundedWilf`. -/
theorem D8prop_q2bound (S : NS) (hq : S.q = 2) :
    (S.rho : ℤ) ≤ S.W0 ∧ 0 ≤ S.W0 := by
  have h := BoundedWilf.W0_ge_rho_q2 (S := S) hq
  exact ⟨h, le_trans (by positivity) h⟩

/-- Symmetry is defined by the type-one characterization used in the paper. -/
def D8IsSymmetricNS (S : NS) : Prop := type S = 1

/-- Pseudo-symmetry is the explicitly displayed pseudo-Frobenius set, with
`F` even. -/
def D8IsPseudoSymmetric (S : NS) : Prop :=
  Even S.frob ∧ PF S = {S.frob / 2, S.frob}

/-- Irreducibility is the disjunction of symmetry and pseudo-symmetry. -/
def D8IsIrreducible (S : NS) : Prop :=
  D8IsSymmetricNS S ∨ D8IsPseudoSymmetric S

/-- Almost symmetry is the genus/type identity `2g = F+t`. -/
def D8IsAlmostSymmetric (S : NS) : Prop :=
  2 * S.genus = S.frob + type S

/-- The Frobenius number is always pseudo-Frobenius: adding a positive
semigroup element takes it beyond the conductor. -/
lemma D8frob_mem_PF (S : NS) : S.frob ∈ PF S := by
  apply (mem_PF).2
  refine ⟨S.frob_not_mem, ?_⟩
  intro s hs hspos
  apply S.mem_of_conductor_le
  unfold NS.conductor
  omega

/-- Under type one, the unique pseudo-Frobenius number is necessarily `F`. -/
lemma D8PF_eq_singleton_frob_of_type_one (S : NS)
    (ht : type S = 1) : PF S = {S.frob} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ht
  have hf := D8frob_mem_PF S
  rw [ha] at hf
  have hfa : S.frob = a := by simpa using hf
  simpa [hfa] using ha

/-- Every gap can be increased by one semigroup element until it reaches a
pseudo-Frobenius number.  Strong induction is on its distance below `F`. -/
lemma D8gap_reaches_PF (S : NS) {x : ℕ} (hx : x ∉ S) :
    ∃ s ∈ S, ∃ f ∈ PF S, x + s = f := by
  have hxF : x ≤ S.frob := S.le_frob hx
  generalize hn : S.frob - x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
      by_cases hxPF : x ∈ PF S
      · exact ⟨0, S.zero_mem, x, hxPF, by simp⟩
      · rw [mem_PF] at hxPF
        push_neg at hxPF
        obtain ⟨s, hsS, hspos, hsgap⟩ := hxPF hx
        have hsF : x + s ≤ S.frob := S.le_frob hsgap
        have hdist : S.frob - (x + s) < n := by omega
        obtain ⟨t, htS, f, hfPF, hxf⟩ :=
          ih (S.frob - (x + s)) hdist hsgap hsF rfl
        refine ⟨s + t, S.add_mem hsS htS, f, hfPF, ?_⟩
        omega

/-- Under type one, every gap has a semigroup translate equal to `F`. -/
lemma D8gap_reaches_frob_of_type_one (S : NS) (ht : type S = 1)
    {x : ℕ} (hx : x ∉ S) : ∃ s ∈ S, x + s = S.frob := by
  obtain ⟨s, hsS, f, hfPF, hxf⟩ := D8gap_reaches_PF S hx
  have hPF := D8PF_eq_singleton_frob_of_type_one S ht
  rw [hPF] at hfPF
  have hf : f = S.frob := by simpa using hfPF
  exact ⟨s, hsS, by simpa [hf] using hxf⟩

/-- Type one implies the standard reflection characterization of symmetry. -/
lemma D8reflection_of_type_one (S : NS) (ht : type S = 1) :
    BoundedWilf.IsSymmetric S := by
  intro x hxc
  have hxF : x ≤ S.frob := by
    unfold NS.conductor at hxc
    omega
  change x ∈ S ↔ S.frob - x ∉ S
  constructor
  · intro hxS hxcomp
    have hsum : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxF
    have hfS : S.frob ∈ S := by
      rw [← hsum]
      exact S.add_mem hxS hxcomp
    exact S.frob_not_mem hfS
  · intro hxcomp
    by_contra hxS
    obtain ⟨s, hsS, hsf⟩ := D8gap_reaches_frob_of_type_one S ht hxS
    have hs : s = S.frob - x := by omega
    exact hxcomp (hs ▸ hsS)

/-- The multiplicity is a primitive below the conductor at depth at least
two. -/
lemma D8mult_mem_Pleft (S : NS) (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft := by
  apply (S.mem_Pleft).2
  exact ⟨(S.mem_primitives).2 (AperyDiagram.mult_mem_primitives_aux S),
    S.conductor_gt_mult_of_q_ge_two hq⟩

/-- If the multiplicity is the only primitive below the conductor, every
left element is one of the `q` multiples `0,m,...,(q-1)m`. -/
lemma D8L_card_eq_q_of_Pleft_singleton (S : NS) (hq : 2 ≤ S.q)
    (hP : S.Pleft = {S.mult}) : S.L.card = S.q := by
  classical
  have hdiv : ∀ x : ℕ, x ∈ S → x < S.conductor → S.mult ∣ x := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
        intro hxS hxc
        by_cases hx0 : x = 0
        · subst x
          exact dvd_zero S.mult
        by_cases hxprim : S.IsPrimitive x
        · have hxP : x ∈ S.Pleft := (S.mem_Pleft).2
            ⟨(S.mem_primitives).2 hxprim, hxc⟩
          rw [hP] at hxP
          have hxm : x = S.mult := by simpa using hxP
          exact ⟨1, by simp [hxm]⟩
        · rw [NS.IsPrimitive] at hxprim
          push_neg at hxprim
          obtain ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩ :=
            hxprim hxS (Nat.pos_of_ne_zero hx0)
          have hylt : y < x := by omega
          have hzlt : z < x := by omega
          obtain ⟨a, ha⟩ := ih y hylt hyS (by omega)
          obtain ⟨b, hb⟩ := ih z hzlt hzS (by omega)
          exact ⟨a + b, by rw [hxyz, ha, hb, Nat.mul_add]⟩
  let A := (Finset.range S.q).image (fun j => j * S.mult)
  have hAsub : A ⊆ S.L := BoundedWilf.multiples_image_mul_subset_L S
  have hLsub : S.L ⊆ A := by
    intro x hx
    have hx' := (S.mem_L).1 hx
    obtain ⟨k, hk⟩ := hdiv x hx'.1 hx'.2
    have hkq : k < S.q := by
      by_contra hknot
      have hqk : S.q ≤ k := Nat.le_of_not_gt hknot
      have hmul : S.q * S.mult ≤ k * S.mult :=
        Nat.mul_le_mul_right S.mult hqk
      have hcq := S.conductor_le_q_mul
      have hkx : k * S.mult = x := by simpa [Nat.mul_comm] using hk.symm
      omega
    apply Finset.mem_image.2
    exact ⟨k, Finset.mem_range.2 hkq, by simpa [Nat.mul_comm] using hk.symm⟩
  have hLA : S.L = A := Finset.Subset.antisymm hLsub hAsub
  rw [hLA]
  exact BoundedWilf.multiples_image_mul_card S

/-- Two-generated semigroups have vanishing `W0`.  At depth one this is the
existing depth-one formula; otherwise the type-one formulas and the two
possibilities for the left primitive count suffice. -/
lemma D8W0_eq_zero_of_embeddingDim_two_aux (S : NS)
    (he : S.embeddingDim = 2)
    (hsym : D8IsSymmetricNS S)
    (hW : 2 * S.W = ((S.embeddingDim : ℤ) - 2) * (S.conductor : ℤ))
    (hW0 : 2 * S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.conductor : ℤ) +
      2 * (S.q : ℤ) * (S.p S.q : ℤ))
    (hp : S.p S.q ≤ 1) : S.W0 = 0 := by
  by_cases hq : 2 ≤ S.q
  · have heparts := S.embeddingDim_eq_Pleft_add_pq
    have hnpos : 0 < S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, D8mult_mem_Pleft S hq⟩
    have hn : S.Pleft.card = 1 ∨ S.Pleft.card = 2 := by omega
    rcases hn with hn1 | hn2
    · have hp1 : S.p S.q = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn1
      have hm := D8mult_mem_Pleft S hq
      rw [ha] at hm
      have ham : a = S.mult := by
        symm
        simpa using hm
      have hP : S.Pleft = {S.mult} := by simpa [ham] using ha
      have hL := D8L_card_eq_q_of_Pleft_singleton S hq hP
      have hrel := Paper16.prop_22 S
      rw [hp1, hL] at hrel
      have hWzero : S.W = 0 := by
        rw [he] at hW
        norm_num at hW
        linarith
      rw [hWzero] at hrel
      norm_num at hrel
      linarith
    · have hp0 : S.p S.q = 0 := by omega
      rw [hn2, hp0] at hW0
      norm_num at hW0
      linarith
  · have hq1 : S.q = 1 := by have := S.q_pos; omega
    exact BoundedWilf.W0_eq_zero_q1 (S := S) hq1

/-- Common formulas for a type-one semigroup at depth at least two.  The two
Wilf formulas are multiplied by two, avoiding division in `ℤ`. -/
lemma D8symmetric_data (S : NS) (hq : 2 ≤ S.q)
    (hsym : D8IsSymmetricNS S) :
    type S = 1 ∧ 2 * S.L.card = S.conductor ∧
    (S.Xlevel S.q).card = 1 ∧ S.p S.q ≤ 1 ∧
    S.alpha S.q = 1 - S.p S.q ∧
    2 * S.W = ((S.embeddingDim : ℤ) - 2) * (S.conductor : ℤ) ∧
    2 * S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.conductor : ℤ) +
      2 * (S.q : ℤ) * (S.p S.q : ℤ) := by
  have hrefl := D8reflection_of_type_one S hsym
  have hLg := BoundedWilf.IsSymmetric.card_L_eq_genus hrefl
  have hpart := BoundedWilf.L_card_add_genus_eq_conductor S
  have hcL : 2 * S.L.card = S.conductor := by omega
  have hXnon : 0 < (S.Xlevel S.q).card := Finset.card_pos.mpr
    ⟨S.frob + S.mult, D8frob_add_mult_mem_top_apery S⟩
  have hXle := D8card_top_apery_le_type S hq
  have hX : (S.Xlevel S.q).card = 1 := by
    unfold D8IsSymmetricNS at hsym
    rw [hsym] at hXle
    omega
  have hp : S.p S.q ≤ 1 := by
    have h := (D8lem_levelfacts S hq).2.1
    omega
  have ha : S.alpha S.q = 1 - S.p S.q := by
    have h := (D8lem_levelfacts S hq).2.2.1
    omega
  have hcZ : (S.conductor : ℤ) = 2 * (S.L.card : ℤ) := by
    exact_mod_cast hcL.symm
  have hW : 2 * S.W = ((S.embeddingDim : ℤ) - 2) * (S.conductor : ℤ) := by
    unfold NS.W
    rw [hcZ]
    ring
  have hrel := Paper16.prop_22 S
  have heparts := S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast heparts
  unfold NS.W at hrel
  rw [hcZ, heZ] at hrel
  have hW0 : 2 * S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.conductor : ℤ) +
      2 * (S.q : ℤ) * (S.p S.q : ℤ) := by
    rw [hcZ]
    nlinarith [hrel]
  exact ⟨hsym, hcL, hX, hp, ha, hW, hW0⟩

/-- Every semigroup of embedding dimension two has `W0 = 0`. -/
theorem D8W0_eq_zero_of_embeddingDim_two (S : NS)
    (he : S.embeddingDim = 2) : S.W0 = 0 := by
  by_cases hq : 2 ≤ S.q
  · have hchain := Paper16.prop_chain_converse S he
    have ht : D8IsSymmetricNS S := Paper16.type_eq_one_of_chain S hchain
    have hdata := D8symmetric_data S hq ht
    exact D8W0_eq_zero_of_embeddingDim_two_aux S he ht hdata.2.2.2.2.2.1
      hdata.2.2.2.2.2.2 (by omega)
  · have hq1 : S.q = 1 := by have := S.q_pos; omega
    exact BoundedWilf.W0_eq_zero_q1 (S := S) hq1

/-- **Paper 17, `thm:sym`**.  All displayed identities are present; the two
fractional identities are equivalently cleared of denominators. -/
theorem D8thm_sym (S : NS) (hq : 2 ≤ S.q)
    (hsym : D8IsSymmetricNS S) :
    type S = 1 ∧ 2 * S.L.card = S.conductor ∧
    (S.Xlevel S.q).card = 1 ∧ S.p S.q ≤ 1 ∧
    S.alpha S.q = 1 - S.p S.q ∧
    2 * S.W = ((S.embeddingDim : ℤ) - 2) * (S.conductor : ℤ) ∧
    2 * S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.conductor : ℤ) +
      2 * (S.q : ℤ) * (S.p S.q : ℤ) ∧ 0 ≤ S.W0 := by
  have hdata := D8symmetric_data S hq hsym
  refine ⟨hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1,
    hdata.2.2.2.2.1, hdata.2.2.2.2.2.1, hdata.2.2.2.2.2.2, ?_⟩
  by_cases he : S.embeddingDim = 2
  · rw [D8W0_eq_zero_of_embeddingDim_two S he]
  · have he2 := BoundedWilf.two_le_embeddingDim S
    have he3 : 3 ≤ S.embeddingDim := by omega
    have heparts := S.embeddingDim_eq_Pleft_add_pq
    have hn2 : 2 ≤ S.Pleft.card := by
      have hp := hdata.2.2.2.1
      omega
    have hn2Z : (2 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hn2
    have hnZ : (0 : ℤ) ≤ (S.Pleft.card : ℤ) - 2 := by omega
    have hcZ : (0 : ℤ) ≤ (S.conductor : ℤ) := by positivity
    have hprod := mul_nonneg hnZ hcZ
    have htail : (0 : ℤ) ≤ 2 * (S.q : ℤ) * (S.p S.q : ℤ) := by positivity
    linarith [hdata.2.2.2.2.2.2]

/-- **Paper 17, `cor:symeq`**.  Positivity at embedding dimension at least
three follows by separating a positive left-primitive contribution from a
positive top-primitive contribution. -/
theorem D8cor_symeq (S : NS) (hq : 2 ≤ S.q)
    (hsym : D8IsSymmetricNS S) : S.W0 = 0 ↔ S.embeddingDim = 2 := by
  constructor
  · intro hzero
    by_contra he
    have he2 := BoundedWilf.two_le_embeddingDim S
    have he3 : 3 ≤ S.embeddingDim := by omega
    have hdata := D8symmetric_data S hq hsym
    have heparts := S.embeddingDim_eq_Pleft_add_pq
    have hnpos : 0 < S.Pleft.card := Finset.card_pos.mpr
      ⟨S.mult, D8mult_mem_Pleft S hq⟩
    have hn2 : 2 ≤ S.Pleft.card := by
      have hp := hdata.2.2.2.1
      omega
    by_cases hn3 : 3 ≤ S.Pleft.card
    · have hn3Z : (3 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hn3
      have hnZ : (0 : ℤ) < (S.Pleft.card : ℤ) - 2 := by omega
      have hcZ : (0 : ℤ) < (S.conductor : ℤ) := by exact_mod_cast S.conductor_pos
      have hprod := mul_pos hnZ hcZ
      have htail : (0 : ℤ) ≤ 2 * (S.q : ℤ) * (S.p S.q : ℤ) := by positivity
      linarith [hdata.2.2.2.2.2.2]
    · have hn : S.Pleft.card = 2 := by omega
      have hp : 0 < S.p S.q := by omega
      have hqpos := S.q_pos
      have htail : (0 : ℤ) < 2 * (S.q : ℤ) * (S.p S.q : ℤ) := by positivity
      rw [hn] at hdata
      norm_num at hdata
      linarith [hdata.2.2.2.2.2.2]
  · exact D8W0_eq_zero_of_embeddingDim_two S

/-- The Frobenius number is positive for every numerical semigroup in the
project's proper-semigroup model. -/
lemma D8frob_pos (S : NS) : 0 < S.frob := by
  have hm := BoundedWilf.mult_ge_two S
  have hmc := Paper28Section2.mult_le_conductor S
  unfold NS.conductor at hmc
  omega

/-- The explicitly displayed pseudo-symmetric PF set has cardinality two. -/
lemma D8pseudo_type (S : NS) (hps : D8IsPseudoSymmetric S) : type S = 2 := by
  have hF := D8frob_pos S
  have hne : S.frob / 2 ≠ S.frob := by
    have hlt := Nat.div_lt_self hF (by norm_num : 1 < 2)
    omega
  unfold type
  rw [hps.2, Finset.card_pair hne]

/-- The midpoint and Frobenius number are both pseudo-Frobenius under the
pseudo-symmetry hypothesis. -/
lemma D8pseudo_half_mem_PF (S : NS) (hps : D8IsPseudoSymmetric S) :
    S.frob / 2 ∈ PF S := by rw [hps.2]; simp

/-- An even Frobenius number is twice its natural-number half. -/
lemma D8frob_eq_half_add_half {S : NS} (hF : Even S.frob) :
    S.frob = S.frob / 2 + S.frob / 2 := by
  obtain ⟨k, hk⟩ := hF
  have hFk : S.frob = 2 * k := by omega
  have hdiv : S.frob / 2 = k := by
    rw [hFk]
    exact Nat.mul_div_cancel_left k (by decide)
  omega

/-- Pseudo-symmetry gives reflection away from the midpoint. -/
lemma D8pseudo_reflection (S : NS) (hps : D8IsPseudoSymmetric S)
    {x : ℕ} (hxF : x ≤ S.frob) (hxhalf : x ≠ S.frob / 2) :
    x ∈ S ↔ S.frob - x ∉ S := by
  constructor
  · intro hxS hxcomp
    have hsum : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxF
    have hfS : S.frob ∈ S := by
      rw [← hsum]
      exact S.add_mem hxS hxcomp
    exact S.frob_not_mem hfS
  · intro hxcomp
    by_contra hxS
    obtain ⟨s, hsS, f, hfPF, hxf⟩ := D8gap_reaches_PF S hxS
    rw [hps.2] at hfPF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfPF
    rcases hfPF with rfl | rfl
    · have hspos : 0 < s := by
        by_contra hs
        have hs0 : s = 0 := by omega
        subst s
        simp at hxf
        exact hxhalf hxf
      have hhalfPF := D8pseudo_half_mem_PF S hps
      have hadd := ((mem_PF).1 hhalfPF).2 s hsS hspos
      have hFhalf := D8frob_eq_half_add_half hps.1
      have heq : S.frob - x = S.frob / 2 + s := by omega
      exact hxcomp (heq ▸ hadd)
    · have hs : s = S.frob - x := by omega
      exact hxcomp (hs ▸ hsS)

/-- The reflection involution identifies the non-midpoint gaps with the left
part.  Consequently `2|L| = c-1`. -/
lemma D8pseudo_two_L_card (S : NS) (hps : D8IsPseudoSymmetric S) :
    2 * S.L.card = S.conductor - 1 := by
  classical
  have hhalfPF := D8pseudo_half_mem_PF S hps
  have hhalfgap : S.frob / 2 ∉ S := ((mem_PF).1 hhalfPF).1
  have hhalfmem : S.frob / 2 ∈ S.gapsFinset := (S.mem_gapsFinset).2 hhalfgap
  have hFhalf := D8frob_eq_half_add_half hps.1
  have hmap : S.gapsFinset.erase (S.frob / 2) =
      S.L.image (fun x => S.frob - x) := by
    ext y
    rw [Finset.mem_erase, S.mem_gapsFinset, Finset.mem_image]
    constructor
    · rintro ⟨hyhalf, hygap⟩
      have hyF := S.le_frob hygap
      have hxhalf : S.frob - y ≠ S.frob / 2 := by
        intro heq
        apply hyhalf
        omega
      have hxS : S.frob - y ∈ S := by
        have hrefl := D8pseudo_reflection S hps (x := S.frob - y)
          (Nat.sub_le _ _) hxhalf
        apply hrefl.2
        simpa [Nat.sub_sub_self hyF] using hygap
      refine ⟨S.frob - y, (S.mem_L).2 ⟨hxS, ?_⟩, ?_⟩
      · unfold NS.conductor
        omega
      · exact Nat.sub_sub_self hyF
    · rintro ⟨x, hxL, rfl⟩
      have hx' := (S.mem_L).1 hxL
      have hxF : x ≤ S.frob := by unfold NS.conductor at hx'; omega
      have hxhalf : x ≠ S.frob / 2 := by
        intro heq
        subst x
        exact hhalfgap hx'.1
      have hgap : S.frob - x ∉ S := (D8pseudo_reflection S hps hxF hxhalf).1 hx'.1
      refine ⟨?_, hgap⟩
      intro heq
      apply hxhalf
      omega
  have hinj : Set.InjOn (fun x => S.frob - x) (↑S.L : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (S.mem_L).1 (by simpa using hx)
    have hy' := (S.mem_L).1 (by simpa using hy)
    unfold NS.conductor at hx' hy'
    dsimp at hxy
    omega
  have hcard : (S.gapsFinset.erase (S.frob / 2)).card = S.L.card := by
    rw [hmap, Finset.card_image_of_injOn hinj]
  have hgaps : (S.gapsFinset.erase (S.frob / 2)).card + 1 = S.genus := by
    rw [Finset.card_erase_of_mem hhalfmem]
    unfold NS.genus
    have hg := S.gapsFinset_nonempty
    have hgpos : 0 < S.gapsFinset.card := Finset.card_pos.mpr hg
    omega
  have hpart := BoundedWilf.L_card_add_genus_eq_conductor S
  omega

/-- At depth at least three only `F` lies in the top PF interval; at depth two
both pseudo-Frobenius elements lie there. -/
lemma D8pseudo_top_data (S : NS) (hq : 2 ≤ S.q)
    (hps : D8IsPseudoSymmetric S) :
    (3 ≤ S.q → (S.Xlevel S.q).card = 1 ∧ S.p S.q ≤ 1 ∧
      S.alpha S.q = 1 - S.p S.q) ∧
    (S.q = 2 → (S.Xlevel S.q).card = 2 ∧ S.p S.q ≤ 2) := by
  have hFc : S.frob + 1 = S.conductor := rfl
  have hFtop : S.frob ∈ D8TopPF S := by
    apply (D8mem_topPF).2
    refine ⟨D8frob_mem_PF S, ?_, by omega⟩
    have hm := S.mult_pos
    unfold NS.conductor
    omega
  have hFhalf := D8frob_eq_half_add_half hps.1
  have hFpos := D8frob_pos S
  have hne : S.frob / 2 ≠ S.frob := by
    have := Nat.div_lt_self hFpos (by norm_num : 1 < 2)
    omega
  constructor
  · intro hq3
    have hmul : 2 * S.mult ≤ (S.q - 1) * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hlt := BoundedWilf.q_sub_one_mul_lt_conductor S
    have h2m : 2 * S.mult < S.conductor := by omega
    have htop : D8TopPF S = {S.frob} := by
      ext f
      constructor
      · intro hf
        have hf' := (D8mem_topPF).1 hf
        rw [hps.2] at hf'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf'
        rcases hf' with hfcase | hfcase
        · subst f
          exfalso
          unfold NS.conductor at h2m
          omega
        · simpa using hfcase
      · intro hf
        have hfeq : f = S.frob := by simpa using hf
        simpa [hfeq] using hFtop
    have hX : (S.Xlevel S.q).card = 1 := by
      rw [D8card_top_apery S hq, htop]
      simp
    have hp : S.p S.q ≤ 1 := by
      have h := (D8lem_levelfacts S hq).2.1
      omega
    have ha : S.alpha S.q = 1 - S.p S.q := by
      have h := (D8lem_levelfacts S hq).2.2.1
      omega
    exact ⟨hX, hp, ha⟩
  · intro hq2
    have hcq := S.conductor_le_q_mul
    rw [hq2] at hcq
    have hhalfTop : S.frob / 2 ∈ D8TopPF S := by
      apply (D8mem_topPF).2
      refine ⟨D8pseudo_half_mem_PF S hps, ?_, ?_⟩
      · omega
      · omega
    have htop : D8TopPF S = {S.frob / 2, S.frob} := by
      ext f
      constructor
      · intro hf
        have hf' := (D8mem_topPF).1 hf
        rw [hps.2] at hf'
        simpa using hf'.1
      · intro hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact hhalfTop
        · exact hFtop
    have hX : (S.Xlevel S.q).card = 2 := by
      rw [D8card_top_apery S hq, htop, Finset.card_pair hne]
    have hp : S.p S.q ≤ 2 := by
      have h := (D8lem_levelfacts S hq).2.1
      omega
    exact ⟨hX, hp⟩

/-- Common pseudo-symmetric formulas, including both top-level cases. -/
lemma D8pseudosymmetric_data (S : NS) (hq : 2 ≤ S.q)
    (hps : D8IsPseudoSymmetric S) :
    type S = 2 ∧ 2 * S.L.card = S.conductor - 1 ∧
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - 1 ∧
    S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) - 1 +
      (S.q : ℤ) * (S.p S.q : ℤ) ∧ S.p S.q ≤ 2 ∧
    (3 ≤ S.q → (S.Xlevel S.q).card = 1 ∧ S.p S.q ≤ 1 ∧
      S.alpha S.q = 1 - S.p S.q) ∧
    (S.q = 2 → (S.Xlevel S.q).card = 2 ∧ S.p S.q ≤ 2) := by
  have ht := D8pseudo_type S hps
  have hL := D8pseudo_two_L_card S hps
  have hc : S.conductor = 2 * S.L.card + 1 := by
    have hcpos := S.conductor_pos
    omega
  have hcZ : (S.conductor : ℤ) = 2 * (S.L.card : ℤ) + 1 := by exact_mod_cast hc
  have hW : S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - 1 := by
    unfold NS.W
    rw [hcZ]
    ring
  have hrel := Paper16.prop_22 S
  have heparts := S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast heparts
  unfold NS.W at hrel
  rw [hcZ, heZ] at hrel
  have hW0 : S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) - 1 +
      (S.q : ℤ) * (S.p S.q : ℤ) := by nlinarith [hrel]
  have hp : S.p S.q ≤ 2 := by
    have hple := (D8lem_levelfacts S hq).2.1
    have hXle := D8card_top_apery_le_type S hq
    omega
  exact ⟨ht, hL, hW, hW0, hp, D8pseudo_top_data S hq hps⟩

/-- A pseudo-symmetric semigroup cannot have embedding dimension two, since
that would make its type one. -/
lemma D8pseudo_embeddingDim_ge_three (S : NS)
    (hps : D8IsPseudoSymmetric S) : 3 ≤ S.embeddingDim := by
  have he2 := BoundedWilf.two_le_embeddingDim S
  by_contra h
  have he : S.embeddingDim = 2 := by omega
  have ht1 : D8IsSymmetricNS S :=
    Paper16.type_eq_one_of_chain S (Paper16.prop_chain_converse S he)
  have ht2 := D8pseudo_type S hps
  unfold D8IsSymmetricNS at ht1
  omega

/-- Strict positivity of `W0` for pseudo-symmetric semigroups. -/
lemma D8pseudo_W0_pos (S : NS) (hq : 2 ≤ S.q)
    (hps : D8IsPseudoSymmetric S) : 0 < S.W0 := by
  rcases D8pseudosymmetric_data S hq hps with
    ⟨ht, hL, hW, hW0, hp, htop3, htop2⟩
  have he3 := D8pseudo_embeddingDim_ge_three S hps
  have heparts := S.embeddingDim_eq_Pleft_add_pq
  have hnpos : 0 < S.Pleft.card := Finset.card_pos.mpr
    ⟨S.mult, D8mult_mem_Pleft S hq⟩
  have hLq := (D8lem_levelfacts S hq).1
  by_cases hn1 : S.Pleft.card = 1
  · have hp2 : S.p S.q = 2 := by omega
    have hq2 : S.q = 2 := by
      by_contra hqne
      have hq3 : 3 ≤ S.q := by omega
      have hp1 := (htop3 hq3).2.1
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn1
    have hm := D8mult_mem_Pleft S hq
    rw [ha] at hm
    have ham : a = S.mult := by
      symm
      simpa using hm
    have hP : S.Pleft = {S.mult} := by simpa [ham] using ha
    have hLval : S.L.card = 2 := by
      have h := D8L_card_eq_q_of_Pleft_singleton S hq hP
      omega
    rw [hn1, hp2, hq2, hLval] at hW0
    norm_num at hW0
    linarith
  · by_cases hp0 : S.p S.q = 0
    · have hn3 : 3 ≤ S.Pleft.card := by omega
      have hn3Z : (3 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hn3
      have hcoef : (1 : ℤ) ≤ (S.Pleft.card : ℤ) - 2 := by omega
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (show (0 : ℤ) ≤ (S.L.card : ℤ) by positivity)
      have hmul' : (S.L.card : ℤ) ≤
          ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) := by nlinarith [hmul]
      have hL2 : (2 : ℤ) ≤ (S.L.card : ℤ) := by
        have : 2 ≤ S.L.card := le_trans hq hLq
        exact_mod_cast this
      rw [hp0] at hW0
      norm_num at hW0
      linarith
    · by_cases hn2 : S.Pleft.card = 2
      · have hp1 : 1 ≤ S.p S.q := by omega
        have hp1Z : (1 : ℤ) ≤ (S.p S.q : ℤ) := by exact_mod_cast hp1
        have hmul := mul_le_mul_of_nonneg_left hp1Z
          (show (0 : ℤ) ≤ (S.q : ℤ) by positivity)
        have hmul' : (S.q : ℤ) ≤ (S.q : ℤ) * (S.p S.q : ℤ) := by
          nlinarith [hmul]
        have hq2Z : (2 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hq
        rw [hn2] at hW0
        norm_num at hW0
        linarith
      · have hn3 : 3 ≤ S.Pleft.card := by omega
        have hn3Z : (3 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hn3
        have hcoef : (1 : ℤ) ≤ (S.Pleft.card : ℤ) - 2 := by omega
        have hmul := mul_le_mul_of_nonneg_right hcoef
          (show (0 : ℤ) ≤ (S.L.card : ℤ) by positivity)
        have hmul' : (S.L.card : ℤ) ≤
            ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) := by nlinarith [hmul]
        have hL2 : (2 : ℤ) ≤ (S.L.card : ℤ) := by
          have : 2 ≤ S.L.card := le_trans hq hLq
          exact_mod_cast this
        have htail : (0 : ℤ) ≤ (S.q : ℤ) * (S.p S.q : ℤ) := by positivity
        linarith

/-- **Paper 17, `thm:psym`**.  The statement includes the explicit PF set,
both Wilf identities, strict positivity, and the separate depth-two and
higher-depth top-level formulas. -/
theorem D8thm_psym (S : NS) (hq : 2 ≤ S.q)
    (hps : D8IsPseudoSymmetric S) :
    type S = 2 ∧ PF S = {S.frob / 2, S.frob} ∧
    2 * S.L.card = S.conductor - 1 ∧
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - 1 ∧
    S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) - 1 +
      (S.q : ℤ) * (S.p S.q : ℤ) ∧ 0 < S.W0 ∧
    (3 ≤ S.q → (S.Xlevel S.q).card = 1 ∧ S.p S.q ≤ 1 ∧
      S.alpha S.q = 1 - S.p S.q) ∧
    (S.q = 2 → (S.Xlevel S.q).card = 2 ∧ S.p S.q ≤ 2) := by
  have hdata := D8pseudosymmetric_data S hq hps
  exact ⟨hdata.1, hps.2, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1,
    D8pseudo_W0_pos S hq hps, hdata.2.2.2.2.2.1, hdata.2.2.2.2.2.2⟩

/-- **Paper 17, `cor:irreducible`**. -/
theorem D8cor_irreducible (S : NS) (hq : 2 ≤ S.q)
    (hirr : D8IsIrreducible S) : 0 ≤ S.W0 ∧ (S.W0 = 0 ↔ S.embeddingDim = 2) := by
  rcases hirr with hsym | hps
  · exact ⟨(D8thm_sym S hq hsym).2.2.2.2.2.2.2, D8cor_symeq S hq hsym⟩
  · have hpos := D8pseudo_W0_pos S hq hps
    have he3 := D8pseudo_embeddingDim_ge_three S hps
    refine ⟨by omega, ?_⟩
    constructor
    · intro hzero
      omega
    · intro he
      omega

/-- Gaps whose reflection is also a gap; this local definition avoids an
import-name collision between the Paper 28 and Paper 29 project modules. -/
noncomputable def D8SecondTypeGaps (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => S.frob - x ∉ S)

/-- Membership in the local second-type-gap set. -/
lemma D8mem_secondTypeGaps {S : NS} {x : ℕ} :
    x ∈ D8SecondTypeGaps S ↔ x ∉ S ∧ S.frob - x ∉ S := by
  classical
  simp [D8SecondTypeGaps, S.mem_gapsFinset]

/-- Reflection preserves second-type gaps. -/
lemma D8frob_sub_mem_secondTypeGaps {S : NS} {x : ℕ}
    (hx : x ∈ D8SecondTypeGaps S) : S.frob - x ∈ D8SecondTypeGaps S := by
  have hx' := (D8mem_secondTypeGaps).1 hx
  have hle := S.le_frob hx'.1
  apply (D8mem_secondTypeGaps).2
  refine ⟨hx'.2, ?_⟩
  have hsub : S.frob - (S.frob - x) = x := by omega
  rw [hsub]
  exact hx'.1

/-- Gaps whose reflection belongs to the semigroup. -/
noncomputable def D8FirstTypeGaps (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => S.frob - x ∈ S)

/-- Membership in the local first-type-gap set. -/
lemma D8mem_firstTypeGaps {S : NS} {x : ℕ} :
    x ∈ D8FirstTypeGaps S ↔ x ∉ S ∧ S.frob - x ∈ S := by
  classical
  simp [D8FirstTypeGaps, S.mem_gapsFinset]

/-- Every gap has exactly one of the two reflection types. -/
lemma D8gaps_eq_first_union_second (S : NS) :
    S.gapsFinset = D8FirstTypeGaps S ∪ D8SecondTypeGaps S := by
  classical
  ext x
  simp only [Finset.mem_union, D8mem_firstTypeGaps, D8mem_secondTypeGaps,
    S.mem_gapsFinset]
  constructor
  · intro hx
    by_cases h : S.frob - x ∈ S
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

/-- The two reflection types are disjoint. -/
lemma D8disjoint_first_second (S : NS) :
    Disjoint (D8FirstTypeGaps S) (D8SecondTypeGaps S) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact ((D8mem_secondTypeGaps).1 h2).2 ((D8mem_firstTypeGaps).1 h1).2

/-- Reflection identifies first-type gaps with the left part. -/
lemma D8firstType_card (S : NS) : (D8FirstTypeGaps S).card = S.L.card := by
  classical
  have hmap : (D8FirstTypeGaps S).image (fun x => S.frob - x) = S.L := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hx' := (D8mem_firstTypeGaps).1 hx
      have hle := S.le_frob hx'.1
      rw [S.mem_L]
      exact ⟨hx'.2, by unfold NS.conductor; omega⟩
    · intro hy
      have hy' := (S.mem_L).1 hy
      have hyle : y ≤ S.frob := by unfold NS.conductor at hy'; omega
      apply Finset.mem_image.2
      refine ⟨S.frob - y, ?_, by omega⟩
      apply (D8mem_firstTypeGaps).2
      refine ⟨?_, ?_⟩
      · intro hmem
        apply S.frob_not_mem
        have hsum : (S.frob - y) + y = S.frob := by omega
        rw [← hsum]
        exact S.add_mem hmem hy'.1
      · have hsub : S.frob - (S.frob - y) = y := by omega
        rw [hsub]
        exact hy'.1
  have hinj : Set.InjOn (fun x => S.frob - x) (↑(D8FirstTypeGaps S) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ∈ D8FirstTypeGaps S := by simpa using hx
    have hy' : y ∈ D8FirstTypeGaps S := by simpa using hy
    have hxle := S.le_frob ((D8mem_firstTypeGaps).1 hx').1
    have hyle := S.le_frob ((D8mem_firstTypeGaps).1 hy').1
    dsimp at hxy
    omega
  rw [← hmap, Finset.card_image_of_injOn hinj]

/-- The genus/reflection identity `2g = c + |SecondTypeGaps|`. -/
lemma D8two_genus_eq_conductor_add_secondType (S : NS) :
    2 * S.genus = S.conductor + (D8SecondTypeGaps S).card := by
  have hcard : S.genus = S.L.card + (D8SecondTypeGaps S).card := by
    unfold NS.genus
    rw [D8gaps_eq_first_union_second,
      Finset.card_union_of_disjoint (D8disjoint_first_second S), D8firstType_card]
  have hpart := BoundedWilf.L_card_add_genus_eq_conductor S
  omega

/-- Every non-Frobenius PF element is a second-type gap. -/
lemma D8PF_subset_insert_frob_secondType (S : NS) :
    PF S ⊆ insert S.frob (D8SecondTypeGaps S) := by
  intro x hx
  by_cases hxF : x = S.frob
  · exact Finset.mem_insert.2 (Or.inl hxF)
  · apply Finset.mem_insert.2 (Or.inr ((D8mem_secondTypeGaps).2 ⟨?_, ?_⟩))
    · exact ((mem_PF).1 hx).1
    · intro hmem
      apply S.frob_not_mem
      have hle := S.le_frob ((mem_PF).1 hx).1
      have hpos : 0 < S.frob - x := by omega
      have hadd : x + (S.frob - x) = S.frob := by omega
      rw [← hadd]
      exact ((mem_PF).1 hx).2 (S.frob - x) hmem hpos

/-- Under the almost-symmetric genus identity, the PF set is exactly the
Frobenius number together with all second-type gaps. -/
lemma D8almost_PF_eq_insert_frob_secondType (S : NS)
    (ha : D8IsAlmostSymmetric S) :
    PF S = insert S.frob (D8SecondTypeGaps S) := by
  have hgen := D8two_genus_eq_conductor_add_secondType S
  have hFc : S.conductor = S.frob + 1 := rfl
  have hd : (D8SecondTypeGaps S).card = type S - 1 := by
    unfold D8IsAlmostSymmetric at ha
    have htpos : 0 < type S := Finset.card_pos.mpr ⟨S.frob, D8frob_mem_PF S⟩
    omega
  have hFnot : S.frob ∉ D8SecondTypeGaps S := by
    intro hf
    have hf' := (D8mem_secondTypeGaps).1 hf
    have hzero : S.frob - S.frob = 0 := Nat.sub_self _
    have hz : (0 : ℕ) ∉ S := by simpa [hzero] using hf'.2
    exact hz S.zero_mem
  apply Finset.eq_of_subset_of_card_le (D8PF_subset_insert_frob_secondType S)
  rw [Finset.card_insert_of_notMem hFnot]
  have htpos : 0 < type S := Finset.card_pos.mpr ⟨S.frob, D8frob_mem_PF S⟩
  change (D8SecondTypeGaps S).card + 1 ≤ type S
  omega

/-- **PF reflection for almost symmetric semigroups.** -/
lemma D8almost_reflection_PF (S : NS) (ha : D8IsAlmostSymmetric S)
    {f : ℕ} (hf : f ∈ PF S) (hfF : f ≠ S.frob) : S.frob - f ∈ PF S := by
  have hset := D8almost_PF_eq_insert_frob_secondType S ha
  have hf' : f ∈ insert S.frob (D8SecondTypeGaps S) := by rwa [← hset]
  have hfsecond : f ∈ D8SecondTypeGaps S := by
    rcases Finset.mem_insert.1 hf' with h | h
    · exact (hfF h).elim
    · exact h
  have href := D8frob_sub_mem_secondTypeGaps hfsecond
  rw [hset]
  exact Finset.mem_insert.2 (Or.inr href)

/-- **Paper 17, `prop:pfsym`**, including the PF reflection law and both
 equivalences for the location of the top interval. -/
theorem D8prop_pfsym (S : NS) (hq : 3 ≤ S.q)
    (ha : D8IsAlmostSymmetric S) :
    (D8TopPF S = PF S ↔ type S = 1) ∧ (type S = 1 ↔ D8IsSymmetricNS S) ∧
    (∀ f ∈ PF S, f ≠ S.frob → S.frob - f ∈ PF S) := by
  have hq2 : 2 ≤ S.q := by omega
  have hmul : 2 * S.mult ≤ (S.q - 1) * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hlt := BoundedWilf.q_sub_one_mul_lt_conductor S
  have h2m : 2 * S.mult < S.conductor := by omega
  have hFc : S.conductor = S.frob + 1 := rfl
  have hFtop : S.frob ∈ D8TopPF S := by
    apply (D8mem_topPF).2
    refine ⟨D8frob_mem_PF S, ?_, by omega⟩
    have hm := S.mult_pos
    omega
  have hmain : D8TopPF S = PF S ↔ type S = 1 := by
    constructor
    · intro htop
      have hall : ∀ f ∈ PF S, f = S.frob := by
        intro f hf
        by_contra hfF
        have href := D8almost_reflection_PF S ha hf hfF
        have hfTop : f ∈ D8TopPF S := by rw [htop]; exact hf
        have hrefTop : S.frob - f ∈ D8TopPF S := by rw [htop]; exact href
        have hfBounds := (D8mem_topPF).1 hfTop
        have hrefBounds := (D8mem_topPF).1 hrefTop
        have hfFrob : f ≤ S.frob := S.le_frob ((mem_PF).1 hf).1
        have hmc : S.mult < S.conductor := S.conductor_gt_mult_of_q_ge_two hq2
        omega
      have hPF : PF S = {S.frob} := by
        ext f
        constructor
        · intro hf
          simpa using hall f hf
        · intro hf
          have hfeq : f = S.frob := by simpa using hf
          simpa [hfeq] using D8frob_mem_PF S
      unfold type
      rw [hPF]
      simp
    · intro ht
      have hPF := D8PF_eq_singleton_frob_of_type_one S ht
      ext f
      constructor
      · intro hf
        have hfPF := (D8mem_topPF).1 hf |>.1
        rw [hPF] at hfPF
        rw [hPF]
        simpa using hfPF
      · intro hf
        have hfeq : f = S.frob := by simpa [hPF] using hf
        simpa [hfeq] using hFtop
  exact ⟨hmain, Iff.rfl, fun f hf hfF => D8almost_reflection_PF S ha hf hfF⟩

/-- Exact Wilf identities implied by `2g = F+t`. -/
lemma D8almost_W0_identity (S : NS) (ha : D8IsAlmostSymmetric S) :
    2 * S.L.card + type S = S.conductor + 1 ∧
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - (type S : ℤ) + 1 ∧
    S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) +
      (S.q : ℤ) * (S.p S.q : ℤ) - ((type S : ℤ) - 1) := by
  have hpart := BoundedWilf.L_card_add_genus_eq_conductor S
  have hFc : S.conductor = S.frob + 1 := rfl
  have hL : 2 * S.L.card + type S = S.conductor + 1 := by
    unfold D8IsAlmostSymmetric at ha
    omega
  have hLZ : 2 * (S.L.card : ℤ) + (type S : ℤ) = (S.conductor : ℤ) + 1 := by
    exact_mod_cast hL
  have hcZ : (S.conductor : ℤ) = 2 * (S.L.card : ℤ) + (type S : ℤ) - 1 := by
    linarith
  have hW : S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) -
      (type S : ℤ) + 1 := by
    unfold NS.W
    rw [hcZ]
    ring
  have hrel := Paper16.prop_22 S
  have heparts := S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast heparts
  unfold NS.W at hrel
  rw [hcZ, heZ] at hrel
  exact ⟨hL, hW, by nlinarith [hrel]⟩

/-- The strengthened type margin actually required for Paper 17's `W0`
bound.  D'Anna--Moscariello supplies this proposition only after deleting the
`p_q(|L|-q)` summand, so the printed deduction does not establish it. -/
def D8AlmostSymmetricTypeMargin (S : NS) : Prop :=
  (type S : ℤ) + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≤
    ((S.embeddingDim : ℤ) - 2) * ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 2

/-- **Paper 17, `thm:almostsym`, corrected and with explicit margin.**
The final printed nonnegativity of `(e-2)(q-1)-1` is valid only for `e ≥ 3`;
the separate conclusion `0 ≤ W0` also covers `e = 2`. -/
theorem D8thm_almostsym (S : NS) (hq : 2 ≤ S.q)
    (ha : D8IsAlmostSymmetric S) (hmargin : D8AlmostSymmetricTypeMargin S) :
    S.W0 = ((S.Pleft.card : ℤ) - 2) * (S.L.card : ℤ) +
      (S.q : ℤ) * (S.p S.q : ℤ) - ((type S : ℤ) - 1) ∧
    ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) - 1 ≤ S.W0 ∧
    (3 ≤ S.embeddingDim →
      0 ≤ ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) - 1) ∧
    0 ≤ S.W0 := by
  have hid := D8almost_W0_identity S ha
  have heparts := S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast heparts
  have hbound : ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) - 1 ≤ S.W0 := by
    unfold D8AlmostSymmetricTypeMargin at hmargin
    rw [heZ] at hmargin ⊢
    nlinarith [hid.2.2, hmargin]
  have htarget : 3 ≤ S.embeddingDim →
      0 ≤ ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) - 1 := by
    intro he3
    have he3Z : (3 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he3
    have hq2Z : (2 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hq
    have hpos := mul_pos (show (0 : ℤ) < (S.embeddingDim : ℤ) - 2 by omega)
      (show (0 : ℤ) < (S.q : ℤ) - 1 by omega)
    omega
  refine ⟨hid.2.2, hbound, htarget, ?_⟩
  by_cases he : S.embeddingDim = 2
  · rw [D8W0_eq_zero_of_embeddingDim_two S he]
  · have he2 := BoundedWilf.two_le_embeddingDim S
    have he3 : 3 ≤ S.embeddingDim := by omega
    exact le_trans (htarget he3) hbound

/-- The finite exceptional input used only for strictness at `(e,q)=(3,2)`.
It is a proposition, not an axiom; any use is reported as conditional. -/
def D8AlmostSymmetricExceptionalCertificate (S : NS) : Prop :=
  D8IsAlmostSymmetric S → S.embeddingDim = 3 → S.q = 2 → S.W0 ≠ 0

/-- **Paper 17, `cor:almostsymeq`, corrected/conditional.** -/
theorem D8cor_almostsymeq (S : NS) (hq : 2 ≤ S.q)
    (ha : D8IsAlmostSymmetric S) (hmargin : D8AlmostSymmetricTypeMargin S)
    (hcert : D8AlmostSymmetricExceptionalCertificate S) :
    (S.W0 = 0 ↔ S.embeddingDim = 2) ∧ (3 ≤ S.embeddingDim → 1 ≤ S.W0) := by
  have hmain := D8thm_almostsym S hq ha hmargin
  have he2 := BoundedWilf.two_le_embeddingDim S
  have hpos : 3 ≤ S.embeddingDim → 1 ≤ S.W0 := by
    intro he3
    by_cases hexc : S.embeddingDim = 3 ∧ S.q = 2
    · by_contra hnot
      have hz : S.W0 = 0 := by omega
      exact hcert ha hexc.1 hexc.2 hz
    · have he3Z : (3 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he3
      have hq2Z : (2 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hq
      by_cases heq3 : S.embeddingDim = 3
      · have hq3 : 3 ≤ S.q := by
          by_contra h
          exact hexc ⟨heq3, by omega⟩
        have hq3Z : (3 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hq3
        rw [heq3] at hmain
        norm_num at hmain
        linarith [hmain.2.1]
      · have he4 : (4 : ℤ) ≤ (S.embeddingDim : ℤ) := by
          have : 4 ≤ S.embeddingDim := by omega
          exact_mod_cast this
        have hmul := mul_le_mul
          (show (2 : ℤ) ≤ (S.embeddingDim : ℤ) - 2 by omega)
          (show (1 : ℤ) ≤ (S.q : ℤ) - 1 by omega) (by norm_num) (by omega)
        linarith [hmain.2.1, hmul]
  refine ⟨?_, hpos⟩
  constructor
  · intro hz
    by_contra he
    have he3 : 3 ≤ S.embeddingDim := by omega
    have := hpos he3
    omega
  · exact D8W0_eq_zero_of_embeddingDim_two S

/-- Every two-generated semigroup at depth at least two is almost symmetric. -/
lemma D8almost_of_embeddingDim_two (S : NS) (he : S.embeddingDim = 2)
    (hq : 2 ≤ S.q) : D8IsAlmostSymmetric S := by
  have ht : D8IsSymmetricNS S :=
    Paper16.type_eq_one_of_chain S (Paper16.prop_chain_converse S he)
  have hdata := D8symmetric_data S hq ht
  have hpart := BoundedWilf.L_card_add_genus_eq_conductor S
  have hFc : S.conductor = S.frob + 1 := rfl
  unfold D8IsAlmostSymmetric
  unfold D8IsSymmetricNS at ht
  omega

/-- Concrete counterexample to the last nonnegativity sign in the printed
`thm:almostsym`: `<3,4>` is almost symmetric with `e=2`, `q=2`, but the
claimed final quantity is `-1`. -/
theorem D8almostsym_printed_target_counterexample :
    let S := Paper32Families.twoGenNS 3 1 (by norm_num) (by norm_num)
    D8IsAlmostSymmetric S ∧ S.embeddingDim = 2 ∧ 2 ≤ S.q ∧
      ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) - 1 < 0 := by
  intro S
  have hdata := Paper32Families.thm_two_generated 3 1 (by norm_num) (by norm_num)
  have he : S.embeddingDim = 2 := hdata.2.2.1
  have hq : S.q = 2 := by simpa using hdata.2.1
  have ha := D8almost_of_embeddingDim_two S he (by omega)
  exact ⟨ha, he, by omega, by rw [he, hq]; norm_num⟩

end
end Paper17D8
end NumericalSemigroup

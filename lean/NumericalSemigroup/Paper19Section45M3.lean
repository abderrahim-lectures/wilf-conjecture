import NumericalSemigroup.Paper19StrictType
import NumericalSemigroup.Paper9Sparse

/-!
# Paper 19, Sections 4--5 (draft, member m3)

Formalizes the type bounds and depth-equality statements of
`papers/wilf-graph-type.tex` (v7), Sections 4 and 5, on top of the
`NumericalSemigroup.NS` API and the snapshot of the Paper 19 foundational
modules (Section 2/7--8 vocabulary) kept in `snapshot/`.

Recalled results enter as explicit `Prop` hypotheses (`RecSvorayType`,
`RecFGHType`, `RecConj4`, `RecPerfectBasis`); finite censuses are explicit
named predicates. No `sorry`, `admit`, `native_decide`, `unsafe`, `axiom`
or `constant` is used.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper19M3

open Section5

attribute [local instance] Classical.propDecidable

/-! ## Elementary invariants -/

/-- Every numerical semigroup in the project API has multiplicity at least `2`
(the API excludes `ℕ` through `exists_gap`). -/
lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  have hpos := S.mult_pos
  by_contra h
  have hm1 : S.mult = 1 := by omega
  rcases S.exists_gap with ⟨g, hg⟩
  have h1 : 1 ∈ S := by simpa [hm1] using S.mult_mem
  have hall : ∀ n : ℕ, n ∈ S := by
    intro n
    induction n with
    | zero => exact S.zero_mem
    | succ n ih =>
        have hsucc : n + 1 ∈ S.carrier := S.add_mem ih h1
        have hgoal : n + 1 ∈ S := hsucc
        exact hgoal
  exact hg (hall g)

/-- Every numerical semigroup has embedding dimension at least `2`. -/
lemma embeddingDim_ge_two (S : NS) : 2 ≤ S.embeddingDim := by
  classical
  have hm := mult_ge_two S
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hcard_erase : (S.apery.erase 0).card = S.mult - 1 := by
    rw [Finset.card_erase_of_mem h0, S.apery_card]
  have hne : (S.apery.erase 0).Nonempty := by
    rw [← Finset.card_pos, hcard_erase]
    omega
  let x0 := (S.apery.erase 0).min' hne
  have hx0mem : x0 ∈ S.apery.erase 0 := Finset.min'_mem _ _
  have hx0ap : x0 ∈ S.apery := (Finset.mem_erase.mp hx0mem).2
  have hx0ne : x0 ≠ 0 := (Finset.mem_erase.mp hx0mem).1
  have hx0S : x0 ∈ S := ((S.mem_apery).1 hx0ap).1
  have hx0pos : 0 < x0 := Nat.pos_of_ne_zero hx0ne
  have hx0prim : S.IsPrimitive x0 := by
    refine ⟨hx0S, hx0pos, ?_⟩
    intro y z hy hz hyp hzp hsum
    have hyap : y ∈ S.apery :=
      S.mem_apery_of_add_eq hx0ap hy hz hzp hsum
    have hylt : y < x0 := by omega
    have hymem : y ∈ S.apery.erase 0 := Finset.mem_erase.mpr ⟨by omega, hyap⟩
    have hle : x0 ≤ y := Finset.min'_le _ y hymem
    omega
  have hx0ne_m : x0 ≠ S.mult := by
    intro h
    exact S.mult_not_mem_apery (h ▸ hx0ap)
  have hsub : ({S.mult, x0} : Finset ℕ) ⊆ S.primitives := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact S.mult_mem_primitives
    · exact (S.mem_primitives).2 hx0prim
  have hcard := Finset.card_le_card hsub
  have hpair : ({S.mult, x0} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair]
    exact hx0ne_m.symm
  rw [hpair] at hcard
  exact hcard

/-- Embedding dimension is at most the multiplicity. -/
lemma embeddingDim_le_mult (S : NS) : S.embeddingDim ≤ S.mult := by
  classical
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsub : S.primitives.erase S.mult ⊆ S.apery.erase 0 := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    obtain ⟨hxne, hxprim⟩ := hx
    have hxp : S.IsPrimitive x := (S.mem_primitives).1 hxprim
    exact ⟨hxp.2.1.ne', S.primitive_mem_apery hxp hxne⟩
  have hcard := Finset.card_le_card hsub
  have h1 : (S.primitives.erase S.mult).card = S.primitives.card - 1 :=
    Finset.card_erase_of_mem S.mult_mem_primitives
  have h2 : (S.apery.erase 0).card = S.mult - 1 := by
    rw [Finset.card_erase_of_mem h0, S.apery_card]
  have hpos : 1 ≤ S.primitives.card :=
    Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
  calc S.embeddingDim = S.primitives.card := rfl
    _ = (S.primitives.erase S.mult).card + 1 := by
        rw [h1, Nat.sub_add_cancel hpos]
    _ ≤ (S.apery.erase 0).card + 1 := Nat.add_le_add_right hcard 1
    _ = S.mult := by
        rw [h2, Nat.sub_add_cancel (Nat.succ_le_of_lt S.mult_pos)]

/-! ## The depth parameter `tau = |L| - q` -/

lemma tau_eq_sum_deficit (S : NS) :
    S.tau = ∑ r ∈ Finset.Icc 1 (S.mult - 1), Paper9.deficit S r := by
  have hL := Paper9.L_card_eq_q_add_sum_deficit S
  have hq := S.q_le_card_L
  unfold NS.tau
  omega

/-- If `τ = 0`, then `e = m`. -/
lemma embeddingDim_eq_mult_of_tau_zero (S : NS) (hτ : S.tau = 0) :
    S.embeddingDim = S.mult := by
  classical
  have hm := mult_ge_two S
  have hq1 : 1 ≤ S.q := S.q_pos
  have hm_le_c : S.mult ≤ S.conductor := by
    have hgap : S.mult - 1 ∉ S := by
      intro hmem
      have hpos : 0 < S.mult - 1 := by omega
      exact (Nat.not_le_of_lt (Nat.sub_lt (by omega) (by omega) : S.mult - 1 < S.mult)
        (S.mult_le hmem hpos))
    have hle := S.le_frob hgap
    unfold NS.conductor
    omega
  by_cases hq : S.q = 1
  · -- `q = 1`: the semigroup is `{0} ∪ [m,∞)`.
    have hc : S.conductor = S.mult := by
      have hle := S.conductor_le_q_mul
      rw [hq] at hle
      omega
    have hPleft_empty : S.Pleft = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := (S.mem_Pleft).1 hx
      have hxp := (S.mem_primitives).1 hx'.1
      have hxge := S.mult_le hxp.1 hxp.2.1
      have hxlt := hx'.2
      rw [hc] at hxlt
      omega
    have hDq_empty : S.Dq = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := (S.mem_Dq).1 hx
      have hlev := (S.inLevel_q_iff).1 hx'.2.1
      rw [hc] at hlev
      have hxS := hx'.1
      have hxpos : 0 < x := by omega
      have hnotp : ¬ S.IsPrimitive x := by
        intro hp
        exact hx'.2.2 ((S.mem_primitives).2 hp)
      unfold NS.IsPrimitive at hnotp
      push Not at hnotp
      obtain ⟨y, z, hy, hz, hyp, hzp, heq⟩ := hnotp hxS hxpos
      have hyge := S.mult_le hy hyp
      have hzge := S.mult_le hz hzp
      omega
    have hdq0 : S.dq = 0 := by
      unfold NS.dq
      rw [hDq_empty, Finset.card_empty]
    have hpq : S.p S.q = S.mult := by
      have h := S.p_q_add_dq
      omega
    have he := S.embeddingDim_eq_Pleft_add_pq
    rw [he, hPleft_empty, Finset.card_empty, hpq]
    omega
  · -- `q ≥ 2` and `τ = 0`.
    have hq2 : 2 ≤ S.q := by omega
    have hLeq := S.L_eq_multiples_of_tau_zero hτ
    have hmc : S.mult < S.conductor := by
      have hsum := S.conductor_add_rho
      have hr := S.rho_lt_mult
      have hmul : 2 * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult hq2
      omega
    -- positive Apéry elements are at least `c`
    have hapery_ge_c : ∀ y ∈ S.apery, y ≠ 0 → S.conductor ≤ y := by
      intro y hy hyne
      by_contra hlt
      have hylt : y < S.conductor := Nat.lt_of_not_ge hlt
      have hyL : y ∈ S.L := (S.mem_L).2 ⟨((S.mem_apery).1 hy).1, hylt⟩
      rw [hLeq] at hyL
      rcases Finset.mem_image.mp hyL with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hyS : i * S.mult ∈ S := S.mul_mult_mem i
      have hpos : 0 < i * S.mult := by
        have := S.mult_pos
        by_contra h0
        have hzero : i * S.mult = 0 := by omega
        exact hyne hzero
      have hmi : S.mult ≤ i * S.mult := S.mult_le hyS hpos
      have hi0 : i ≠ 0 := by
        intro h0
        subst h0
        simp at hmi
        omega
      have hi1 : 1 ≤ i := by omega
      by_cases hi1eq : i = 1
      · subst hi1eq
        exact S.mult_not_mem_apery (by simpa using hy)
      · have hi2 : 2 ≤ i := by omega
        have hmem : i * S.mult - S.mult ∈ S := by
          have heq : i * S.mult - S.mult = (i - 1) * S.mult := by
            nth_rewrite 1 [show i = (i - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
          rw [heq]
          exact S.mul_mult_mem (i - 1)
        rcases ((S.mem_apery).1 hy).2 with hltm | hnot
        · have := S.mult_le hyS hpos
          omega
        · exact hnot hmem
    -- every `x ∈ X_q` is primitive
    have hXq_prim : ∀ x ∈ S.Xlevel S.q, x ∈ S.primitives := by
      intro x hx
      have hx' := (S.mem_Xlevel).1 hx
      have hxap := hx'.1
      have hlev := (S.inLevel_q_iff).1 hx'.2
      have hxS := ((S.mem_apery).1 hxap).1
      have hxpos : 0 < x := by
        have := S.conductor_pos
        omega
      have hprim : S.IsPrimitive x := by
        refine ⟨hxS, hxpos, ?_⟩
        intro y z hy hz hyp hzp hsum
        have hyap : y ∈ S.apery := S.mem_apery_of_add_eq hxap hy hz hzp hsum
        have hzap : z ∈ S.apery := by
          apply S.mem_apery_of_add_eq hxap hz hy hyp
          omega
        have hyge : S.conductor ≤ y := hapery_ge_c y hyap (by omega)
        have hzge : S.conductor ≤ z := hapery_ge_c z hzap (by omega)
        have hxle : x ≤ S.frob + S.mult := S.apery_le_frob_add_mult hxap
        have hcdef : S.conductor = S.frob + 1 := rfl
        omega
      exact (S.mem_primitives).2 hprim
    have hXq_eq_erase : S.Xlevel S.q = S.apery.erase 0 := by
      ext x
      constructor
      · intro hx
        have hx' := (S.mem_Xlevel).1 hx
        rw [Finset.mem_erase]
        refine ⟨?_, hx'.1⟩
        intro h0
        subst h0
        have hlev := (S.inLevel_q_iff).1 hx'.2
        have := S.conductor_pos
        omega
      · intro hx
        rw [Finset.mem_erase] at hx
        have hxap := hx.2
        have hxne := hx.1
        have hxge := hapery_ge_c x hxap hxne
        have hxlt := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hxap)
        exact (S.mem_Xlevel).2 ⟨hxap, (S.inLevel_q_iff).2 ⟨hxge, hxlt⟩⟩
    have hXq_card : (S.Xlevel S.q).card = S.mult - 1 := by
      rw [hXq_eq_erase, Finset.card_erase_of_mem ((S.mem_apery).2 S.isApery_zero),
        S.apery_card]
    have hPlevel_eq : S.Plevel S.q = S.Xlevel S.q := by
      rw [S.Plevel_q_eq_Xlevel_q_filter hq2]
      apply Finset.filter_true_of_mem
      intro x hx
      exact hXq_prim x hx
    have hp : S.p S.q = S.mult - 1 := by
      unfold NS.p
      rw [hPlevel_eq, hXq_card]
    have hPleft_eq : S.Pleft = {S.mult} := by
      ext x
      constructor
      · intro hx
        have hx' := (S.mem_Pleft).1 hx
        have hxp := (S.mem_primitives).1 hx'.1
        have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxp.1, hx'.2⟩
        rw [hLeq] at hxL
        rcases Finset.mem_image.mp hxL with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        rw [Finset.mem_singleton]
        by_contra hne
        have hpos : 0 < i * S.mult := hxp.2.1
        have hi1 : 1 ≤ i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          simp at hpos
        by_cases hi1eq : i = 1
        · subst hi1eq
          simp at hne
        · have hi2 : 2 ≤ i := by omega
          have hdecomp : i * S.mult = S.mult + (i - 1) * S.mult := by
            nth_rewrite 1 [show i = (i - 1) + 1 by omega]
            rw [Nat.add_mul, one_mul, Nat.add_comm]
          exact hxp.2.2 S.mult ((i - 1) * S.mult) S.mult_mem
            (S.mul_mult_mem (i - 1)) S.mult_pos
            (Nat.mul_pos (by omega) S.mult_pos) hdecomp
      · intro hx
        rw [Finset.mem_singleton] at hx
        subst hx
        refine (S.mem_Pleft).2 ⟨S.mult_mem_primitives, hmc⟩
    have he := S.embeddingDim_eq_Pleft_add_pq
    rw [he, hPleft_eq, Finset.card_singleton, hp]
    omega

/-- If `e < m`, then `τ = |L| - q ≥ 1`. -/
lemma tau_pos_of_embeddingDim_lt_mult (S : NS) (hem : S.embeddingDim < S.mult) :
    1 ≤ S.tau := by
  by_contra h
  have h0 : S.tau = 0 := by omega
  have heq := embeddingDim_eq_mult_of_tau_zero S h0
  omega

end Paper19M3
end NumericalSemigroup

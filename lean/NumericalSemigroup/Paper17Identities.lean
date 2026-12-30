import NumericalSemigroup.Paper17Core

/-!
# Paper 17, Section 2–3: recalled identities and elementary bounds

This module formalizes the following labelled items of
`papers/wilf-homology-resolutions.tex`:

* `prop:45` (recalled Eliahou 2018, re-exported from `Paper16.prop_45` with
  the `q = 1` edge failure recorded);
* `prop:22` (recalled Eliahou--Fromentin 2019, re-exported from `Paper7`);
* `lem:pf` (Marashdeh 2026, proved from `Paper16Maximal`'s unconditional
  description of the maximal Apéry elements);
* `prop:profile`, `prop:gap` (Lemma environments in the paper);
* `lem:genus` (the genus/Apéry-sum formula);
* `thm:typebound`, `cor:typeequality`, `cor:typeineq` (the type vs top-level
  bounds).

All declarations are proved over the project `NS` API; no axiom is added.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Recalled `prop:45` and `prop:22` -/

/-- **Recalled `prop:45`** (Eliahou 2018, Proposition 4.5), for `q ≥ 2`.
The `q = 1` failure of the first displayed sum is recorded by
`prop_45_dq_fails_q1`. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.dq = S.mult - S.p S.q ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i :=
  Paper16.prop_45 S hq

/-- The `q = 1` edge case of `prop:45`: `d_q ≠ ∑_{i=0}^q α_i` at depth one. -/
lemma prop_45_dq_fails_q1 (S : NS) (hq : S.q = 1) :
    S.dq ≠ ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
  Paper16.prop_45_dq_fails_q1 S hq

/-- **Recalled `prop:22`** (Eliahou--Fromentin 2019, Proposition 2.2):
`W(S) = W₀(S) + p_q (|L| - q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper16.prop_22 S

/-! ## Recalled `lem:pf` -/

/-- The semigroup-order maximality predicate on the Apéry set:
`x` is maximal in `Ap(S,m)` under `x ≼_S y ↔ y - x ∈ S`. -/
def IsMaxApery (S : NS) (x : ℕ) : Prop :=
  x ∈ S.apery ∧ ∀ y ∈ S.apery, Paper16.SLe S x y → y = x

/-- **Recalled `lem:pf`** (Marashdeh 2026, Lemma 2.1): the maximal elements
of `Ap(S,m)` under the semigroup order are exactly `f + m` with `f` a
pseudo-Frobenius number. -/
theorem lem_pf (S : NS) (x : ℕ) (hx : x ∈ S.apery) :
    (∀ y ∈ S.apery, Paper16.SLe S x y → y = x) ↔
      ∃ f ∈ Paper16.PF S, x = f + S.mult := by
  by_cases hx0 : x = 0
  · subst x
    constructor
    · intro hmax
      exfalso
      have hy : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
      have hypos : 0 < S.frob + S.mult := by
        have hf : S.frob ≠ 0 := by
          intro hf0
          apply S.frob_not_mem
          rw [hf0]
          exact S.zero_mem
        omega
      have hmem : S.frob + S.mult ∈ S := ((S.mem_apery).1 hy).1
      have hle : Paper16.SLe S 0 (S.frob + S.mult) := ⟨S.frob + S.mult, hmem, by simp⟩
      have := hmax _ hy hle
      omega
    · rintro ⟨f, hf, hfeq⟩
      have hf' := Paper16.mem_PF.mp hf
      have hm := S.mult_pos
      omega
  · constructor
    · intro hmax
      have hxQ : x ∈ S.Q := by
        rw [NS.mem_Q]
        exact ⟨hx, hx0⟩
      have hmaxQ : x ∈ S.maximalQ := by
        unfold NS.maximalQ
        rw [Finset.mem_filter]
        refine ⟨hxQ, ?_⟩
        intro hnon
        rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
        have hzap : z ∈ S.apery := ((NS.mem_Q).mp hzQ).1
        have hle : Paper16.SLe S x z := ⟨z - x, hdiff, by omega⟩
        have := hmax z hzap hle
        omega
      exact (Paper16.maximalQ_iff_PF_add_mult S x).mp hmaxQ
    · intro h
      rcases h with ⟨f, hf, hfeq⟩
      have hxQ : x ∈ S.maximalQ :=
        (Paper16.maximalQ_iff_PF_add_mult S x).mpr ⟨f, hf, hfeq⟩
      unfold NS.maximalQ at hxQ
      rw [Finset.mem_filter] at hxQ
      intro y hy hxy
      rcases hxy with ⟨d, hd, hxd⟩
      by_contra hne
      have hx_le_y : x ≤ y := by omega
      have hgt : x < y := lt_of_le_of_ne hx_le_y (fun hxy => hne hxy.symm)
      have hyQ : y ∈ S.Q := by
        rw [NS.mem_Q]
        refine ⟨hy, ?_⟩
        intro hy0
        subst hy0
        omega
      have hsub : y - x = d := by omega
      exact hxQ.2 ⟨y, hyQ, hgt, by rw [hsub]; exact hd⟩

/-- The type `t(S)` equals the number of maximal elements of the Apéry set. -/
theorem card_maxApery_eq_type (S : NS) :
    (S.apery.filter (fun x => ∀ y ∈ S.apery, Paper16.SLe S x y → y = x)).card =
      Paper16.type S := by
  have h0 : 0 ∉ S.apery.filter (fun x => ∀ y ∈ S.apery, Paper16.SLe S x y → y = x) := by
    rw [Finset.mem_filter]
    rintro ⟨-, hmax⟩
    have hy : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
    have hmem : S.frob + S.mult ∈ S := ((S.mem_apery).1 hy).1
    have hle : Paper16.SLe S 0 (S.frob + S.mult) := ⟨S.frob + S.mult, hmem, by simp⟩
    have := hmax _ hy hle
    have hf : S.frob ≠ 0 := by
      intro hf0
      apply S.frob_not_mem
      rw [hf0]
      exact S.zero_mem
    have hm := S.mult_pos
    omega
  -- the filtered set is `maximalQ`
  have hset : S.apery.filter (fun x => ∀ y ∈ S.apery, Paper16.SLe S x y → y = x) =
      S.maximalQ := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      have hxne : x ≠ 0 := by
        intro h0'; subst x; exact h0 (Finset.mem_filter.mpr hx)
      have hxQ : x ∈ S.Q := by rw [NS.mem_Q]; exact ⟨hx.1, hxne⟩
      unfold NS.maximalQ
      rw [Finset.mem_filter]
      refine ⟨hxQ, ?_⟩
      intro hnon
      rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
      have hzap := ((NS.mem_Q).mp hzQ).1
      have hle : Paper16.SLe S x z := ⟨z - x, hdiff, by omega⟩
      have := hx.2 z hzap hle
      omega
    · intro hx
      unfold NS.maximalQ at hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      refine ⟨((NS.mem_Q).mp hx.1).1, ?_⟩
      intro y hy hxy
      rcases hxy with ⟨d, hd, hxd⟩
      by_contra hne
      have hle : x ≤ y := by omega
      have hgt : x < y := lt_of_le_of_ne hle (fun hxy => hne hxy.symm)
      have hyQ : y ∈ S.Q := by
        rw [NS.mem_Q]
        refine ⟨hy, ?_⟩
        intro hy0; subst hy0; omega
      have hsub : y - x = d := by omega
      exact hx.2 ⟨y, hyQ, hgt, by rw [hsub]; exact hd⟩
  rw [hset]
  exact Paper16.card_maximalQ_eq_type S

/-! ## `lem:genus` -/

/-- **`lem:genus`**: with `w_r = r + m x_r` the Apéry representative in
class `r mod m`, one has `g(S) = ∑_{r=1}^{m-1} x_r` and
`m g(S) = ∑_{w∈Ap} w - m(m-1)/2`. -/
theorem lem_genus (S : NS) :
    S.genus = ∑ r : Fin S.mult, S.kunzCoord r ∧
    S.mult * S.genus = (∑ w ∈ S.apery, w) - S.mult * (S.mult - 1) / 2 :=
  ⟨genus_eq_sum_kunzCoord S, mult_genus_eq_sum_apery_sub S⟩

/-! ## `prop:profile` and `prop:gap` -/

/-- **`prop:profile`** (lemma environment): two profile identities. -/
theorem prop_profile (S : NS) :
    S.W0 = (S.Pleft.card : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        (S.q : ℤ) * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) + (S.rho : ℤ) ∧
      S.W = (S.embeddingDim : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        (S.q : ℤ) * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) + (S.rho : ℤ) := by
  have hpq : S.p S.q ≤ S.mult := by
    have := S.p_q_add_dq
    omega
  have hdq_eq : S.dq = S.mult - S.p S.q := by
    have := S.p_q_add_dq
    omega
  have hdq : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by
    rw [hdq_eq, Nat.cast_sub hpq]
  have he : S.embeddingDim = S.Pleft.card + S.p S.q :=
    S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast he
  have hW0 : S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      (S.q : ℤ) * (S.mult : ℤ) + (S.q : ℤ) * (S.p S.q : ℤ) + (S.rho : ℤ) := by
    unfold NS.W0
    rw [hdq]
    ring
  have hW : S.W = (S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) := rfl
  constructor
  · rw [hW0, heZ]
    ring
  · rw [hW, heZ]
    have hc : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
      have hZ : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
        exact_mod_cast S.conductor_add_rho
      linarith
    rw [hc]
    ring

/-- **`prop:gap`** (lemma environment): the completion-gap identity
`|L| W₀ - (|L| - q)(n |L| - c) = q W`. -/
theorem prop_gap (S : NS) :
    (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) =
      (S.q : ℤ) * S.W := by
  have hpq : S.p S.q ≤ S.mult := by
    have := S.p_q_add_dq
    omega
  have hdq_eq : S.dq = S.mult - S.p S.q := by
    have := S.p_q_add_dq
    omega
  have hdq : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by
    rw [hdq_eq, Nat.cast_sub hpq]
  have hc : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    have hZ : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
      exact_mod_cast S.conductor_add_rho
    linarith
  have hW0 : S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      (S.conductor : ℤ) + (S.q : ℤ) * (S.p S.q : ℤ) := by
    unfold NS.W0
    rw [hdq, hc]
    ring
  have he : (S.embeddingDim : ℤ) =
      (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast S.embeddingDim_eq_Pleft_add_pq
  have hW : S.W = (S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) := rfl
  rw [hW0, hW, he]
  ring

/-! ## Type bound and its corollaries -/

/-- **`thm:typebound`**: for `q ≥ 2`, `t(S) ≥ |X_q| = p_q + α_q =
m - ∑_{i<q} α_i`. -/
theorem thm_typebound (S : NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card ≤ Paper16.type S ∧
    (S.Xlevel S.q).card = S.p S.q + S.alpha S.q ∧
    (S.Xlevel S.q).card = S.mult - ∑ i ∈ Finset.range S.q, S.alpha i :=
  ⟨Xq_card_le_type S hq, Xlevel_q_card_eq_p_add_alpha S hq,
    Xlevel_q_card_eq_mult_sub_sum S hq⟩

/-- The maximal elements of `Ap(S,m)` all lie in the top level `I_q`. -/
def MaxAperyInTop (S : NS) : Prop :=
  ∀ x ∈ S.apery, (∀ y ∈ S.apery, Paper16.SLe S x y → y = x) → S.inLevel S.q x

/-- **`cor:typeequality`**: `t(S) = |X_q|` iff every maximal element of
`Ap(S,m)` lies in `I_q`. -/
theorem cor_typeequality (S : NS) (hq : 2 ≤ S.q) :
    Paper16.type S = (S.Xlevel S.q).card ↔ MaxAperyInTop S := by
  have hcpos := S.conductor_pos
  have hcm : S.mult ≤ S.conductor := S.mult_le S.conductor_mem S.conductor_pos
  -- maximal Apéry elements correspond to PF elements in `[c-m, c-1]`
  have htop : MaxAperyInTop S ↔
      ∀ f ∈ Paper16.PF S, S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1 := by
    constructor
    · intro htop f hf
      have hmemS : f + S.mult ∈ S := by
        have := (Paper16.mem_PF.mp hf).2 S.mult S.mult_mem S.mult_pos
        simpa [Nat.add_comm] using this
      have hap : f + S.mult ∈ S.apery := by
        refine (S.mem_apery).mpr ⟨hmemS, Or.inr ?_⟩
        simpa using (Paper16.mem_PF.mp hf).1
      have hmax : ∀ y ∈ S.apery, Paper16.SLe S (f + S.mult) y → y = f + S.mult := by
        intro y hy hxy
        rcases hxy with ⟨d, hd, hxd⟩
        by_contra hne
        have hle : f + S.mult ≤ y := by omega
        have hgt : f + S.mult < y := lt_of_le_of_ne hle (fun hxy' => hne hxy'.symm)
        have hyQ : y ∈ S.Q := by
          rw [NS.mem_Q]
          refine ⟨hy, ?_⟩
          intro hy0; subst hy0; omega
        have hmemMax : f + S.mult ∈ S.maximalQ :=
          (Paper16.maximalQ_iff_PF_add_mult S (f + S.mult)).mpr ⟨f, hf, rfl⟩
        unfold NS.maximalQ at hmemMax
        rw [Finset.mem_filter] at hmemMax
        have hsub : y - (f + S.mult) = d := by omega
        exact hmemMax.2 ⟨y, hyQ, hgt, by rw [hsub]; exact hd⟩
      have hlev := htop (f + S.mult) hap hmax
      have hiff := (S.inLevel_q_iff).1 hlev
      constructor <;> omega
    · intro hPF x hx hmax
      rcases (lem_pf S x hx).mp hmax with ⟨f, hf, rfl⟩
      have hfi := hPF f hf
      rw [S.inLevel_q_iff]
      constructor <;> omega
  have hfilter_sub : ((Paper16.PF S).filter fun f =>
      S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1) ⊆ Paper16.PF S :=
    Finset.filter_subset _ _
  have hcard : ((Paper16.PF S).filter fun f =>
      S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1).card =
        (S.Xlevel S.q).card := (Xq_card_eq_PF_interval_card S hq).symm
  constructor
  · intro heq
    rw [htop]
    have hcard_le : Paper16.type S ≤
        ((Paper16.PF S).filter fun f =>
          S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1).card := by omega
    have hfeq := Finset.eq_of_subset_of_card_le hfilter_sub hcard_le
    intro f hf
    have : f ∈ ((Paper16.PF S).filter fun f =>
        S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1) := by rw [hfeq]; exact hf
    exact (Finset.mem_filter.mp this).2
  · intro htop'
    rw [htop] at htop'
    have hfeq : (Paper16.PF S).filter (fun f =>
        S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1) = Paper16.PF S := by
      ext f
      constructor
      · intro h; exact (Finset.mem_filter.mp h).1
      · intro hf; exact Finset.mem_filter.mpr ⟨hf, htop' f hf⟩
    unfold Paper16.type
    rw [← hfeq, ← hcard]

/-- **`cor:typeineq`**: equivalent forms of the type bound. -/
theorem cor_typeineq (S : NS) (hq : 2 ≤ S.q) :
    S.dq ≥ S.mult - Paper16.type S + S.alpha S.q ∧
      S.p S.q ≤ Paper16.type S - S.alpha S.q := by
  have htb := thm_typebound S hq
  have hcard : S.p S.q + S.alpha S.q ≤ Paper16.type S := by
    rw [← htb.2.1]; exact htb.1
  have hdq_eq : S.dq = S.mult - S.p S.q := by
    have := S.p_q_add_dq
    omega
  have hpq_le : S.p S.q ≤ S.mult := by
    have := S.p_q_add_dq
    omega
  have htype_le : Paper16.type S ≤ S.mult := by
    rw [← Paper16.card_maximalQ_eq_type S]
    have hsub : S.maximalQ ⊆ S.apery := by
      intro x hx
      unfold NS.maximalQ at hx
      rw [Finset.mem_filter] at hx
      exact ((NS.mem_Q).mp hx.1).1
    exact le_trans (Finset.card_le_card hsub) (by rw [S.apery_card])
  have halpha_le : S.alpha S.q ≤ Paper16.type S := by omega
  constructor
  · rw [hdq_eq]
    omega
  · omega

end

end Paper17
end NumericalSemigroup

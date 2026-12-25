import NumericalSemigroup.Paper29Core

/-!
# Paper 29: finite and structural small-window exclusions

This file provides kernel-checked proofs of the finite-window statements used
in `prop:d2ell-wilf` and `cor:affine-windows` of
`papers/wilf-positioned-semigroups.tex`.

The exclusions are derived structurally (no enumeration and no oracle):

* `genus_le_three_defect_le`, `smallest_counterexample_unique` and the `O5`
  invariants establish that every counterexample to `d ≤ 2|L|` has genus at
  least four and that `O5 = {0} ∪ [5,∞)` is the unique one of genus four.
* `ell3_c16_edim_ge_six`, `ell3_c17_edim_ge_six`, `ell4_c21_edim_ge_six`
  show that every numerical semigroup in the three residual `(ℓ,c)` cells
  forced by `d ≤ 2ℓ + 4` and `d ≤ 2ℓ + 5` has embedding dimension at least
  six.  In particular the genus-13 tuple and all three genus ≤ 17 pairs are
  impossible.
* `genus13TupleExcluded_finite` and `genus17PairsExcluded_finite` are stated
  in the exact shape of the exclusion predicates of `Paper29Affine`.

All declarations are proved from the project's `NumericalSemigroup.NS` base
(`Basic`, `Paper29Core`); no external hypotheses are used.
-/
open NumericalSemigroup
namespace NumericalSemigroup.Paper29Finite


def O5Carrier : Set ℕ := {n : ℕ | n = 0 ∨ 5 ≤ n}

theorem O5Carrier_add {a b : ℕ} (ha : a ∈ O5Carrier) (hb : b ∈ O5Carrier) :
    a + b ∈ O5Carrier := by
  rcases ha with rfl | ha5
  · simpa using hb
  · exact Or.inr (by omega)

theorem O5Carrier_finite_compl : {n : ℕ | n ∉ O5Carrier}.Finite := by
  have hsub : {n : ℕ | n ∉ O5Carrier} ⊆ ↑(Finset.range 5) := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hn (Or.inr (by omega))
  exact (Finset.finite_toSet (Finset.range 5)).subset hsub

def O5 : NS where
  carrier := O5Carrier
  zero_mem := Or.inl rfl
  add_mem := fun ha hb => O5Carrier_add ha hb
  finite_compl := O5Carrier_finite_compl
  exists_gap := ⟨1, by rintro (h | h) <;> omega⟩

example (n : ℕ) : n ∈ O5 ↔ n = 0 ∨ 5 ≤ n := Iff.rfl

lemma O5_gapsFinset : O5.gapsFinset = ({1,2,3,4} : Finset ℕ) := by
  ext n
  rw [O5.mem_gapsFinset]
  constructor
  · intro hn
    have h : n = 0 ∨ 5 ≤ n → False := fun hh => hn hh
    have : ¬ (n = 0 ∨ 5 ≤ n) := h
    by_contra hmem
    have h1 : n ≠ 0 := fun h0 => hn (Or.inl h0)
    have h2 : n < 5 := by
      by_contra hge
      exact hn (Or.inr (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    omega
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      (intro hn; rcases hn with h0 | h5 <;> omega)

lemma O5_genus : O5.genus = 4 := by
  unfold NS.genus
  rw [O5_gapsFinset]
  decide

lemma O5_frob : O5.frob = 4 := by
  apply le_antisymm
  · have hmem : O5.frob ∈ ({1,2,3,4} : Finset ℕ) := by
      rw [← O5_gapsFinset]; exact (O5.mem_gapsFinset).2 O5.frob_not_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · apply O5.le_frob
    rintro (h | h) <;> omega

lemma O5_conductor : O5.conductor = 5 := by
  unfold NS.conductor; rw [O5_frob]

lemma O5_mult : O5.mult = 5 := by
  apply le_antisymm
  · exact O5.mult_le (Or.inr (le_refl 5)) (by omega)
  · by_contra h
    have hle : O5.mult < 5 := by omega
    have hmem : O5.mult ∈ O5 := O5.mult_mem
    have hc : O5.mult ∈ O5Carrier := hmem
    rcases hc with h0 | h5
    · exact (O5.mult_pos).ne' h0
    · omega

lemma O5_L : O5.L = {0} := by
  ext n
  rw [O5.mem_L, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hlt⟩
    rw [O5_conductor] at hlt
    rcases hn with h0 | h5
    · exact h0
    · omega
  · intro h; subst h; exact ⟨Or.inl rfl, by rw [O5_conductor]; omega⟩

lemma O5_L_card : O5.L.card = 1 := by rw [O5_L]; decide

lemma O5_q : O5.q = 1 := by
  unfold NS.q
  rw [O5_conductor, O5_mult]

lemma O5_rho : O5.rho = 0 := by
  unfold NS.rho
  rw [O5_q, O5_mult, O5_conductor]




noncomputable def secondType (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => S.frob - x ∉ S)

noncomputable def defect (S : NS) : ℕ := (secondType S).card

lemma mem_secondType {S : NS} {x : ℕ} :
    x ∈ secondType S ↔ x ∉ S ∧ S.frob - x ∉ S := by
  classical
  unfold secondType
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    exact ⟨(S.mem_gapsFinset).1 h'.1, h'.2⟩
  · intro h
    have hxle : x ≤ S.frob := S.le_frob h.1
    exact Finset.mem_filter.mpr ⟨(S.mem_gapsFinset).2 h.1, h.2⟩

lemma zero_mem_L (S : NS) : 0 ∈ S.L :=
  (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩

lemma L_card_pos (S : NS) : 0 < S.L.card :=
  Finset.card_pos.mpr ⟨0, zero_mem_L S⟩

lemma L_card_add_genus_eq_conductor (S : NS) :
    S.L.card + S.genus = S.conductor := by
  classical
  have hfilter : (Finset.range S.conductor).filter (fun n => n ∈ S) = S.L := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, NS.mem_L]
    tauto
  have hfilter2 : (Finset.range S.conductor).filter (fun n => n ∉ S) = S.gapsFinset := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, S.mem_gapsFinset]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      exact ⟨Nat.lt_succ_of_le (S.le_frob h), h⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range S.conductor) (p := fun n => n ∈ S)
  rw [hfilter, hfilter2, Finset.card_range] at h
  unfold NS.genus
  omega

lemma genus_eq_L_card_add_defect (S : NS) :
    S.genus = S.L.card + defect S := by
  classical
  set G := S.gapsFinset
  set A : Finset ℕ := S.L.image (fun x => S.frob - x)
  have hmap : ∀ x ∈ S.L, S.frob - x ∈ G := by
    intro x hxL
    have hx := (S.mem_L).1 hxL
    have hxle : x ≤ S.frob := by
      have h := hx.2; unfold NS.conductor at h; omega
    have hnot : S.frob - x ∉ S := by
      intro hmem
      have hsum : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxle
      have hF : S.frob ∈ S := by
        rw [← hsum]
        exact S.add_mem hx.1 hmem
      exact S.frob_not_mem hF
    exact (S.mem_gapsFinset).2 hnot
  have hinj : Set.InjOn (fun x => S.frob - x) (↑S.L : Set ℕ) := by
    intro x hx y hy hxy
    have hxL : x ∈ S.L := by simpa using hx
    have hyL : y ∈ S.L := by simpa using hy
    have hxle : x ≤ S.frob := by
      have h := (S.mem_L).1 hxL; unfold NS.conductor at h; omega
    have hyle : y ≤ S.frob := by
      have h := (S.mem_L).1 hyL; unfold NS.conductor at h; omega
    dsimp at hxy
    omega
  have hAcard : A.card = S.L.card := by
    dsimp [A]
    exact Finset.card_image_of_injOn hinj
  have hAeq : A = G.filter (fun x => S.frob - x ∈ S) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hyL, rfl⟩ := hx
      have hy := (S.mem_L).1 hyL
      have hyle : y ≤ S.frob := by
        have h := hy.2; unfold NS.conductor at h; omega
      have hxG := hmap y hyL
      rw [Finset.mem_filter]
      refine ⟨hxG, ?_⟩
      have : S.frob - (S.frob - y) = y := by omega
      rw [this]
      exact hy.1
    · intro hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxG, hxS⟩ := hx
      have hxnotS : x ∉ S := (S.mem_gapsFinset).1 hxG
      have hxle : x ≤ S.frob := S.le_frob hxnotS
      rw [Finset.mem_image]
      refine ⟨S.frob - x, ?_, ?_⟩
      · rw [S.mem_L]
        refine ⟨hxS, ?_⟩
        unfold NS.conductor; omega
      · omega
  have hsecond : secondType S = G.filter (fun x => S.frob - x ∉ S) := by
    classical
    unfold secondType
    ext x
    simp only [Finset.mem_filter]
    tauto
  have hpart := Finset.card_filter_add_card_filter_not
    (s := G) (p := fun x => S.frob - x ∈ S)
  have hcardsum : S.L.card + defect S = G.card := by
    unfold defect
    rw [hsecond]
    rw [← hpart]
    have h1 : (G.filter (fun x => S.frob - x ∈ S)).card = A.card := by
      rw [hAeq]
    rw [h1, hAcard]
  have hGcard : G.card = S.genus := rfl
  omega

lemma conductor_eq_two_L_add_defect (S : NS) :
    S.conductor = 2 * S.L.card + defect S := by
  have h1 := L_card_add_genus_eq_conductor S
  have h2 := genus_eq_L_card_add_defect S
  omega

lemma two_genus_eq_conductor_add_defect (S : NS) :
    2 * S.genus = S.conductor + defect S := by
  have h1 := L_card_add_genus_eq_conductor S
  have h2 := genus_eq_L_card_add_defect S
  omega

lemma defect_le_two_iff_three_conductor (S : NS) :
    defect S ≤ 2 * S.L.card ↔ 4 * S.genus ≤ 3 * S.conductor := by
  have h1 := L_card_add_genus_eq_conductor S
  have h2 := genus_eq_L_card_add_defect S
  have h3 := conductor_eq_two_L_add_defect S
  omega

lemma genus_pos (S : NS) : 0 < S.genus := by
  classical
  obtain ⟨x, hx⟩ := S.gapsFinset_nonempty
  have hx0 : x ≠ 0 := by
    intro h; subst h
    exact (S.mem_gapsFinset).1 hx S.zero_mem
  have hpos : 0 < x := Nat.pos_of_ne_zero hx0
  exact Finset.card_pos.mpr ⟨x, hx⟩

lemma L_card_le_genus (S : NS) : S.L.card ≤ S.genus := by
  classical
  have hmap : ∀ x ∈ S.L, S.frob - x ∈ S.gapsFinset := by
    intro x hxL
    have hx := (S.mem_L).1 hxL
    have hxle : x ≤ S.frob := by
      have h := hx.2; unfold NS.conductor at h; omega
    have hnot : S.frob - x ∉ S := by
      intro hmem
      have hsum : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxle
      have hF : S.frob ∈ S := by
        rw [← hsum]
        exact S.add_mem hx.1 hmem
      exact S.frob_not_mem hF
    exact (S.mem_gapsFinset).2 hnot
  have hinj : Set.InjOn (fun x => S.frob - x) (↑S.L : Set ℕ) := by
    intro x hx y hy hxy
    have hxL : x ∈ S.L := by simpa using hx
    have hyL : y ∈ S.L := by simpa using hy
    have hxle : x ≤ S.frob := by
      have h := (S.mem_L).1 hxL; unfold NS.conductor at h; omega
    have hyle : y ≤ S.frob := by
      have h := (S.mem_L).1 hyL; unfold NS.conductor at h; omega
    dsimp at hxy
    omega
  have hcard : (S.L.image (fun x => S.frob - x)).card = S.L.card :=
    Finset.card_image_of_injOn hinj
  have hsub : S.L.image (fun x => S.frob - x) ⊆ S.gapsFinset := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hxL, rfl⟩ := hy
    exact hmap x hxL
  calc S.L.card = (S.L.image (fun x => S.frob - x)).card := hcard.symm
    _ ≤ S.gapsFinset.card := Finset.card_le_card hsub
    _ = S.genus := rfl

lemma conductor_le_two_genus (S : NS) : S.conductor ≤ 2 * S.genus := by
  have h1 := L_card_add_genus_eq_conductor S
  have h2 := L_card_le_genus S
  omega

lemma genus_le_three_defect_le (S : NS) (hg : S.genus ≤ 3) :
    defect S ≤ 2 * S.L.card := by
  rw [defect_le_two_iff_three_conductor]
  have hc : S.conductor ≤ 2 * S.genus := conductor_le_two_genus S
  have hcge : S.genus + 1 ≤ S.conductor := by
    have h1 := L_card_add_genus_eq_conductor S
    have h2 := L_card_pos S
    omega
  omega

lemma genus_four_defect_le_or_carrier (S : NS) (hg : S.genus = 4) :
    defect S ≤ 2 * S.L.card ∨ S.carrier = {n : ℕ | n = 0 ∨ 5 ≤ n} := by
  by_cases hle : defect S ≤ 2 * S.L.card
  · exact Or.inl hle
  · right
    have hlt : 3 * S.conductor < 4 * S.genus := by
      by_contra h
      apply hle
      rw [defect_le_two_iff_three_conductor]
      omega
    have hc_le : S.conductor ≤ 8 := by
      have := conductor_le_two_genus S; omega
    have hc_ge : 5 ≤ S.conductor := by
      have h1 := L_card_add_genus_eq_conductor S
      have h2 := L_card_pos S
      omega
    have hc : S.conductor = 5 := by omega
    have hLcard : S.L.card = 1 := by
      have h1 := L_card_add_genus_eq_conductor S
      omega
    have hL0 : S.L = {0} := by
      have hsub : ({0} : Finset ℕ) ⊆ S.L := by
        intro x hx
        rw [Finset.mem_singleton] at hx; subst hx
        exact zero_mem_L S
      have hcard : ({0} : Finset ℕ).card = 1 := by simp
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    ext n
    constructor
    · intro hn
      by_cases hlt : n < S.conductor
      · have hnL : n ∈ S.L := (S.mem_L).2 ⟨hn, hlt⟩
        rw [hL0] at hnL
        rw [Finset.mem_singleton] at hnL
        exact Or.inl hnL
      · exact Or.inr (by omega)
    · rintro (rfl | h5)
      · exact S.zero_mem
      · exact S.mem_of_conductor_le (by omega)


/-! ## `O5` invariants and smallest counterexample -/

lemma O5_Pleft : O5.Pleft = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h := (O5.mem_Pleft).1 hx
  have hp := (O5.mem_primitives).1 h.1
  have hxS : x ∈ O5 := hp.1
  have hpos : 0 < x := hp.2.1
  have hlt : x < O5.conductor := h.2
  rw [O5_conductor] at hlt
  rcases hxS with h0 | h5
  · omega
  · omega

lemma O5_Dq : O5.Dq = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h := (O5.mem_Dq).1 hx
  obtain ⟨hxS, hxin, hxnotprim⟩ := h
  have hxin' := (O5.inLevel_q_iff).1 hxin
  have hge : O5.conductor ≤ x := hxin'.1
  have hlt : x < O5.conductor + O5.mult := hxin'.2
  rw [O5_conductor] at hge hlt
  rw [O5_mult] at hlt
  apply hxnotprim
  rw [O5.mem_primitives]
  refine ⟨hxS, by omega, ?_⟩
  intro y z hy hz hyp hzp heq
  have hy5 : 5 ≤ y := by
    rcases hy with h0 | h5
    · omega
    · exact h5
  have hz5 : 5 ≤ z := by
    rcases hz with h0 | h5
    · omega
    · exact h5
  omega

lemma O5_dq : O5.dq = 0 := by
  unfold NS.dq
  rw [O5_Dq]
  simp

lemma O5_pq : O5.p O5.q = 5 := by
  have h := O5.p_q_add_dq
  rw [O5_dq, O5_mult, O5_q] at h
  rw [O5_q]
  omega

lemma O5_embeddingDim : O5.embeddingDim = 5 := by
  have h := O5.embeddingDim_eq_Pleft_add_pq
  rw [O5_Pleft] at h
  simp only [Finset.card_empty] at h
  rw [O5_pq] at h
  simpa using h

lemma O5_defect : defect O5 = 3 := by
  have h := genus_eq_L_card_add_defect O5
  rw [O5_genus, O5_L_card] at h
  omega

lemma O5_W0 : O5.W0 = 0 := by
  unfold NS.W0
  rw [O5_Pleft, O5_L_card, O5_q, O5_dq, O5_rho]
  simp

lemma O5_W : O5.W = 0 := by
  unfold NS.W
  rw [O5_embeddingDim, O5_L_card, O5_conductor]
  norm_num

lemma O5_fails_bound : ¬ defect O5 ≤ 2 * O5.L.card := by
  rw [O5_defect, O5_L_card]
  norm_num

lemma counterexample_min_genus (S : NS) (h : 2 * S.L.card < defect S) :
    4 ≤ S.genus := by
  by_contra hlt
  have hle : S.genus ≤ 3 := by omega
  have hb := genus_le_three_defect_le S hle
  omega

lemma genus_four_counterexample_eq_O5 (S : NS) (hg : S.genus = 4)
    (h : 2 * S.L.card < defect S) : S.carrier = O5.carrier := by
  have hb := genus_four_defect_le_or_carrier S hg
  rcases hb with hle | heq
  · omega
  · exact heq

lemma genus_four_counterexample_invariants (S : NS) (hg : S.genus = 4)
    (h : 2 * S.L.card < defect S) :
    S.L.card = 1 ∧ defect S = 3 ∧ S.conductor = 5 := by
  have h1 := L_card_add_genus_eq_conductor S
  have h2 := conductor_eq_two_L_add_defect S
  have h3 := L_card_pos S
  omega

lemma smallest_counterexample_unique (S : NS) (h : 2 * S.L.card < defect S) :
    4 ≤ S.genus ∧ (S.genus = 4 → S.carrier = O5.carrier) :=
  ⟨counterexample_min_genus S h, fun hg => genus_four_counterexample_eq_O5 S hg h⟩



/-! ## Depth `q` helpers -/

lemma q_sub_one_mul_lt_conductor (S : NS) :
    (S.q - 1) * S.mult < S.conductor := by
  have h := S.conductor_add_rho
  have hr := S.rho_lt_mult
  have hq := S.q_pos
  have hqeq : S.q = (S.q - 1) + 1 := by omega
  have hmul : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
    conv_lhs => rw [hqeq]
    rw [add_mul, one_mul]
  omega

lemma q_eq_one_L_eq_singleton (S : NS) (hq : S.q = 1) : S.L = {0} := by
  have hc : S.conductor = S.mult := by
    have h := S.conductor_eq_q_mul_sub_rho
    rw [hq] at h
    have hr := S.rho_lt_mult
    have hle : S.mult ≤ S.conductor := by
      have := S.conductor_mem
      have hcp := S.conductor_pos
      exact S.mult_le this hcp
    omega
  ext x
  rw [S.mem_L, Finset.mem_singleton]
  constructor
  · rintro ⟨hxS, hxc⟩
    by_contra hx0
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxm := S.mult_le hxS hxpos
    omega
  · intro hx; subst hx
    exact ⟨S.zero_mem, S.conductor_pos⟩

lemma two_le_q_of_two_le_L_card (S : NS) (h : 2 ≤ S.L.card) : 2 ≤ S.q := by
  by_contra hqlt
  have hqpos := S.q_pos
  have hq1 : S.q = 1 := by omega
  have hL := q_eq_one_L_eq_singleton S hq1
  rw [hL, Finset.card_singleton] at h
  omega

lemma L_card_ge_q (S : NS) : S.q ≤ S.L.card := by
  classical
  let A : Finset ℕ := (Finset.range S.q).image (fun j => j * S.mult)
  have hAsub : A ⊆ S.L := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    refine (S.mem_L).2 ⟨S.mul_mult_mem j, ?_⟩
    have hjle : j ≤ S.q - 1 := by omega
    have hle : j * S.mult ≤ (S.q - 1) * S.mult := Nat.mul_le_mul_right _ hjle
    have hlt := q_sub_one_mul_lt_conductor S
    omega
  have hAcard : A.card = S.q := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Nat.eq_of_mul_eq_mul_right S.mult_pos hab
  rw [← hAcard]
  exact Finset.card_le_card hAsub

lemma two_mul_lt_conductor_of_q_eq_three (S : NS) (hq : S.q = 3) :
    2 * S.mult < S.conductor := by
  have h := q_sub_one_mul_lt_conductor S
  rw [hq] at h
  simpa using h

lemma three_mul_lt_conductor_of_q_eq_four (S : NS) (hq : S.q = 4) :
    3 * S.mult < S.conductor := by
  have h := q_sub_one_mul_lt_conductor S
  rw [hq] at h
  simpa using h

lemma mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hyp hzp heq
  have hym := S.mult_le hy hyp
  have hzm := S.mult_le hz hzp
  omega

/-! ## The `q = 2` bound on `d_q` -/

lemma q2_mult_lt_conductor (S : NS) (hq : S.q = 2) : S.mult < S.conductor := by
  have h := S.conductor_add_rho
  rw [hq] at h
  have hr := S.rho_lt_mult
  omega

lemma q2_Pleft_eq_L_erase_zero (S : NS) (hq : S.q = 2) :
    S.Pleft = S.L.erase 0 := by
  classical
  have hc2m : S.conductor ≤ 2 * S.mult := by
    have h := S.conductor_le_q_mul
    rw [hq] at h
    simpa using h
  ext x
  rw [S.mem_Pleft]
  constructor
  · intro hx
    have hp := (S.mem_primitives).1 hx.1
    have hlt := hx.2
    rw [Finset.mem_erase]
    refine ⟨fun h0 => ?_, (S.mem_L).2 ⟨hp.1, hlt⟩⟩
    rw [h0] at hp
    exact absurd hp.2.1 (Nat.lt_irrefl 0)
  · intro hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hx0, hxL⟩ := hx
    have hx' := (S.mem_L).1 hxL
    refine ⟨(S.mem_primitives).2 ?_, hx'.2⟩
    refine ⟨hx'.1, Nat.pos_of_ne_zero hx0, ?_⟩
    intro y z hy hz hyp hzp heq
    have hym := S.mult_le hy hyp
    have hzm := S.mult_le hz hzp
    omega

lemma q2_Pleft_card (S : NS) (hq : S.q = 2) :
    S.Pleft.card = S.L.card - 1 := by
  rw [q2_Pleft_eq_L_erase_zero S hq, Finset.card_erase_of_mem (zero_mem_L S)]

noncomputable def sym2Sum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => a + b, Nat.add_comm⟩

lemma sym2Sum_mk (a b : ℕ) : sym2Sum s(a, b) = a + b := by
  simp [sym2Sum, Sym2.lift_mk]

noncomputable def sum2 (A : Finset ℕ) : Finset ℕ :=
  A.sym2.image sym2Sum

lemma card_sum2_le (A : Finset ℕ) :
    (sum2 A).card ≤ Nat.choose (A.card + 1) 2 := by
  rw [← Finset.card_sym2 A]
  exact Finset.card_image_le

lemma q2_Dq_subset_sum2_Pleft (S : NS) (hq : S.q = 2) :
    S.Dq ⊆ sum2 S.Pleft := by
  classical
  intro x hx
  have hxD := (S.mem_Dq).1 hx
  obtain ⟨hxS, hxin, hxnotprim⟩ := hxD
  have hxin' := (S.inLevel_q_iff).1 hxin
  have hxge := hxin'.1
  have hxlt := hxin'.2
  have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hxge
  have hdecomp : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra hno
    apply hxnotprim
    rw [S.mem_primitives]
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hyp hzp heq
    exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
  obtain ⟨y, z, hyS, hzS, hyp, hzp, hsum⟩ := hdecomp
  have hym := S.mult_le hyS hyp
  have hzm := S.mult_le hzS hzp
  have hylt : y < S.conductor := by omega
  have hzlt : z < S.conductor := by omega
  have hyP : y ∈ S.Pleft := by
    rw [q2_Pleft_eq_L_erase_zero S hq]
    exact Finset.mem_erase.mpr ⟨Nat.pos_iff_ne_zero.mp hyp, (S.mem_L).2 ⟨hyS, hylt⟩⟩
  have hzP : z ∈ S.Pleft := by
    rw [q2_Pleft_eq_L_erase_zero S hq]
    exact Finset.mem_erase.mpr ⟨Nat.pos_iff_ne_zero.mp hzp, (S.mem_L).2 ⟨hzS, hzlt⟩⟩
  refine Finset.mem_image.mpr ⟨s(y, z), ?_, ?_⟩
  · rw [Finset.mk_mem_sym2_iff]
    exact ⟨hyP, hzP⟩
  · rw [sym2Sum_mk, hsum]

lemma q2_dq_le (S : NS) (hq : S.q = 2) :
    S.dq ≤ Nat.choose (S.Pleft.card + 1) 2 := by
  have hsub := q2_Dq_subset_sum2_Pleft S hq
  have hcard : S.dq ≤ (sum2 S.Pleft).card := by
    simpa [NS.dq] using Finset.card_le_card hsub
  exact le_trans hcard (card_sum2_le S.Pleft)

/-! ## Structure when `|L| = q` for `q = 3, 4` -/

lemma q3_L_card_three_structure (S : NS) (hq : S.q = 3) (hL : S.L.card = 3) :
    S.L = {0, S.mult, 2 * S.mult} ∧
      S.Pleft = {S.mult} ∧ S.Dq = {3 * S.mult} ∧
      S.embeddingDim = S.mult := by
  classical
  have hmpos := S.mult_pos
  have h2m_lt := two_mul_lt_conductor_of_q_eq_three S hq
  have hc_le : S.conductor ≤ 3 * S.mult := by
    have h := S.conductor_le_q_mul
    rw [hq] at h
    simpa using h
  have hsub : ({0, S.mult, 2 * S.mult} : Finset ℕ) ⊆ S.L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact zero_mem_L S
    · exact (S.mem_L).2 ⟨S.mult_mem, by omega⟩
    · exact (S.mem_L).2 ⟨S.mul_mult_mem 2, h2m_lt⟩
  have hA_d : (0 : ℕ) ∉ ({S.mult, 2 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hA_m : S.mult ∉ ({2 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hAcard : ({0, S.mult, 2 * S.mult} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hA_d, Finset.card_insert_of_notMem hA_m]
    simp
  have hLset : S.L = {0, S.mult, 2 * S.mult} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hPleft : S.Pleft = {S.mult} := by
    have hmsub : S.mult ∈ S.Pleft := by
      rw [S.mem_Pleft]
      exact ⟨(S.mem_primitives).2 (mult_isPrimitive S), by omega⟩
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hmsub)
    intro x hx
    have hxP := (S.mem_Pleft).1 hx
    have hp := (S.mem_primitives).1 hxP.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hp.1, hxP.2⟩
    rw [hLset] at hxL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with h0 | hm | h2m
    · subst h0
      exact absurd hp.2.1 (Nat.lt_irrefl 0)
    · simp [hm]
    · exfalso
      subst h2m
      exact hp.2.2 S.mult S.mult S.mult_mem S.mult_mem S.mult_pos S.mult_pos (by ring)
  have hDq : S.Dq = {3 * S.mult} := by
    ext z
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      have hzD := (S.mem_Dq).1 hz
      obtain ⟨hzS, hzin, hznotprim⟩ := hzD
      have hzin' := (S.inLevel_q_iff).1 hzin
      have hzge : S.conductor ≤ z := hzin'.1
      have hzlt : z < S.conductor + S.mult := hzin'.2
      have hzpos : 0 < z := lt_of_lt_of_le S.conductor_pos hzge
      have hdecomp : ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ z = a + b := by
        by_contra hno
        apply hznotprim
        rw [S.mem_primitives]
        exact ⟨hzS, hzpos, fun a b ha hb hap hbp heq => hno ⟨a, b, ha, hb, hap, hbp, heq⟩⟩
      obtain ⟨a, b, haS, hbS, hap, hbp, hsum⟩ := hdecomp
      have ham := S.mult_le haS hap
      have hbm := S.mult_le hbS hbp
      have haL : a < S.conductor := by omega
      have hbL : b < S.conductor := by omega
      have haA : a ∈ ({0, S.mult, 2 * S.mult} : Finset ℕ) := by
        have hmem : a ∈ S.L := (S.mem_L).2 ⟨haS, haL⟩
        rwa [hLset] at hmem
      have hbA : b ∈ ({0, S.mult, 2 * S.mult} : Finset ℕ) := by
        have hmem : b ∈ S.L := (S.mem_L).2 ⟨hbS, hbL⟩
        rwa [hLset] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at haA hbA
      rcases haA with ha0 | ham | ha2 <;> rcases hbA with hb0 | hbm | hb2
      · omega
      · omega
      · omega
      · omega
      · omega
      · -- a = m, b = 2m
        have : z = 3 * S.mult := by omega
        exact this
      · omega
      · -- a = 2m, b = m
        have : z = 3 * S.mult := by omega
        exact this
      · omega
    · intro hz
      subst hz
      have hmemS : 3 * S.mult ∈ S := S.mul_mult_mem 3
      have hxin : S.inLevel S.q (3 * S.mult) := by
        rw [S.inLevel_q_iff]
        exact ⟨hc_le, by omega⟩
      have hnotprim : 3 * S.mult ∉ S.primitives := by
        intro hp
        have hp' := (S.mem_primitives).1 hp
        refine hp'.2.2 S.mult (2 * S.mult) S.mult_mem (S.mul_mult_mem 2) S.mult_pos ?_ ?_
        · omega
        · ring
      exact (S.mem_Dq).2 ⟨hmemS, hxin, hnotprim⟩
  have hemb : S.embeddingDim = S.mult := by
    have he := S.embeddingDim_eq_Pleft_add_pq
    have hpq := S.p_q_add_dq
    rw [hPleft] at he
    unfold NS.dq at hpq
    rw [hDq] at hpq
    simp only [Finset.card_singleton] at he hpq
    rw [hq] at he hpq
    omega
  exact ⟨hLset, hPleft, hDq, hemb⟩

lemma q4_L_card_four_structure (S : NS) (hq : S.q = 4) (hL : S.L.card = 4) :
    S.L = {0, S.mult, 2 * S.mult, 3 * S.mult} ∧
      S.Pleft = {S.mult} ∧ S.Dq = {4 * S.mult} ∧
      S.embeddingDim = S.mult := by
  classical
  have hmpos := S.mult_pos
  have h3m_lt := three_mul_lt_conductor_of_q_eq_four S hq
  have h2m_lt : 2 * S.mult < S.conductor := by omega
  have hc_le : S.conductor ≤ 4 * S.mult := by
    have h := S.conductor_le_q_mul
    rw [hq] at h
    simpa using h
  have hsub : ({0, S.mult, 2 * S.mult, 3 * S.mult} : Finset ℕ) ⊆ S.L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact zero_mem_L S
    · exact (S.mem_L).2 ⟨S.mult_mem, by omega⟩
    · exact (S.mem_L).2 ⟨S.mul_mult_mem 2, h2m_lt⟩
    · exact (S.mem_L).2 ⟨S.mul_mult_mem 3, h3m_lt⟩
  have h0not : (0 : ℕ) ∉ ({S.mult, 2 * S.mult, 3 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hmnot : S.mult ∉ ({2 * S.mult, 3 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2mnot : 2 * S.mult ∉ ({3 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hAcard : ({0, S.mult, 2 * S.mult, 3 * S.mult} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem hmnot,
      Finset.card_insert_of_notMem h2mnot]
    simp
  have hLset : S.L = {0, S.mult, 2 * S.mult, 3 * S.mult} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hPleft : S.Pleft = {S.mult} := by
    have hmsub : S.mult ∈ S.Pleft := by
      rw [S.mem_Pleft]
      exact ⟨(S.mem_primitives).2 (mult_isPrimitive S), by omega⟩
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hmsub)
    intro x hx
    have hxP := (S.mem_Pleft).1 hx
    have hp := (S.mem_primitives).1 hxP.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hp.1, hxP.2⟩
    rw [hLset] at hxL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with h0 | hm | h2m | h3m
    · subst h0; exact absurd hp.2.1 (Nat.lt_irrefl 0)
    · simp [hm]
    · exfalso; subst h2m
      exact hp.2.2 S.mult S.mult S.mult_mem S.mult_mem S.mult_pos S.mult_pos (by ring)
    · exfalso; subst h3m
      exact hp.2.2 S.mult (2 * S.mult) S.mult_mem (S.mul_mult_mem 2) S.mult_pos (by omega) (by ring)
  have hDq : S.Dq = {4 * S.mult} := by
    ext z
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      have hzD := (S.mem_Dq).1 hz
      obtain ⟨hzS, hzin, hznotprim⟩ := hzD
      have hzin' := (S.inLevel_q_iff).1 hzin
      have hzge : S.conductor ≤ z := hzin'.1
      have hzlt : z < S.conductor + S.mult := hzin'.2
      have hzpos : 0 < z := lt_of_lt_of_le S.conductor_pos hzge
      have hdecomp : ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ z = a + b := by
        by_contra hno
        apply hznotprim
        rw [S.mem_primitives]
        exact ⟨hzS, hzpos, fun a b ha hb hap hbp heq => hno ⟨a, b, ha, hb, hap, hbp, heq⟩⟩
      obtain ⟨a, b, haS, hbS, hap, hbp, hsum⟩ := hdecomp
      have ham := S.mult_le haS hap
      have hbm := S.mult_le hbS hbp
      have haL : a < S.conductor := by omega
      have hbL : b < S.conductor := by omega
      have haA : a ∈ ({0, S.mult, 2 * S.mult, 3 * S.mult} : Finset ℕ) := by
        have hmem : a ∈ S.L := (S.mem_L).2 ⟨haS, haL⟩
        rwa [hLset] at hmem
      have hbA : b ∈ ({0, S.mult, 2 * S.mult, 3 * S.mult} : Finset ℕ) := by
        have hmem : b ∈ S.L := (S.mem_L).2 ⟨hbS, hbL⟩
        rwa [hLset] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at haA hbA
      rcases haA with ha0 | ham | ha2 | ha3 <;> rcases hbA with hb0 | hbm | hb2 | hb3
      all_goals omega
    · intro hz
      subst hz
      have hmemS : 4 * S.mult ∈ S := S.mul_mult_mem 4
      have hxin : S.inLevel S.q (4 * S.mult) := by
        rw [S.inLevel_q_iff]
        exact ⟨hc_le, by omega⟩
      have hnotprim : 4 * S.mult ∉ S.primitives := by
        intro hp
        have hp' := (S.mem_primitives).1 hp
        refine hp'.2.2 S.mult (3 * S.mult) S.mult_mem (S.mul_mult_mem 3) S.mult_pos ?_ ?_
        · omega
        · ring
      exact (S.mem_Dq).2 ⟨hmemS, hxin, hnotprim⟩
  have hemb : S.embeddingDim = S.mult := by
    have he := S.embeddingDim_eq_Pleft_add_pq
    have hpq := S.p_q_add_dq
    rw [hPleft] at he
    unfold NS.dq at hpq
    rw [hDq] at hpq
    simp only [Finset.card_singleton] at he hpq
    rw [hq] at he hpq
    omega
  exact ⟨hLset, hPleft, hDq, hemb⟩


/-! ## Bound for `q = 3`, `|L| = 4` -/

lemma q3_L_card_four_bounds (S : NS) (hq : S.q = 3) (hL : S.L.card = 4) :
    S.Pleft.card = 2 ∧ S.dq ≤ 3 := by
  classical
  have hmpos := S.mult_pos
  have h2m_lt := two_mul_lt_conductor_of_q_eq_three S hq
  have hc_le : S.conductor ≤ 3 * S.mult := by
    have h := S.conductor_le_q_mul
    rw [hq] at h
    simpa using h
  let A : Finset ℕ := {0, S.mult, 2 * S.mult}
  have hAsub : A ⊆ S.L := by
    intro y hy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact zero_mem_L S
    · exact (S.mem_L).2 ⟨S.mult_mem, by omega⟩
    · exact (S.mem_L).2 ⟨S.mul_mult_mem 2, h2m_lt⟩
  have hA_d : (0 : ℕ) ∉ ({S.mult, 2 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hA_m : S.mult ∉ ({2 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hAcard : A.card = 3 := by
    dsimp [A]
    rw [Finset.card_insert_of_notMem hA_d, Finset.card_insert_of_notMem hA_m]
    simp
  have hdiff : (S.L \ A).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hAsub
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hxmem : x ∈ S.L \ A := by rw [hx]; simp
  have hxL : x ∈ S.L := (Finset.mem_sdiff.mp hxmem).1
  have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hxmem).2
  have hLset : S.L = insert x A := by
    ext y
    constructor
    · intro hy
      by_cases hyA : y ∈ A
      · exact Finset.mem_insert_of_mem hyA
      · have hyS : y ∈ S.L \ A := Finset.mem_sdiff.mpr ⟨hy, hyA⟩
        rw [hx] at hyS
        have hyx : y = x := by simpa using hyS
        exact Finset.mem_insert.mpr (Or.inl hyx)
    · intro hy
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact hxL
      · exact hAsub hyA
  have hxS : x ∈ S := ((S.mem_L).1 hxL).1
  have hxc : x < S.conductor := ((S.mem_L).1 hxL).2
  have hxpos : 0 < x := by
    by_contra h
    have hx0 : x = 0 := by omega
    apply hxnotA
    rw [hx0]
    simp [A]
  have hxne_m : x ≠ S.mult := by
    intro h
    apply hxnotA
    rw [h]
    simp [A]
  have hxne_2m : x ≠ 2 * S.mult := by
    intro h
    apply hxnotA
    rw [h]
    simp [A]
  have hx_gt_m : S.mult < x := by
    have hle := S.mult_le hxS hxpos
    exact lt_of_le_of_ne hle (Ne.symm hxne_m)
  have hxprim : S.IsPrimitive x := by
    refine ⟨hxS, hxpos, ?_⟩
    intro a b ha hb hap hbp heq
    have ham := S.mult_le ha hap
    have hbm := S.mult_le hb hbp
    have ha_lt : a < x := by omega
    have hb_lt : b < x := by omega
    have haL : a < S.conductor := by omega
    have hbL : b < S.conductor := by omega
    have haLmem : a ∈ S.L := (S.mem_L).2 ⟨ha, haL⟩
    have hbLmem : b ∈ S.L := (S.mem_L).2 ⟨hb, hbL⟩
    rw [hLset] at haLmem hbLmem
    simp only [Finset.mem_insert] at haLmem hbLmem
    have haA : a ∈ A := by
      rcases haLmem with h | h
      · omega
      · exact h
    have hbA : b ∈ A := by
      rcases hbLmem with h | h
      · omega
      · exact h
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA hbA
    rcases haA with ha0 | ham' | ha2 <;> rcases hbA with hb0 | hbm' | hb2
    · omega
    · omega
    · omega
    · omega
    · exact hxne_2m (by omega)
    · omega
    · omega
    · omega
    · omega
  have hPleft : S.Pleft = {S.mult, x} := by
    have hmsub : S.mult ∈ S.Pleft := by
      rw [S.mem_Pleft]
      exact ⟨(S.mem_primitives).2 (mult_isPrimitive S), by omega⟩
    have hxP : x ∈ S.Pleft := by
      rw [S.mem_Pleft]
      exact ⟨(S.mem_primitives).2 hxprim, hxc⟩
    apply Finset.Subset.antisymm _ ?_
    · intro y hy
      have hyP := (S.mem_Pleft).1 hy
      have hp := (S.mem_primitives).1 hyP.1
      have hyL : y ∈ S.L := (S.mem_L).2 ⟨hp.1, hyP.2⟩
      rw [hLset] at hyL
      simp only [Finset.mem_insert] at hyL
      rcases hyL with hyx | hyA
      · simp [hyx]
      · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with hy0 | hym | hy2
        · subst hy0
          exact absurd hp.2.1 (Nat.lt_irrefl 0)
        · simp [hym]
        · exfalso
          subst hy2
          exact hp.2.2 S.mult S.mult S.mult_mem S.mult_mem S.mult_pos S.mult_pos (by ring)
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hmsub
      · exact hxP
  have hPcard : S.Pleft.card = 2 := by
    rw [hPleft, Finset.card_pair]
    exact fun h => hxne_m h.symm
  have hmx_not_mem : S.mult + x ∉ S.L := by
    intro hmem
    rw [hLset, Finset.mem_insert] at hmem
    rcases hmem with hxeq | hA
    · omega
    · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with h0 | hm | h2 <;> omega
  have hDq_sub : S.Dq ⊆ {3 * S.mult, x + S.mult, 2 * x} := by
    intro z hz
    have hzD := (S.mem_Dq).1 hz
    obtain ⟨hzS, hzin, hznotprim⟩ := hzD
    have hzin' := (S.inLevel_q_iff).1 hzin
    have hzge : S.conductor ≤ z := hzin'.1
    have hzlt : z < S.conductor + S.mult := hzin'.2
    have hzpos : 0 < z := lt_of_lt_of_le S.conductor_pos hzge
    have hdecomp : ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ z = a + b := by
      by_contra hno
      apply hznotprim
      rw [S.mem_primitives]
      exact ⟨hzS, hzpos, fun a b ha hb hap hbp heq => hno ⟨a, b, ha, hb, hap, hbp, heq⟩⟩
    obtain ⟨a, b, haS, hbS, hap, hbp, hsum⟩ := hdecomp
    have ham := S.mult_le haS hap
    have hbm := S.mult_le hbS hbp
    have haL : a < S.conductor := by omega
    have hbL : b < S.conductor := by omega
    have haLmem : a ∈ S.L := (S.mem_L).2 ⟨haS, haL⟩
    have hbLmem : b ∈ S.L := (S.mem_L).2 ⟨hbS, hbL⟩
    have ha_cases : a = x ∨ a = 0 ∨ a = S.mult ∨ a = 2 * S.mult := by
      rw [hLset, Finset.mem_insert] at haLmem
      rcases haLmem with hx' | hA
      · exact Or.inl hx'
      · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with h0 | hm | h2
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr h2))
    have hb_cases : b = x ∨ b = 0 ∨ b = S.mult ∨ b = 2 * S.mult := by
      rw [hLset, Finset.mem_insert] at hbLmem
      rcases hbLmem with hx' | hA
      · exact Or.inl hx'
      · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with h0 | hm | h2
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr h2))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ha_cases with hax | ha0 | ham' | ha2 <;> rcases hb_cases with hbx | hb0 | hbm' | hb2
    · right; right; omega
    · exfalso; omega
    · right; left; omega
    · exfalso
      apply hmx_not_mem
      refine (S.mem_L).2 ⟨S.add_mem S.mult_mem hxS, ?_⟩
      omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · right; left; omega
    · exfalso; omega
    · exfalso; omega
    · left; omega
    · exfalso
      apply hmx_not_mem
      refine (S.mem_L).2 ⟨S.add_mem S.mult_mem hxS, ?_⟩
      omega
    · exfalso; omega
    · left; omega
    · exfalso; omega
  have hdq : S.dq ≤ 3 := by
    have hcard : S.Dq.card ≤ ({3 * S.mult, x + S.mult, 2 * x} : Finset ℕ).card :=
      Finset.card_le_card hDq_sub
    have htri : ({3 * S.mult, x + S.mult, 2 * x} : Finset ℕ).card ≤ 3 := by
      calc ({3 * S.mult, x + S.mult, 2 * x} : Finset ℕ).card
          ≤ ({x + S.mult, 2 * x} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({2 * x} : Finset ℕ).card + 1 + 1 := by
            have h := Finset.card_insert_le (x + S.mult) ({2 * x} : Finset ℕ)
            omega
        _ = 3 := by simp
    have hdqeq : S.dq = S.Dq.card := rfl
    omega
  exact ⟨hPcard, hdq⟩

/-! ## Exact exclusions -/

lemma no_ell3_c16_e5 (S : NS) :
    ¬ (S.L.card = 3 ∧ S.conductor = 16 ∧ S.embeddingDim = 5) := by
  rintro ⟨hL, hc, he⟩
  have hqle : S.q ≤ 3 := by
    have := L_card_ge_q S
    omega
  have hq2 : 2 ≤ S.q := two_le_q_of_two_le_L_card S (by omega)
  have hq_cases : S.q = 2 ∨ S.q = 3 := by omega
  rcases hq_cases with hq | hq
  · have hPcard : S.Pleft.card = 2 := by
      have h := q2_Pleft_card S hq
      rw [hL] at h
      omega
    have hdq := q2_dq_le S hq
    have hchoose : Nat.choose (S.Pleft.card + 1) 2 = 3 := by
      rw [hPcard]; decide
    have hdq3 : S.dq ≤ 3 := by
      rw [← hchoose]
      exact hdq
    have hm_ge : 8 ≤ S.mult := by
      have hlt := q2_mult_lt_conductor S hq
      have hcle : S.conductor ≤ 2 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp2 : S.p 2 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q3_L_card_three_structure S hq hL
    have hem : S.embeddingDim = S.mult := hstruct.2.2.2
    have hm_ge : 6 ≤ S.mult := by
      have h2m := two_mul_lt_conductor_of_q_eq_three S hq
      have hcle : S.conductor ≤ 3 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    omega

lemma no_ell3_c17_e5 (S : NS) :
    ¬ (S.L.card = 3 ∧ S.conductor = 17 ∧ S.embeddingDim = 5) := by
  rintro ⟨hL, hc, he⟩
  have hqle : S.q ≤ 3 := by
    have := L_card_ge_q S
    omega
  have hq2 : 2 ≤ S.q := two_le_q_of_two_le_L_card S (by omega)
  have hq_cases : S.q = 2 ∨ S.q = 3 := by omega
  rcases hq_cases with hq | hq
  · have hPcard : S.Pleft.card = 2 := by
      have h := q2_Pleft_card S hq
      rw [hL] at h
      omega
    have hdq := q2_dq_le S hq
    have hchoose : Nat.choose (S.Pleft.card + 1) 2 = 3 := by
      rw [hPcard]; decide
    have hdq3 : S.dq ≤ 3 := by
      rw [← hchoose]
      exact hdq
    have hm_ge : 9 ≤ S.mult := by
      have hlt := q2_mult_lt_conductor S hq
      have hcle : S.conductor ≤ 2 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp2 : S.p 2 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q3_L_card_three_structure S hq hL
    have hem : S.embeddingDim = S.mult := hstruct.2.2.2
    have hm_ge : 6 ≤ S.mult := by
      have h2m := two_mul_lt_conductor_of_q_eq_three S hq
      have hcle : S.conductor ≤ 3 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    omega

lemma no_ell4_c21_e5 (S : NS) :
    ¬ (S.L.card = 4 ∧ S.conductor = 21 ∧ S.embeddingDim = 5) := by
  rintro ⟨hL, hc, he⟩
  have hqle : S.q ≤ 4 := by
    have := L_card_ge_q S
    omega
  have hq2 : 2 ≤ S.q := two_le_q_of_two_le_L_card S (by omega)
  have hq_cases : S.q = 2 ∨ S.q = 3 ∨ S.q = 4 := by omega
  rcases hq_cases with hq | hq | hq
  · have hPcard : S.Pleft.card = 3 := by
      have h := q2_Pleft_card S hq
      rw [hL] at h
      omega
    have hdq := q2_dq_le S hq
    have hchoose : Nat.choose (S.Pleft.card + 1) 2 = 6 := by
      rw [hPcard]; decide
    have hdq6 : S.dq ≤ 6 := by
      rw [← hchoose]
      exact hdq
    have hm_ge : 11 ≤ S.mult := by
      have hlt := q2_mult_lt_conductor S hq
      have hcle : S.conductor ≤ 2 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp2 : S.p 2 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q3_L_card_four_bounds S hq hL
    have hPcard : S.Pleft.card = 2 := hstruct.1
    have hdq3 : S.dq ≤ 3 := hstruct.2
    have hm_ge : 7 ≤ S.mult := by
      have h2m := two_mul_lt_conductor_of_q_eq_three S hq
      have hcle : S.conductor ≤ 3 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp3 : S.p 3 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q4_L_card_four_structure S hq hL
    have hem : S.embeddingDim = S.mult := hstruct.2.2.2
    have hm_ge : 6 ≤ S.mult := by
      have h3m := three_mul_lt_conductor_of_q_eq_four S hq
      have hcle : S.conductor ≤ 4 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    omega

lemma no_e5_small_pairs (S : NS) :
    ¬ (S.embeddingDim = 5 ∧
      ((S.L.card = 3 ∧ (S.conductor = 16 ∨ S.conductor = 17)) ∨
       (S.L.card = 4 ∧ S.conductor = 21))) := by
  rintro ⟨he, h | h⟩
  · rcases h with ⟨hL, hc | hc⟩
    · exact no_ell3_c16_e5 S ⟨hL, hc, he⟩
    · exact no_ell3_c17_e5 S ⟨hL, hc, he⟩
  · rcases h with ⟨hL, hc⟩
    exact no_ell4_c21_e5 S ⟨hL, hc, he⟩

lemma no_genus13_tuple (S : NS) :
    ¬ (S.embeddingDim = 5 ∧ S.L.card = 3 ∧ defect S = 10 ∧
       S.q = 2 ∧ S.genus = 13 ∧ S.conductor = 16) := by
  rintro ⟨he, hL, hd, hq, hg, hc⟩
  exact no_ell3_c16_e5 S ⟨hL, hc, he⟩

lemma no_genus17_pairs_e5 (S : NS) (he : S.embeddingDim = 5) :
    ¬ ((S.genus = 13 ∧ S.conductor = 16) ∨
       (S.genus = 14 ∧ S.conductor = 17) ∨
       (S.genus = 17 ∧ S.conductor = 21)) := by
  have hLc := L_card_add_genus_eq_conductor S
  rintro (⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩)
  · have hL : S.L.card = 3 := by omega
    exact no_ell3_c16_e5 S ⟨hL, hc, he⟩
  · have hL : S.L.card = 3 := by omega
    exact no_ell3_c17_e5 S ⟨hL, hc, he⟩
  · have hL : S.L.card = 4 := by omega
    exact no_ell4_c21_e5 S ⟨hL, hc, he⟩

/-! ## Strong embedding-dimension lower bounds for the small windows -/

lemma ell3_c16_edim_ge_six (S : NS) (hL : S.L.card = 3) (hc : S.conductor = 16) :
    6 ≤ S.embeddingDim := by
  have hqle : S.q ≤ 3 := by
    have := L_card_ge_q S
    omega
  have hq2 : 2 ≤ S.q := two_le_q_of_two_le_L_card S (by omega)
  have hq_cases : S.q = 2 ∨ S.q = 3 := by omega
  rcases hq_cases with hq | hq
  · have hPcard : S.Pleft.card = 2 := by
      have h := q2_Pleft_card S hq
      rw [hL] at h
      omega
    have hdq := q2_dq_le S hq
    have hchoose : Nat.choose (S.Pleft.card + 1) 2 = 3 := by
      rw [hPcard]; decide
    have hdq3 : S.dq ≤ 3 := by
      rw [← hchoose]
      exact hdq
    have hm_ge : 8 ≤ S.mult := by
      have hlt := q2_mult_lt_conductor S hq
      have hcle : S.conductor ≤ 2 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp2 : S.p 2 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q3_L_card_three_structure S hq hL
    have hem : S.embeddingDim = S.mult := hstruct.2.2.2
    have hm_ge : 6 ≤ S.mult := by
      have h2m := two_mul_lt_conductor_of_q_eq_three S hq
      have hcle : S.conductor ≤ 3 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    omega

lemma ell3_c17_edim_ge_six (S : NS) (hL : S.L.card = 3) (hc : S.conductor = 17) :
    6 ≤ S.embeddingDim := by
  have hqle : S.q ≤ 3 := by
    have := L_card_ge_q S
    omega
  have hq2 : 2 ≤ S.q := two_le_q_of_two_le_L_card S (by omega)
  have hq_cases : S.q = 2 ∨ S.q = 3 := by omega
  rcases hq_cases with hq | hq
  · have hPcard : S.Pleft.card = 2 := by
      have h := q2_Pleft_card S hq
      rw [hL] at h
      omega
    have hdq := q2_dq_le S hq
    have hchoose : Nat.choose (S.Pleft.card + 1) 2 = 3 := by
      rw [hPcard]; decide
    have hdq3 : S.dq ≤ 3 := by
      rw [← hchoose]
      exact hdq
    have hm_ge : 9 ≤ S.mult := by
      have hlt := q2_mult_lt_conductor S hq
      have hcle : S.conductor ≤ 2 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp2 : S.p 2 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q3_L_card_three_structure S hq hL
    have hem : S.embeddingDim = S.mult := hstruct.2.2.2
    have hm_ge : 6 ≤ S.mult := by
      have h2m := two_mul_lt_conductor_of_q_eq_three S hq
      have hcle : S.conductor ≤ 3 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    omega

lemma ell4_c21_edim_ge_six (S : NS) (hL : S.L.card = 4) (hc : S.conductor = 21) :
    6 ≤ S.embeddingDim := by
  have hqle : S.q ≤ 4 := by
    have := L_card_ge_q S
    omega
  have hq2 : 2 ≤ S.q := two_le_q_of_two_le_L_card S (by omega)
  have hq_cases : S.q = 2 ∨ S.q = 3 ∨ S.q = 4 := by omega
  rcases hq_cases with hq | hq | hq
  · have hPcard : S.Pleft.card = 3 := by
      have h := q2_Pleft_card S hq
      rw [hL] at h
      omega
    have hdq := q2_dq_le S hq
    have hchoose : Nat.choose (S.Pleft.card + 1) 2 = 6 := by
      rw [hPcard]; decide
    have hdq6 : S.dq ≤ 6 := by
      rw [← hchoose]
      exact hdq
    have hm_ge : 11 ≤ S.mult := by
      have hlt := q2_mult_lt_conductor S hq
      have hcle : S.conductor ≤ 2 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp2 : S.p 2 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q3_L_card_four_bounds S hq hL
    have hPcard : S.Pleft.card = 2 := hstruct.1
    have hdq3 : S.dq ≤ 3 := hstruct.2
    have hm_ge : 7 ≤ S.mult := by
      have h2m := two_mul_lt_conductor_of_q_eq_three S hq
      have hcle : S.conductor ≤ 3 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    have hp3 : S.p 3 + S.dq = S.mult := by
      have h := S.p_q_add_dq
      rw [hq] at h
      exact h
    have heq := S.embeddingDim_eq_Pleft_add_pq
    rw [hPcard] at heq
    rw [hq] at heq
    omega
  · have hstruct := q4_L_card_four_structure S hq hL
    have hem : S.embeddingDim = S.mult := hstruct.2.2.2
    have hm_ge : 6 ≤ S.mult := by
      have h3m := three_mul_lt_conductor_of_q_eq_four S hq
      have hcle : S.conductor ≤ 4 * S.mult := by
        have h := S.conductor_le_q_mul
        rw [hq] at h
        simpa using h
      omega
    omega

lemma small_window_edim_ge_six (S : NS)
    (h : (S.L.card = 3 ∧ (S.conductor = 16 ∨ S.conductor = 17)) ∨
      (S.L.card = 4 ∧ S.conductor = 21)) : 6 ≤ S.embeddingDim := by
  rcases h with ⟨hL, hc | hc⟩ | ⟨hL, hc⟩
  · exact ell3_c16_edim_ge_six S hL hc
  · exact ell3_c17_edim_ge_six S hL hc
  · exact ell4_c21_edim_ge_six S hL hc

/-! ## Bridges to `Paper29Core` names and exact exclusion statements -/

lemma defect_eq_d (S : NS) : defect S = S.d := by
  unfold defect NS.d secondType NS.secondTypeGaps
  rfl

lemma O5_d_core : NS.d O5 = 3 := by
  rw [← defect_eq_d]
  exact O5_defect

lemma O5_ell_core : O5.ell = 1 := by
  rw [O5.ell_eq]
  exact O5_L_card

lemma smallest_counterexample_unique_core (S : NS) (h : 2 * S.ell < S.d) :
    4 ≤ S.genus ∧ (S.genus = 4 → S.carrier = O5.carrier) := by
  have h' : 2 * S.L.card < defect S := by
    rw [defect_eq_d]
    exact h
  exact smallest_counterexample_unique S h'

/-- The genus-13 tuple of `cor:affine-windows` (iii) is excluded (indeed no
semigroup with those `(e,ℓ,c)` exists, since `e ≥ 6`). -/
lemma genus13TupleExcluded_finite :
    ¬ ∃ T : NS, T.embeddingDim = 5 ∧ T.ell = 3 ∧ T.d = 10 ∧ T.q = 2 ∧
      T.genus = 13 ∧ T.conductor = 16 := by
  rintro ⟨T, he, hell, hd, hq, hg, hc⟩
  have hL : T.L.card = 3 := by
    rw [T.ell_eq] at hell
    exact hell
  have h6 := ell3_c16_edim_ge_six T hL hc
  omega

/-- The genus ≤ 17 pairs of `cor:affine-windows` (iv) are excluded: no
numerical semigroup with `W < 0` has `(g,c)` in
`{(13,16),(14,17),(17,21)}`. -/
lemma genus17PairsExcluded_finite :
    ¬ ∃ T : NS, T.W < 0 ∧
      ((T.genus = 13 ∧ T.conductor = 16) ∨
       (T.genus = 14 ∧ T.conductor = 17) ∨
       (T.genus = 17 ∧ T.conductor = 21)) := by
  rintro ⟨T, hWneg, hpairs⟩
  have hLc := L_card_add_genus_eq_conductor T
  have hge : 6 ≤ T.embeddingDim := by
    rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
    · have hL : T.L.card = 3 := by omega
      exact ell3_c16_edim_ge_six T hL hc
    · have hL : T.L.card = 3 := by omega
      exact ell3_c17_edim_ge_six T hL hc
    · have hL : T.L.card = 4 := by omega
      exact ell4_c21_edim_ge_six T hL hc
  have hgeZ : (6 : ℤ) ≤ (T.embeddingDim : ℤ) := by exact_mod_cast hge
  rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
  · have hL : T.L.card = 3 := by omega
    have hWpos : 0 < T.W := by
      unfold NS.W
      rw [hL, hc]
      norm_num
      nlinarith
    linarith
  · have hL : T.L.card = 3 := by omega
    have hWpos : 0 < T.W := by
      unfold NS.W
      rw [hL, hc]
      norm_num
      nlinarith
    linarith
  · have hL : T.L.card = 4 := by omega
    have hWpos : 0 < T.W := by
      unfold NS.W
      rw [hL, hc]
      norm_num
      nlinarith
    linarith

lemma genus_le_three_d_le_ell (S : NS) (hg : S.genus ≤ 3) :
    S.d ≤ 2 * S.ell := by
  have h := genus_le_three_defect_le S hg
  rw [defect_eq_d] at h
  rw [S.ell_eq]
  exact h

lemma O5_invariants_core :
    O5.genus = 4 ∧ O5.conductor = 5 ∧ O5.mult = 5 ∧ O5.embeddingDim = 5 ∧
      O5.ell = 1 ∧ NS.d O5 = 3 ∧ O5.W0 = 0 ∧ O5.W = 0 ∧
      ¬ NS.d O5 ≤ 2 * O5.ell := by
  refine ⟨O5_genus, O5_conductor, O5_mult, O5_embeddingDim, O5_ell_core,
    O5_d_core, O5_W0, O5_W, ?_⟩
  rw [O5_ell_core, O5_d_core]
  norm_num

lemma genus_four_counterexample_invariants_core (S : NS) (hg : S.genus = 4)
    (h : 2 * S.ell < S.d) :
    S.ell = 1 ∧ S.d = 3 ∧ S.conductor = 5 ∧ S.carrier = O5.carrier := by
  have h' : 2 * S.L.card < defect S := by
    rw [defect_eq_d]
    exact h
  have hinv := genus_four_counterexample_invariants S hg h'
  have hcar := genus_four_counterexample_eq_O5 S hg h'
  have hell : S.ell = 1 := by rw [S.ell_eq]; exact hinv.1
  have hd : S.d = 3 := by rw [← defect_eq_d]; exact hinv.2.1
  refine ⟨hell, hd, hinv.2.2, hcar⟩

end NumericalSemigroup.Paper29Finite

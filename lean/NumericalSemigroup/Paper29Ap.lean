import NumericalSemigroup.Paper29Core

/-!
# Paper 29: the almost-positioned criterion and the `d ≤ 2|L|` bound

This file formalizes `prop:ap-criterion` and `prop:d2ell-wilf` of
`papers/wilf-positioned-semigroups.tex` on top of
`NumericalSemigroup.Paper29Core`.

The core definitions `S.ell`, `S.secondTypeGaps`, `S.d`, `S.IsKPositioned`,
`S.IsPositioned`, `S.IsAlmostPositioned`, `S.IsAperyGen`, and `S.Ap` live in
`NumericalSemigroup.Paper29Core` and are used directly below.

Main declarations:

* `prop_ap_criterion_i`, `prop_ap_criterion_ii`, `prop_ap_criterion_iii`
* `prop_d2ell_wilf_i`, `prop_d2ell_wilf_ii`, `prop_d2ell_wilf_ii_ge4`,
  `prop_d2ell_wilf_iii`, `d2ell_counterexample_minimal`
* the genus ≤ 4 kernel-checked finite table: `smallGapSets`,
  `smallGapSets_eq`, `smallGapSets_d_le`, and `O5` with its invariants.
-/

namespace NumericalSemigroup
namespace Paper29Ap

open NS

/-! ## Helper lemmas on the core definitions -/

lemma isAperyGen_iff (S : NS) (s x : ℕ) :
    S.IsAperyGen s x ↔ x ∈ S ∧ (x < s ∨ x - s ∉ S) := Iff.rfl

lemma mem_Ap {S : NS} {s x : ℕ} : x ∈ Ap S s ↔ S.IsAperyGen s x := S.mem_Ap

lemma isAperyGen_mem {S : NS} {s x : ℕ} (h : S.IsAperyGen s x) : x ∈ S := h.1

lemma isAperyGen_sub_not_mem {S : NS} {s x : ℕ} (h : S.IsAperyGen s x) (hx : s ≤ x) :
    x - s ∉ S := by
  rcases h.2 with hlt | hnot
  · omega
  · exact hnot

lemma isAperyGen_mult_iff_isApery (S : NS) (x : ℕ) :
    S.IsAperyGen S.mult x ↔ S.IsApery x := Iff.rfl

lemma mem_secondTypeGaps {S : NS} {x : ℕ} :
    x ∈ S.secondTypeGaps ↔ x ∉ S ∧ S.frob - x ∉ S := S.mem_secondTypeGaps

lemma isAlmostPositioned_def {S : NS} :
    S.IsAlmostPositioned ↔ ∀ x : ℕ, x ∉ S → S.frob + S.mult + 1 - x ∈ S := Iff.rfl

lemma isAlmostPositioned_mem {S : NS} (hap : S.IsAlmostPositioned) {x : ℕ} (hx : x ∉ S) :
    S.frob + S.mult + 1 - x ∈ S :=
  hap x hx

/-! ## Compatibility aliases (definitionally equal to the core definitions) -/

abbrev IsAperyAt (S : NS) (s x : ℕ) : Prop := S.IsAperyGen s x
noncomputable abbrev Ap (S : NS) (s : ℕ) : Finset ℕ := S.Ap s
noncomputable abbrev secondTypeGaps (S : NS) : Finset ℕ := S.secondTypeGaps
noncomputable abbrev d (S : NS) : ℕ := S.d
abbrev IsKPositioned (S : NS) (k : ℕ) : Prop := S.IsKPositioned k
abbrev IsAlmostPositioned (S : NS) : Prop := S.IsAlmostPositioned

/-! ## Dictionary identities (wrappers around `Paper29Core`) -/

lemma card_L_add_genus (S : NS) : S.L.card + S.genus = S.conductor :=
  S.L_card_add_genus_eq_conductor

lemma genus_eq_conductor_sub_L_card (S : NS) :
    S.genus = S.conductor - S.L.card := by
  have h := card_L_add_genus S
  omega

lemma card_firstTypeGaps (S : NS) : S.firstTypeGaps.card = S.L.card :=
  S.firstTypeGaps_card_eq_ell

lemma genus_eq_L_card_add_d (S : NS) : S.genus = S.L.card + S.d :=
  S.genus_eq_ell_add_d

lemma conductor_eq_two_L_card_add_d (S : NS) :
    S.conductor = 2 * S.L.card + S.d :=
  S.conductor_eq_two_ell_add_d

lemma d_eq_conductor_sub_two_L_card (S : NS) :
    S.d = S.conductor - 2 * S.L.card :=
  S.d_eq_conductor_sub_two_ell

/-- `W(S) = (e - 2) |L| - d` in `ℤ`. -/
lemma W_eq_int (S : NS) :
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - (S.d : ℤ) :=
  S.W_eq_ell_d

/-- `d ≤ 2|L|` is equivalent to `3c ≥ 4g`. -/
lemma d_le_two_L_iff (S : NS) :
    S.d ≤ 2 * S.L.card ↔ 4 * S.genus ≤ 3 * S.conductor := by
  have h1 := card_L_add_genus S
  have h2 := genus_eq_L_card_add_d S
  have h3 := conductor_eq_two_L_card_add_d S
  omega

/-- `F ≤ 2g - 1` (from `2g = c + d`). -/
lemma frob_le_two_genus_sub_one (S : NS) : S.frob ≤ 2 * S.genus - 1 := by
  have h2 : 2 * S.genus = S.conductor + S.d := S.two_mul_genus_eq_conductor_add_d
  have hcdef : S.conductor = S.frob + 1 := rfl
  have hg : 1 ≤ S.genus := by
    have hpos : 0 < S.gapsFinset.card := Finset.card_pos.mpr S.gapsFinset_nonempty
    exact hpos
  omega

lemma d_le_two_L_W_nonneg_of_ge4 (S : NS) (he : 4 ≤ S.embeddingDim)
    (hd : S.d ≤ 2 * S.L.card) : 0 ≤ S.W := by
  rw [W_eq_int]
  have hd' : (S.d : ℤ) ≤ 2 * (S.L.card : ℤ) := by exact_mod_cast hd
  have he' : (4 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he
  have hell : (0 : ℤ) ≤ (S.L.card : ℤ) := by positivity
  have hprod : 0 ≤ ((S.embeddingDim : ℤ) - 4) * (S.L.card : ℤ) :=
    mul_nonneg (by linarith) hell
  linarith

/-! ## Proposition `prop:ap-criterion` -/

/-- Proposition `prop:ap-criterion` (i): if both `x + m + 1` and `F - x + m + 1`
belong to `Ap(S, m + 1)`, then `x` is a second-type gap. -/
theorem prop_ap_criterion_i (S : NS) (_hm1 : S.mult + 1 ∈ S) (x : ℕ)
    (hx : ({x + (S.mult + 1), S.frob - x + (S.mult + 1)} : Finset ℕ) ⊆
      S.Ap (S.mult + 1)) :
    x ∈ S.secondTypeGaps := by
  rw [mem_secondTypeGaps]
  have h1 : x + (S.mult + 1) ∈ S.Ap (S.mult + 1) := hx (by simp)
  have h2 : S.frob - x + (S.mult + 1) ∈ S.Ap (S.mult + 1) := hx (by simp)
  rw [mem_Ap] at h1 h2
  constructor
  · intro hxS
    have hge : S.mult + 1 ≤ x + (S.mult + 1) := Nat.le_add_left _ _
    have hnot := isAperyGen_sub_not_mem h1 hge
    have hsub : x + (S.mult + 1) - (S.mult + 1) = x := Nat.add_sub_cancel _ _
    rw [hsub] at hnot
    exact hnot hxS
  · intro hFmem
    have hge : S.mult + 1 ≤ S.frob - x + (S.mult + 1) := Nat.le_add_left _ _
    have hnot := isAperyGen_sub_not_mem h2 hge
    have hsub : S.frob - x + (S.mult + 1) - (S.mult + 1) = S.frob - x :=
      Nat.add_sub_cancel _ _
    rw [hsub] at hnot
    exact hnot hFmem

/-- Proposition `prop:ap-criterion` (ii), forward direction:
the implication for all `x` forces `S` to be almost-positioned. -/
theorem prop_ap_criterion_ii_forward (S : NS) (hm1 : S.mult + 1 ∈ S)
    (himp : ∀ x : ℕ, x ∈ S.secondTypeGaps →
      ({x + (S.mult + 1), S.frob - x + (S.mult + 1)} : Finset ℕ) ⊆
        S.Ap (S.mult + 1)) :
    S.IsAlmostPositioned := by
  intro y hy
  have hyF : y ≤ S.frob := S.le_frob hy
  have hrew : S.frob + S.mult + 1 - y = S.frob - y + (S.mult + 1) := by
    omega
  rw [hrew]
  by_cases hmem : S.frob - y ∈ S
  · exact S.add_mem hmem hm1
  · have hyST : y ∈ S.secondTypeGaps :=
      (mem_secondTypeGaps).2 ⟨hy, hmem⟩
    have hset := himp y hyST
    have h2 : S.frob - y + (S.mult + 1) ∈ S.Ap (S.mult + 1) := hset (by simp)
    exact ((mem_Ap).1 h2).1

/-- Proposition `prop:ap-criterion` (ii), backward direction:
almost-positioned implies the implication for all `x`. -/
theorem prop_ap_criterion_ii_backward (S : NS) (_hm1 : S.mult + 1 ∈ S)
    (hap : S.IsAlmostPositioned) :
    ∀ x : ℕ, x ∈ S.secondTypeGaps →
      ({x + (S.mult + 1), S.frob - x + (S.mult + 1)} : Finset ℕ) ⊆
        S.Ap (S.mult + 1) := by
  intro x hx z hz
  rw [mem_secondTypeGaps] at hx
  obtain ⟨hxgap, hFgap⟩ := hx
  have hxF : x ≤ S.frob := S.le_frob hxgap
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [mem_Ap]
    refine ⟨?_, Or.inr ?_⟩
    · have h1 : S.frob + S.mult + 1 - (S.frob - x) ∈ S :=
        isAlmostPositioned_mem hap hFgap
      have heq : S.frob + S.mult + 1 - (S.frob - x) = x + (S.mult + 1) := by
        omega
      rwa [heq] at h1
    · have hsub : x + (S.mult + 1) - (S.mult + 1) = x := Nat.add_sub_cancel _ _
      rw [hsub]
      exact hxgap
  · rw [mem_Ap]
    refine ⟨?_, Or.inr ?_⟩
    · have h1 : S.frob + S.mult + 1 - x ∈ S :=
        isAlmostPositioned_mem hap hxgap
      have heq : S.frob + S.mult + 1 - x = S.frob - x + (S.mult + 1) := by
        omega
      rwa [heq] at h1
    · have hsub : S.frob - x + (S.mult + 1) - (S.mult + 1) = S.frob - x :=
        Nat.add_sub_cancel _ _
      rw [hsub]
      exact hFgap

/-- Proposition `prop:ap-criterion` (ii): for `m + 1 ∈ S`, the implication
`x ∈ L(S) ⇒ {x+m+1, F-x+m+1} ⊆ Ap(S,m+1)` for all `x` holds iff `S` is
almost-positioned. -/
theorem prop_ap_criterion_ii (S : NS) (hm1 : S.mult + 1 ∈ S) :
    (∀ x : ℕ, x ∈ S.secondTypeGaps →
      ({x + (S.mult + 1), S.frob - x + (S.mult + 1)} : Finset ℕ) ⊆
        S.Ap (S.mult + 1)) ↔ S.IsAlmostPositioned :=
  ⟨prop_ap_criterion_ii_forward S hm1, prop_ap_criterion_ii_backward S hm1⟩

/-- The map `f(x) = min{x+m+1, F-x+m+1}` of `prop:ap-criterion` (iii). -/
noncomputable def apMap (S : NS) (x : ℕ) : ℕ :=
  min (x + (S.mult + 1)) (S.frob - x + (S.mult + 1))

lemma min_add_sub_eq {S : NS} (hm1 : S.mult + 1 ∈ S) (hF : 2 * S.mult < S.frob) :
    2 * S.mult + 3 ≤ S.frob := by
  have hm : S.mult ∈ S := S.mult_mem
  have h2m : 2 * S.mult ∈ S := by
    have h := S.add_mem hm hm
    have heq : S.mult + S.mult = 2 * S.mult := by omega
    rwa [heq] at h
  have h2m1 : 2 * S.mult + 1 ∈ S := by
    have h := S.add_mem hm hm1
    have heq : S.mult + (S.mult + 1) = 2 * S.mult + 1 := by omega
    rwa [heq] at h
  have h2m2 : 2 * S.mult + 2 ∈ S := by
    have h := S.add_mem hm1 hm1
    have heq : S.mult + 1 + (S.mult + 1) = 2 * S.mult + 2 := by omega
    rwa [heq] at h
  have hFnot : S.frob ∉ S := S.frob_not_mem
  have hne1 : S.frob ≠ 2 * S.mult + 1 := fun h => hFnot (h ▸ h2m1)
  have hne2 : S.frob ≠ 2 * S.mult + 2 := fun h => hFnot (h ▸ h2m2)
  omega

/-- Proposition `prop:ap-criterion` (iii): under almost-positioned and `F > 2m`,
the map `f(x) = min{x+m+1, F-x+m+1}` maps `L(S)` into `L`, has fibres of
size at most two, and `d ≤ 2|L|`. -/
theorem prop_ap_criterion_iii (S : NS) (hm1 : S.mult + 1 ∈ S)
    (hap : S.IsAlmostPositioned) (hF : 2 * S.mult < S.frob) :
    (∀ x ∈ S.secondTypeGaps, apMap S x ∈ S.L) ∧
    (∀ y : ℕ, ((S.secondTypeGaps).filter (fun x => apMap S x = y)).card ≤ 2) ∧
    S.d ≤ 2 * S.L.card := by
  have hback := prop_ap_criterion_ii_backward S hm1 hap
  have hF3 : 2 * S.mult + 3 ≤ S.frob := min_add_sub_eq hm1 hF
  have hmemS : ∀ x ∈ S.secondTypeGaps, apMap S x ∈ S := by
    intro x hx
    have hx' := (mem_secondTypeGaps).1 hx
    have hset := hback x hx
    have h1 : x + (S.mult + 1) ∈ S.Ap (S.mult + 1) := hset (by simp)
    have h2 : S.frob - x + (S.mult + 1) ∈ S.Ap (S.mult + 1) := hset (by simp)
    have h1S : x + (S.mult + 1) ∈ S := ((mem_Ap).1 h1).1
    have h2S : S.frob - x + (S.mult + 1) ∈ S := ((mem_Ap).1 h2).1
    unfold apMap
    rcases le_total (x + (S.mult + 1)) (S.frob - x + (S.mult + 1)) with hle | hle
    · rw [min_eq_left hle]; exact h1S
    · rw [min_eq_right hle]; exact h2S
  have hmemL : ∀ x ∈ S.secondTypeGaps, apMap S x ∈ S.L := by
    intro x hx
    have hx' := (mem_secondTypeGaps).1 hx
    have hxgap : x ∉ S := hx'.1
    have hxF : x ≤ S.frob := S.le_frob hxgap
    have hminS : apMap S x ∈ S := hmemS x hx
    have hsum : x + (S.mult + 1) + (S.frob - x + (S.mult + 1)) = S.frob + 2 * S.mult + 2 := by
      omega
    have hminlt : apMap S x < S.frob := by
      unfold apMap
      by_contra hnot
      have hleF : S.frob ≤ min (x + (S.mult + 1)) (S.frob - x + (S.mult + 1)) :=
        Nat.le_of_not_gt hnot
      have hle1 : S.frob ≤ x + (S.mult + 1) :=
        le_trans hleF (min_le_left _ _)
      have hle2 : S.frob ≤ S.frob - x + (S.mult + 1) :=
        le_trans hleF (min_le_right _ _)
      omega
    refine (S.mem_L).2 ⟨hminS, ?_⟩
    unfold NS.conductor
    omega
  refine ⟨hmemL, ?_, ?_⟩
  · intro y
    have hsub : (S.secondTypeGaps).filter (fun x => apMap S x = y) ⊆
        ({y - (S.mult + 1), S.frob + (S.mult + 1) - y} : Finset ℕ) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxST, hxy⟩ := hx
      have hx' := (mem_secondTypeGaps).1 hxST
      have hxgap : x ∉ S := hx'.1
      have hxF : x ≤ S.frob := S.le_frob hxgap
      have h1 : x + (S.mult + 1) = y ∨ S.frob - x + (S.mult + 1) = y := by
        have hmin := hxy
        unfold apMap at hmin
        rcases le_total (x + (S.mult + 1)) (S.frob - x + (S.mult + 1)) with hle | hle
        · left
          rw [min_eq_left hle] at hmin
          exact hmin
        · right
          rw [min_eq_right hle] at hmin
          exact hmin
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h1 | h1
      · left
        omega
      · right
        omega
    have hcard_pair : (({y - (S.mult + 1), S.frob + (S.mult + 1) - y} : Finset ℕ)).card ≤ 2 :=
      Finset.card_le_two
    exact le_trans (Finset.card_le_card hsub) hcard_pair
  · -- `d ≤ 2 |L|` via the fibre bound
    let f := apMap S
    have himage_sub : (S.secondTypeGaps).image f ⊆ S.L := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hmemL x hx
    have hfib : ∀ y ∈ (S.secondTypeGaps).image f,
        ((S.secondTypeGaps).filter (fun x => f x = y)).card ≤ 2 := by
      intro y _
      exact (by
        -- reuse the fibre bound proved above? It is not named; redo inline
        have hsub : (S.secondTypeGaps).filter (fun x => f x = y) ⊆
            ({y - (S.mult + 1), S.frob + (S.mult + 1) - y} : Finset ℕ) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          obtain ⟨hxST, hxy⟩ := hx
          have hx' := (mem_secondTypeGaps).1 hxST
          have hxgap : x ∉ S := hx'.1
          have hxF : x ≤ S.frob := S.le_frob hxgap
          have h1 : x + (S.mult + 1) = y ∨ S.frob - x + (S.mult + 1) = y := by
            have hmin := hxy
            dsimp only [f] at hmin
            unfold apMap at hmin
            rcases le_total (x + (S.mult + 1)) (S.frob - x + (S.mult + 1)) with hle | hle
            · left
              rw [min_eq_left hle] at hmin
              exact hmin
            · right
              rw [min_eq_right hle] at hmin
              exact hmin
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases h1 with h1 | h1
          · left; omega
          · right; omega
        have hcard_pair : (({y - (S.mult + 1), S.frob + (S.mult + 1) - y} : Finset ℕ)).card ≤ 2 :=
          Finset.card_le_two
        exact le_trans (Finset.card_le_card hsub) hcard_pair)
    have h1 : (S.secondTypeGaps).card ≤ 2 * ((S.secondTypeGaps).image f).card :=
      Finset.card_le_mul_card_image (S.secondTypeGaps) 2 hfib
    have h2 : ((S.secondTypeGaps).image f).card ≤ S.L.card :=
      Finset.card_le_card himage_sub
    change (S.secondTypeGaps).card ≤ 2 * S.L.card
    omega


/-! ## Proposition `prop:d2ell-wilf` (i), (ii) -/

/-- The quoted input `rec:svoray`, as an explicit hypothesis:
every numerical semigroup with at most four primitive generators below its
conductor satisfies Wilf's inequality. -/
abbrev SvorayHypothesis : Prop :=
  ∀ S : NS, S.Pleft.card ≤ 4 → 0 ≤ S.W

lemma Pleft_card_le_embeddingDim (S : NS) : S.Pleft.card ≤ S.embeddingDim := by
  unfold NS.embeddingDim
  apply Finset.card_le_card
  intro x hx
  exact ((S.mem_Pleft).1 hx).1

/-- Proposition `prop:d2ell-wilf` (i): `d ≤ 2|L|` iff `3c ≥ 4g`. -/
theorem prop_d2ell_wilf_i (S : NS) :
    S.d ≤ 2 * S.L.card ↔ 4 * S.genus ≤ 3 * S.conductor :=
  d_le_two_L_iff S

/-- Proposition `prop:d2ell-wilf` (ii), unconditional form for `e ≥ 4`. -/
theorem prop_d2ell_wilf_ii_ge4 (S : NS) (he : 4 ≤ S.embeddingDim)
    (hd : S.d ≤ 2 * S.L.card) : 0 ≤ S.W :=
  d_le_two_L_W_nonneg_of_ge4 S he hd

/-- Proposition `prop:d2ell-wilf` (ii) from the pointwise Svoray bound
`S.Pleft.card ≤ 4 → 0 ≤ S.W` (the shape `NS.SvorayBound S` of
`Paper29Positioned.lean`). -/
theorem prop_d2ell_wilf_ii_of_bound (S : NS) (hsvoray : S.Pleft.card ≤ 4 → 0 ≤ S.W)
    (hd : S.d ≤ 2 * S.L.card) : 0 ≤ S.W := by
  by_cases he : 4 ≤ S.embeddingDim
  · exact d_le_two_L_W_nonneg_of_ge4 S he hd
  · have he3 : S.embeddingDim ≤ 3 := by omega
    have hP : S.Pleft.card ≤ 4 := by
      have := Pleft_card_le_embeddingDim S
      omega
    exact hsvoray hP

/-- Proposition `prop:d2ell-wilf` (ii): if `d ≤ 2|L|` then `W(S) ≥ 0`.
The case `e ≤ 3` uses the quoted input `rec:svoray` as the explicit global
hypothesis `SvorayHypothesis` (so that each instance is `hsvoray S`). -/
theorem prop_d2ell_wilf_ii (S : NS) (hsvoray : SvorayHypothesis)
    (hd : S.d ≤ 2 * S.L.card) : 0 ≤ S.W :=
  prop_d2ell_wilf_ii_of_bound S (hsvoray S) hd

/-- Proposition `prop:d2ell-wilf` (ii) from a global Svoray hypothesis
(alias of `prop_d2ell_wilf_ii`). -/
theorem prop_d2ell_wilf_ii_of_global (S : NS) (hsvoray : SvorayHypothesis)
    (hd : S.d ≤ 2 * S.L.card) : 0 ≤ S.W :=
  prop_d2ell_wilf_ii S hsvoray hd

/-- Proposition `prop:d2ell-wilf` (ii) from the quoted Lemma 38(2) (`e ≤ 3`). -/
theorem prop_d2ell_wilf_ii_of_e23 (S : NS)
    (h38 : S.embeddingDim ≤ 3 → 0 ≤ S.W) (hd : S.d ≤ 2 * S.L.card) : 0 ≤ S.W := by
  by_cases he : 4 ≤ S.embeddingDim
  · exact d_le_two_L_W_nonneg_of_ge4 S he hd
  · exact h38 (by omega)

/-! ## The genus ≤ 4 finite check for `prop:d2ell-wilf` (iii) -/

/-- Validity predicate for a candidate finite gap set `G ⊆ [0,7]`:
`0 ∉ G`, `G` nonempty, and its complement is closed under addition
(the latter only needs checking on `a, b < 8`). -/
def GapSetValid (G : Finset ℕ) : Prop :=
  0 ∉ G ∧ G.Nonempty ∧
  ∀ a ∈ Finset.range 8, ∀ b ∈ Finset.range 8,
    a ∉ G → b ∉ G → a + b ∉ G

instance (G : Finset ℕ) : Decidable (GapSetValid G) := by
  unfold GapSetValid; infer_instance

/-- Maximum of a finset of naturals, totalised at `0` on `∅`. -/
def gapMax (G : Finset ℕ) : ℕ := if h : G.Nonempty then G.max' h else 0

lemma gapMax_gapsFinset (S : NS) : gapMax S.gapsFinset = S.frob := by
  unfold gapMax NS.frob
  rw [dite_eq_left S.gapsFinset_nonempty]

/-- `L` computed from a gap set `G`. -/
noncomputable def gapSetL (G : Finset ℕ) : Finset ℕ :=
  (Finset.range (gapMax G + 1)).filter (fun x => x ∉ G)

/-- Second-type gaps computed from a gap set `G`. -/
noncomputable def gapSetSecondType (G : Finset ℕ) : Finset ℕ :=
  G.filter (fun x => gapMax G - x ∈ G)

/-- The fourteen gap sets of numerical semigroups of genus at most four,
contained in `[0,7]`. -/
def smallGapSets : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), {1, 2}, {1, 3}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 5},
   {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 3, 7}, {1, 2, 4, 5},
   {1, 2, 4, 7}, {1, 3, 5, 7}}

/-- Kernel-checked enumeration of the valid gap sets of cardinal at most four
inside `[0,7]`. -/
theorem smallGapSets_eq :
    (Finset.range 8).powerset.filter (fun G => GapSetValid G ∧ G.card ≤ 4) =
      smallGapSets := by
  decide

lemma L_eq_gapSetL {S : NS} {G : Finset ℕ} (h : S.gapsFinset = G) :
    S.L = gapSetL G := by
  have hF : gapMax G = S.frob := by
    rw [← h]
    exact gapMax_gapsFinset S
  ext x
  rw [NS.mem_L]
  unfold gapSetL
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have hxc := hx.2
      have hc : S.conductor = gapMax G + 1 := by
        unfold NS.conductor; rw [hF]
      omega
    · intro hxG
      have hxgap : x ∈ S.gapsFinset := by rw [h]; exact hxG
      exact ((S.mem_gapsFinset).1 hxgap) hx.1
  · intro hx
    have hxS : x ∈ S := by
      by_contra hnotS
      have hxgap : x ∈ S.gapsFinset := (S.mem_gapsFinset).2 hnotS
      exact hx.2 (by rwa [h] at hxgap)
    refine ⟨hxS, ?_⟩
    have hc : S.conductor = gapMax G + 1 := by
      unfold NS.conductor; rw [hF]
    omega

lemma d_eq_gapSetSecondType {S : NS} {G : Finset ℕ} (h : S.gapsFinset = G) :
    S.d = (gapSetSecondType G).card := by
  have hF : gapMax G = S.frob := by
    rw [← h]
    exact gapMax_gapsFinset S
  have hset : S.secondTypeGaps = gapSetSecondType G := by
    ext x
    rw [mem_secondTypeGaps]
    unfold gapSetSecondType
    rw [Finset.mem_filter]
    constructor
    · intro ⟨hxgap, hFx⟩
      refine ⟨?_, ?_⟩
      · have hxG : x ∈ S.gapsFinset := (S.mem_gapsFinset).2 hxgap
        rwa [h] at hxG
      · have hsub : gapMax G - x = S.frob - x := by rw [hF]
        rw [hsub]
        have hFxG : S.frob - x ∈ S.gapsFinset := (S.mem_gapsFinset).2 hFx
        rwa [h] at hFxG
    · intro ⟨hxG, hFxG⟩
      constructor
      · intro hxS
        have hxgap : x ∈ S.gapsFinset := by rw [h]; exact hxG
        exact ((S.mem_gapsFinset).1 hxgap) hxS
      · intro hFxS
        have hFx : S.frob - x ∈ S.gapsFinset := by
          rw [h, ← hF]; exact hFxG
        exact ((S.mem_gapsFinset).1 hFx) hFxS
  exact congrArg Finset.card hset

lemma gapsFinset_mem_smallGapSets (S : NS) (hg : S.genus ≤ 4) :
    S.gapsFinset ∈ smallGapSets := by
  have hgpos : 1 ≤ S.genus := by
    have hne : S.gapsFinset.Nonempty := S.gapsFinset_nonempty
    have hpos : 0 < S.gapsFinset.card := Finset.card_pos.mpr hne
    exact hpos
  have hFle : S.frob ≤ 7 := by
    have h := frob_le_two_genus_sub_one S
    omega
  have hsub : S.gapsFinset ⊆ Finset.range 8 := by
    intro x hx
    rw [Finset.mem_range]
    have hxgap : x ∉ S := (S.mem_gapsFinset).1 hx
    have hxle : x ≤ S.frob := S.le_frob hxgap
    omega
  have hvalid : GapSetValid S.gapsFinset := by
    refine ⟨?_, S.gapsFinset_nonempty, ?_⟩
    · intro h0
      exact ((S.mem_gapsFinset).1 h0) S.zero_mem
    · intro a _ b _ ha hb hab
      have haS : a ∈ S := by
        by_contra hnotS
        exact ha ((S.mem_gapsFinset).2 hnotS)
      have hbS : b ∈ S := by
        by_contra hnotS
        exact hb ((S.mem_gapsFinset).2 hnotS)
      have habS : a + b ∈ S := S.add_mem haS hbS
      exact (S.mem_gapsFinset).1 hab habS
  have hmem : S.gapsFinset ∈
      (Finset.range 8).powerset.filter (fun G => GapSetValid G ∧ G.card ≤ 4) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub, hvalid, hg⟩
  rw [smallGapSets_eq] at hmem
  exact hmem

/-- Kernel-checked finite arithmetic over the fourteen small gap sets:
`d ≤ 2|L|` holds for all of them except `{1,2,3,4}` (the gaps of `O₅`). -/
lemma smallGapSets_d_le (G : Finset ℕ) (hG : G ∈ smallGapSets) :
    (gapSetSecondType G).card ≤ 2 * (gapSetL G).card ∨ G = {1, 2, 3, 4} := by
  have h : ∀ G ∈ smallGapSets,
      (gapSetSecondType G).card ≤ 2 * (gapSetL G).card ∨ G = {1, 2, 3, 4} := by
    decide
  exact h G hG

lemma d_eq_gapSetSecondType_gapsFinset (S : NS) :
    S.d = (gapSetSecondType S.gapsFinset).card :=
  d_eq_gapSetSecondType rfl

lemma L_card_eq_gapSetL_gapsFinset (S : NS) :
    S.L.card = (gapSetL S.gapsFinset).card := by
  have h := L_eq_gapSetL (S := S) (G := S.gapsFinset) rfl
  rw [h]

lemma d_le_two_L_or_gapsFinset_G5 (S : NS) (hg : S.genus ≤ 4) :
    S.d ≤ 2 * S.L.card ∨ S.gapsFinset = ({1, 2, 3, 4} : Finset ℕ) := by
  have hmem := gapsFinset_mem_smallGapSets S hg
  have hfin := smallGapSets_d_le S.gapsFinset hmem
  rcases hfin with h | h
  · left
    rw [d_eq_gapSetSecondType_gapsFinset, L_card_eq_gapSetL_gapsFinset]
    exact h
  · right
    exact h

lemma d_le_two_L_of_genus_le_three (S : NS) (hg : S.genus ≤ 3) :
    S.d ≤ 2 * S.L.card := by
  rcases d_le_two_L_or_gapsFinset_G5 S (by omega) with h | h
  · exact h
  · exfalso
    have hgen : S.genus = 4 := by
      rw [show S.genus = S.gapsFinset.card from rfl, h]
      decide
    omega

/-! ## The ordinary semigroup `O₅` -/

/-- Construct a numerical semigroup from a finite nonempty set of gaps. -/
def ofGaps (G : Finset ℕ) (h0 : 0 ∉ G) (hne : G.Nonempty)
    (hadd : ∀ a b : ℕ, a ∉ G → b ∉ G → a + b ∉ G) : NS where
  carrier := {n : ℕ | n ∉ G}
  zero_mem := h0
  add_mem := fun ha hb => hadd _ _ ha hb
  finite_compl := by
    have h : {n : ℕ | n ∉ ({n : ℕ | n ∉ G} : Set ℕ)} = (G : Set ℕ) := by
      classical
      ext n
      simp
    rw [h]
    exact G.finite_toSet
  exists_gap := by
    rcases hne with ⟨g, hg⟩
    exact ⟨g, fun h => h hg⟩

def G5 : Finset ℕ := {1, 2, 3, 4}

lemma G5_nonempty : G5.Nonempty := by decide
lemma G5_zero_not_mem : 0 ∉ G5 := by decide

lemma G5_add_closed : ∀ a b : ℕ, a ∉ G5 → b ∉ G5 → a + b ∉ G5 := by
  intro a b ha hb h
  simp [G5] at ha hb h
  omega

/-- `O₅ = {0} ∪ [5,∞)`, the ordinary numerical semigroup of multiplicity five. -/
def O5 : NS := ofGaps G5 G5_zero_not_mem G5_nonempty G5_add_closed

lemma O5_gapsFinset : O5.gapsFinset = G5 := by
  ext x
  rw [O5.mem_gapsFinset]
  constructor
  · intro hxnot
    by_contra hxG
    exact hxnot hxG
  · intro hxG hxO5
    exact hxO5 hxG

lemma O5_genus : O5.genus = 4 := by
  rw [show O5.genus = O5.gapsFinset.card from rfl, O5_gapsFinset]
  decide

lemma O5_frob : O5.frob = 4 := by
  rw [← gapMax_gapsFinset O5, O5_gapsFinset]
  decide

lemma O5_conductor : O5.conductor = 5 := by
  unfold NS.conductor
  rw [O5_frob]

lemma O5_L_card : O5.L.card = 1 := by
  rw [L_eq_gapSetL (S := O5) (G := G5) O5_gapsFinset]
  decide

lemma O5_d : O5.d = 3 := by
  rw [d_eq_gapSetSecondType (S := O5) (G := G5) O5_gapsFinset]
  decide

lemma O5_mem_iff (x : ℕ) : x ∈ O5 ↔ x ∉ G5 := Iff.rfl

lemma O5_mult : O5.mult = 5 := by
  apply le_antisymm
  · exact O5.mult_le (by change 5 ∉ G5; decide) (by norm_num)
  · by_contra hnot
    have hlt : O5.mult < 5 := by omega
    have hpos : 0 < O5.mult := O5.mult_pos
    have hmem : O5.mult ∈ O5 := O5.mult_mem
    have hG : O5.mult ∈ G5 := by
      interval_cases O5.mult <;> decide
    exact hmem hG

lemma O5_pos_ge_five {n : ℕ} (hn : n ∈ O5) (hpos : 0 < n) : 5 ≤ n := by
  by_contra hnot
  have hlt : n < 5 := by omega
  have hG : n ∈ G5 := by
    interval_cases n <;> decide
  exact hn hG

lemma O5_mem_primitives_iff {x : ℕ} :
    x ∈ O5.primitives ↔ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by
  rw [O5.mem_primitives]
  constructor
  · intro hx
    have hxlt : x < O5.conductor + O5.mult := O5.primitive_lt_conductor_add_mult hx
    rw [O5_conductor, O5_mult] at hxlt
    have hxS : x ∈ O5 := hx.1
    have hxnotG : x ∉ G5 := hxS
    have hxpos : 0 < x := hx.2.1
    simp [G5] at hxnotG
    interval_cases x <;> simp_all
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by change 5 ∉ G5; decide, by norm_num, ?_⟩
      intro y z hy hz hyp hzp heq
      have hy5 := O5_pos_ge_five hy hyp
      have hz5 := O5_pos_ge_five hz hzp
      omega
    · refine ⟨by change 6 ∉ G5; decide, by norm_num, ?_⟩
      intro y z hy hz hyp hzp heq
      have hy5 := O5_pos_ge_five hy hyp
      have hz5 := O5_pos_ge_five hz hzp
      omega
    · refine ⟨by change 7 ∉ G5; decide, by norm_num, ?_⟩
      intro y z hy hz hyp hzp heq
      have hy5 := O5_pos_ge_five hy hyp
      have hz5 := O5_pos_ge_five hz hzp
      omega
    · refine ⟨by change 8 ∉ G5; decide, by norm_num, ?_⟩
      intro y z hy hz hyp hzp heq
      have hy5 := O5_pos_ge_five hy hyp
      have hz5 := O5_pos_ge_five hz hzp
      omega
    · refine ⟨by change 9 ∉ G5; decide, by norm_num, ?_⟩
      intro y z hy hz hyp hzp heq
      have hy5 := O5_pos_ge_five hy hyp
      have hz5 := O5_pos_ge_five hz hzp
      omega

lemma O5_embeddingDim : O5.embeddingDim = 5 := by
  unfold NS.embeddingDim
  have h : O5.primitives = {5, 6, 7, 8, 9} := by
    ext x
    rw [O5_mem_primitives_iff]
    simp
  rw [h]
  decide

lemma O5_q : O5.q = 1 := by
  unfold NS.q
  rw [O5_conductor, O5_mult]

lemma O5_rho : O5.rho = 0 := by
  unfold NS.rho
  rw [O5_q, O5_mult, O5_conductor]

lemma O5_Pleft_card : O5.Pleft.card = 0 := by
  have h : O5.Pleft = ∅ := by
    ext x
    rw [O5.mem_Pleft]
    constructor
    · intro hx
      have hprim := (O5_mem_primitives_iff).1 hx.1
      have hlt : x < O5.conductor := hx.2
      rw [O5_conductor] at hlt
      rcases hprim with rfl | rfl | rfl | rfl | rfl <;> omega
    · intro hx
      simp at hx
  rw [h]
  simp

lemma O5_dq : O5.dq = 0 := by
  unfold NS.dq
  have hempty : O5.Dq = ∅ := by
    ext x
    rw [O5.mem_Dq]
    constructor
    · intro hx
      exfalso
      obtain ⟨hxS, hxlev, hxnotprim⟩ := hx
      apply hxnotprim
      rw [O5_mem_primitives_iff]
      have hlev1 : O5.inLevel 1 x := by
        rw [← O5_q]
        exact hxlev
      unfold NS.inLevel at hlev1
      rw [O5_mult, O5_rho] at hlev1
      have hxge : 5 ≤ x := by omega
      have hxlt : x < 10 := by omega
      interval_cases x <;> simp
    · intro hx
      simp at hx
  rw [hempty]
  simp

lemma O5_W : O5.W = 0 := by
  unfold NS.W
  rw [O5_embeddingDim, O5_L_card, O5_conductor]
  norm_num

lemma O5_W0 : O5.W0 = 0 := by
  unfold NS.W0
  rw [O5_Pleft_card, O5_L_card, O5_q, O5_dq, O5_rho]
  norm_num

/-- Proposition `prop:d2ell-wilf` (iii): the bound `d ≤ 2|L|` fails for `O₅`,
all semigroups of genus at most three satisfy it, and `O₅` is the unique
smallest counterexample (among semigroups of genus at most four, only the gap
set of `O₅` fails). -/
theorem prop_d2ell_wilf_iii :
    (∀ S : NS, S.genus ≤ 3 → S.d ≤ 2 * S.L.card) ∧
    (∀ S : NS, S.genus = 4 →
      S.d ≤ 2 * S.L.card ∨ S.gapsFinset = ({1, 2, 3, 4} : Finset ℕ)) ∧
    (O5.genus = 4 ∧ O5.conductor = 5 ∧ O5.mult = 5 ∧ O5.embeddingDim = 5 ∧
      O5.L.card = 1 ∧ O5.d = 3 ∧ O5.W0 = 0 ∧ O5.W = 0 ∧
      ¬ O5.d ≤ 2 * O5.L.card) ∧
    (∀ S : NS, ¬ S.d ≤ 2 * S.L.card → S.genus ≤ 4 →
      S.gapsFinset = ({1, 2, 3, 4} : Finset ℕ) ∧ S.genus = 4 ∧ S.conductor = 5) := by
  refine ⟨d_le_two_L_of_genus_le_three, ?_, ?_, ?_⟩
  · intro S hg
    rcases d_le_two_L_or_gapsFinset_G5 S (by omega) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · refine ⟨O5_genus, O5_conductor, O5_mult, O5_embeddingDim, O5_L_card, O5_d,
      O5_W0, O5_W, ?_⟩
    rw [O5_d, O5_L_card]
    norm_num
  · intro S h hg
    have hG := d_le_two_L_or_gapsFinset_G5 S hg
    have hgaps : S.gapsFinset = ({1, 2, 3, 4} : Finset ℕ) := by
      rcases hG with hd | hG
      · exact absurd hd h
      · exact hG
    refine ⟨hgaps, ?_, ?_⟩
    · rw [show S.genus = S.gapsFinset.card from rfl, hgaps]
      decide
    · have hF : S.frob = 4 := by
        rw [← gapMax_gapsFinset S, hgaps]
        decide
      unfold NS.conductor
      rw [hF]

/-- Minimality consequence: every counterexample has genus at least four, and
the only counterexample of genus four is the gap set of `O₅`. -/
theorem d2ell_counterexample_minimal (S : NS) (h : ¬ S.d ≤ 2 * S.L.card) :
    4 ≤ S.genus ∧ (S.genus = 4 →
      S.gapsFinset = ({1, 2, 3, 4} : Finset ℕ) ∧ S.conductor = 5) := by
  have hmain := prop_d2ell_wilf_iii
  constructor
  · by_contra hlt
    have hle : S.genus ≤ 3 := by omega
    exact h (hmain.1 S hle)
  · intro hg
    have hcl := hmain.2.2.2 S h (by omega)
    exact ⟨hcl.1, hcl.2.2⟩

/-- Two numerical semigroups with the same finite gap set are equal. -/
lemma NS_eq_of_gapsFinset_eq {S T : NS} (h : S.gapsFinset = T.gapsFinset) : S = T := by
  have hmem : ∀ n, n ∈ S ↔ n ∈ T := by
    intro n
    constructor
    · intro hS
      by_contra hT
      have hg : n ∈ T.gapsFinset := (T.mem_gapsFinset).2 hT
      rw [← h] at hg
      exact ((S.mem_gapsFinset).1 hg) hS
    · intro hT
      by_contra hS
      have hg : n ∈ S.gapsFinset := (S.mem_gapsFinset).2 hS
      rw [h] at hg
      exact ((T.mem_gapsFinset).1 hg) hT
  cases S with
  | mk c1 z1 a1 f1 e1 =>
    cases T with
    | mk c2 z2 a2 f2 e2 =>
      have hc : c1 = c2 := by
        ext n
        exact hmem n
      subst hc
      rfl

/-- The unique smallest counterexample to `d ≤ 2|L|` is `O₅`: any
counterexample of genus at most four is literally `O5`. -/
theorem d2ell_counterexample_genus_le_four_eq_O5 (S : NS)
    (h : ¬ S.d ≤ 2 * S.L.card) (hg : S.genus ≤ 4) : S = O5 := by
  have hcl := prop_d2ell_wilf_iii.2.2.2 S h hg
  exact NS_eq_of_gapsFinset_eq (by rw [hcl.1, O5_gapsFinset]; rfl)

end Paper29Ap
end NumericalSemigroup

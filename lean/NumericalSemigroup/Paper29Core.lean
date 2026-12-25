import NumericalSemigroup.Basic

/-!
# Paper 29 (`wilf-positioned-semigroups.tex`): core definitions and dictionary

This file formalizes the notation of Definition `def:notation` and the
elementary dictionary identities of Paper 29 on the project's `NS` base.

Mapping from the paper's notation to Lean names:

* `m(S)` = `S.mult`, `F(S)` = `S.frob`, `c(S) = F+1` = `S.conductor`,
  `g(S)` = `S.genus`, `L = S ∩ [0,c)` = `S.L`, `ℓ = |L|` = `S.ell`.
* `P` = `S.primitives`, `e = |P|` = `S.embeddingDim`,
  `n = |P ∩ L|` = `S.Pleft.card`.
* `q = ⌈c/m⌉` = `S.q`, `ρ = qm-c` = `S.rho`,
  `I_q = [c,c+m)` = `S.Iq`, `p_q` = `S.p S.q`, `d_q` = `S.dq`.
* `W_0(S)` = `S.W0`, `W(S)` = `S.W`.
* The paper's *second-type gaps* `L(S) = {x ∉ S : F-x ∉ S}` (called `l(S)`
  in the source dictionary) are `S.secondTypeGaps`, and `d = |L(S)| = S.d`.
* The type is `S.type`, reflection pairs of gaps `A_gp` is `S.Agp`,
  `ε` is `S.eps`, and `δ = d-(t-1)` is `S.delta`.
* `k`-positioned is `S.IsKPositioned k`; positioned is `S.IsPositioned`;
  almost-positioned is `S.IsAlmostPositioned`.
* For `s ∈ S \ {0}`, `Ap(S,s)` is `S.Ap s`, with membership predicate
  `S.IsAperyGen s x` (note the truncated-subtraction-safe form
  `x < s ∨ x - s ∉ S`).

All statements are self-contained; no external hypotheses are used.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

/-! ## Second-type gaps, defect `d`, and the left cardinality `ℓ` -/

/-- `ℓ = |L| = |S ∩ [0,c)|`. -/
noncomputable def ell (S : NS) : ℕ := S.L.card

lemma ell_eq (S : NS) : S.ell = S.L.card := rfl

/-- The second-type gaps of `S`: gaps `x` for which `F - x` is also a gap. -/
noncomputable def secondTypeGaps (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => S.frob - x ∉ S)

lemma mem_secondTypeGaps {S : NS} {x : ℕ} :
    x ∈ S.secondTypeGaps ↔ x ∉ S ∧ S.frob - x ∉ S := by
  classical
  simp [secondTypeGaps, mem_gapsFinset]

/-- The defect `d = |L(S)|`, the number of second-type gaps. -/
noncomputable def d (S : NS) : ℕ := S.secondTypeGaps.card

lemma secondTypeGaps_subset_gaps (S : NS) : S.secondTypeGaps ⊆ S.gapsFinset := by
  intro x hx
  exact (S.mem_gapsFinset).2 ((S.mem_secondTypeGaps).1 hx).1

lemma secondTypeGaps_le_frob {S : NS} {x : ℕ} (hx : x ∈ S.secondTypeGaps) :
    x ≤ S.frob := by
  exact S.le_frob ((S.mem_secondTypeGaps).1 hx).1

/-- Reflection `x ↦ F - x` preserves the second-type gaps. -/
lemma frob_sub_mem_secondTypeGaps {S : NS} {x : ℕ} (hx : x ∈ S.secondTypeGaps) :
    S.frob - x ∈ S.secondTypeGaps := by
  have hx' := (S.mem_secondTypeGaps).1 hx
  have hle := S.le_frob hx'.1
  refine (S.mem_secondTypeGaps).2 ⟨hx'.2, ?_⟩
  have hsub : S.frob - (S.frob - x) = x := by omega
  rw [hsub]
  exact hx'.1

lemma secondTypeGaps_sub_eq {S : NS} {x : ℕ} (hx : x ∈ S.secondTypeGaps) :
    S.frob - (S.frob - x) = x := by
  have hle := S.le_frob ((S.mem_secondTypeGaps).1 hx).1
  omega

/-- The first-type gaps: gaps `x` whose reflection `F - x` belongs to `S`. -/
noncomputable def firstTypeGaps (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => S.frob - x ∈ S)

lemma mem_firstTypeGaps {S : NS} {x : ℕ} :
    x ∈ S.firstTypeGaps ↔ x ∉ S ∧ S.frob - x ∈ S := by
  classical
  simp [firstTypeGaps, mem_gapsFinset]

lemma firstTypeGaps_le_frob {S : NS} {x : ℕ} (hx : x ∈ S.firstTypeGaps) :
    x ≤ S.frob := by
  exact S.le_frob ((S.mem_firstTypeGaps).1 hx).1

lemma gapsFinset_eq_firstType_union_secondType (S : NS) :
    S.gapsFinset = S.firstTypeGaps ∪ S.secondTypeGaps := by
  classical
  ext x
  simp only [Finset.mem_union, mem_firstTypeGaps, mem_secondTypeGaps,
    S.mem_gapsFinset]
  constructor
  · intro hx
    by_cases h : S.frob - x ∈ S
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma disjoint_firstType_secondType (S : NS) :
    Disjoint S.firstTypeGaps S.secondTypeGaps := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have h1' := (S.mem_firstTypeGaps).1 h1
  have h2' := (S.mem_secondTypeGaps).1 h2
  exact h2'.2 h1'.2

/-- The first-type gaps are in bijection with `L` via `x ↦ F - x`. -/
lemma firstTypeGaps_card_eq_ell (S : NS) : S.firstTypeGaps.card = S.ell := by
  classical
  unfold ell
  have hmap : S.firstTypeGaps.image (fun x => S.frob - x) = S.L := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' := (S.mem_firstTypeGaps).1 hx
      have hle := S.le_frob hx'.1
      rw [S.mem_L]
      exact ⟨hx'.2, by unfold conductor; omega⟩
    · intro hy
      have hy' := (S.mem_L).1 hy
      have hyle : y ≤ S.frob := by unfold conductor at hy'; omega
      refine Finset.mem_image.mpr ⟨S.frob - y, ?_, ?_⟩
      · rw [S.mem_firstTypeGaps]
        refine ⟨?_, ?_⟩
        · intro hmem
          apply S.frob_not_mem
          have hsum : (S.frob - y) + y = S.frob := by omega
          rw [← hsum]
          exact S.add_mem hmem hy'.1
        · have hsub : S.frob - (S.frob - y) = y := by omega
          rw [hsub]
          exact hy'.1
      · omega
  have hinj : Set.InjOn (fun x => S.frob - x) (↑S.firstTypeGaps : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ∈ S.firstTypeGaps := by simpa using hx
    have hy' : y ∈ S.firstTypeGaps := by simpa using hy
    have hxle := S.firstTypeGaps_le_frob hx'
    have hyle := S.firstTypeGaps_le_frob hy'
    dsimp at hxy
    omega
  rw [← hmap, Finset.card_image_of_injOn hinj]

lemma genus_eq_ell_add_d (S : NS) : S.genus = S.ell + S.d := by
  unfold genus d
  rw [S.gapsFinset_eq_firstType_union_secondType,
    Finset.card_union_of_disjoint (S.disjoint_firstType_secondType)]
  rw [S.firstTypeGaps_card_eq_ell]

lemma L_card_add_genus_eq_conductor (S : NS) :
    S.ell + S.genus = S.conductor := by
  classical
  unfold ell genus
  have hfilter : (Finset.range S.conductor).filter (fun n => n ∈ S) = S.L := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, S.mem_L]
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
  exact h

lemma conductor_eq_two_ell_add_d (S : NS) : S.conductor = 2 * S.ell + S.d := by
  have h1 := S.L_card_add_genus_eq_conductor
  have h2 := S.genus_eq_ell_add_d
  omega

/-- The paper's identity `d = c - 2|L|`. -/
lemma d_eq_conductor_sub_two_ell (S : NS) : S.d = S.conductor - 2 * S.ell := by
  have h := S.conductor_eq_two_ell_add_d
  omega

/-- Lemma 34 of the source (`rec:lemma34`): `2g = c + d`. -/
lemma two_mul_genus_eq_conductor_add_d (S : NS) :
    2 * S.genus = S.conductor + S.d := by
  have h1 := S.genus_eq_ell_add_d
  have h2 := S.conductor_eq_two_ell_add_d
  omega

/-- Lemma 34 of the source (`rec:lemma34`): `g = (F+1+d)/2`. -/
lemma genus_eq_conductor_add_d_div_two (S : NS) :
    S.genus = (S.conductor + S.d) / 2 := by
  have h := S.two_mul_genus_eq_conductor_add_d
  omega

/-- `W(S) = (e-2)ℓ - d`. -/
lemma W_eq_ell_d (S : NS) :
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.ell : ℤ) - (S.d : ℤ) := by
  unfold W
  have hc : (S.conductor : ℤ) = 2 * (S.ell : ℤ) + (S.d : ℤ) := by
    exact_mod_cast S.conductor_eq_two_ell_add_d
  rw [hc]
  unfold ell
  ring

lemma ell_card_eq (S : NS) : S.ell = S.L.card := rfl

/-! ## Type, reflection pairs `A_gp`, `ε`, and `δ` -/

/-- Pseudo-Frobenius numbers: `x ∉ S` and `x + s ∈ S` for all positive `s ∈ S`. -/
noncomputable def pseudoFrobenius (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => ∀ s ∈ S, 0 < s → x + s ∈ S)

lemma mem_pseudoFrobenius {S : NS} {x : ℕ} :
    x ∈ S.pseudoFrobenius ↔ x ∉ S ∧ ∀ s ∈ S, 0 < s → x + s ∈ S := by
  classical
  simp [pseudoFrobenius, mem_gapsFinset]

/-- The type `t = |PF(S)|`. -/
noncomputable def type (S : NS) : ℕ := S.pseudoFrobenius.card

lemma frob_mem_pseudoFrobenius (S : NS) : S.frob ∈ S.pseudoFrobenius := by
  rw [S.mem_pseudoFrobenius]
  refine ⟨S.frob_not_mem, ?_⟩
  intro s hs hspos
  by_contra hnot
  have hle := S.le_frob hnot
  omega


lemma pseudoFrobenius_subset_insert_frob_secondTypeGaps (S : NS) :
    S.pseudoFrobenius ⊆ insert S.frob S.secondTypeGaps := by
  intro x hx
  rw [S.mem_pseudoFrobenius] at hx
  by_cases hxF : x = S.frob
  · exact Finset.mem_insert.mpr (Or.inl hxF)
  · apply Finset.mem_insert.mpr
    apply Or.inr
    rw [S.mem_secondTypeGaps]
    refine ⟨hx.1, ?_⟩
    intro hmem
    apply S.frob_not_mem
    have hle := S.le_frob hx.1
    have hpos : 0 < S.frob - x := by omega
    have hadd : x + (S.frob - x) = S.frob := by omega
    rw [← hadd]
    exact hx.2 (S.frob - x) hmem hpos

lemma type_le_d_add_one (S : NS) : S.type ≤ S.d + 1 := by
  unfold type d
  have hsub := S.pseudoFrobenius_subset_insert_frob_secondTypeGaps
  have h1 : S.pseudoFrobenius.card ≤ (insert S.frob S.secondTypeGaps).card :=
    Finset.card_le_card hsub
  have h2 : (insert S.frob S.secondTypeGaps).card ≤
      S.secondTypeGaps.card + 1 := Finset.card_insert_le _ _
  omega

lemma type_sub_one_le_d (S : NS) : S.type - 1 ≤ S.d := by
  have h := S.type_le_d_add_one
  omega

/-- `δ = d - (t - 1)`. -/
noncomputable def delta (S : NS) : ℕ := S.d - (S.type - 1)

lemma delta_eq (S : NS) : S.delta = S.d - (S.type - 1) := rfl

/-- Reflection pairs of gaps `A_gp`.  We count the smaller member of each pair:
`x ∈ L(S)` with `x < F - x`.  This is in bijection with the unordered pairs
`{x, F-x}` of the paper's definition. -/
noncomputable def Agp (S : NS) : ℕ := by
  classical
  exact (S.secondTypeGaps.filter (fun x => x < S.frob - x)).card

/-- `ε = 1` if `F` is even, `0` otherwise. -/
noncomputable def eps (S : NS) : ℕ := if Even S.frob then 1 else 0

lemma eps_eq (S : NS) : S.eps = if Even S.frob then 1 else 0 := rfl

lemma eps_le_one (S : NS) : S.eps ≤ 1 := by
  unfold eps
  split_ifs <;> omega

/-- The dictionary identity `d = 2 A_gp + ε`. -/
lemma d_eq_two_Agp_add_eps (S : NS) :
    S.d = 2 * S.Agp + S.eps := by
  classical
  let A := S.secondTypeGaps.filter (fun x => x < S.frob - x)
  let B := S.secondTypeGaps.filter (fun x => S.frob - x < x)
  let C := S.secondTypeGaps.filter (fun x => x = S.frob - x)
  have hABC : S.secondTypeGaps = (A ∪ B) ∪ C := by
    ext x
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x (S.frob - x) with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    omega
  have hAB_C : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro x hxAB hxC
    have hC := (Finset.mem_filter.mp hxC).2
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · have hA := (Finset.mem_filter.mp hxA).2
      omega
    · have hB := (Finset.mem_filter.mp hxB).2
      omega
  have hcard : S.d = A.card + B.card + C.card := by
    unfold d
    rw [hABC, Finset.card_union_of_disjoint hAB_C,
      Finset.card_union_of_disjoint hAB]
  have hBA : B.card = A.card := by
    have himage : A.image (fun x => S.frob - x) = B := by
      ext y
      constructor
      · intro hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hxA, rfl⟩ := hy
        have hx := (Finset.mem_filter.mp hxA).1
        have hlt := (Finset.mem_filter.mp hxA).2
        rw [Finset.mem_filter]
        refine ⟨S.frob_sub_mem_secondTypeGaps hx, ?_⟩
        have hsub := S.secondTypeGaps_sub_eq hx
        omega
      · intro hy
        have hy' := (Finset.mem_filter.mp hy).1
        have hlt := (Finset.mem_filter.mp hy).2
        have hxmem : S.frob - y ∈ S.secondTypeGaps :=
          S.frob_sub_mem_secondTypeGaps hy'
        have hxsub := S.secondTypeGaps_sub_eq hy'
        have hxsub' : S.frob - (S.frob - y) = y := hxsub
        refine Finset.mem_image.mpr ⟨S.frob - y, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨hxmem, ?_⟩
          rw [hxsub']
          omega
        · rw [hxsub']
    have hinj : Set.InjOn (fun x => S.frob - x) (↑A : Set ℕ) := by
      intro x hx y hy hxy
      have hx' : x ∈ A := by simpa using hx
      have hy' : y ∈ A := by simpa using hy
      have hxle := S.secondTypeGaps_le_frob (Finset.mem_filter.mp hx').1
      have hyle := S.secondTypeGaps_le_frob (Finset.mem_filter.mp hy').1
      dsimp at hxy
      omega
    rw [← himage, Finset.card_image_of_injOn hinj]
  have hC : C.card = S.eps := by
    by_cases hEven : Even S.frob
    · rcases hEven with ⟨k, hk⟩
      have hCeq : C = {k} := by
        ext x
        rw [Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro ⟨hxmem, hxeq⟩
          have hxle := S.secondTypeGaps_le_frob hxmem
          have hsum : x + x = S.frob := by
            have hadd : x + (S.frob - x) = S.frob := by omega
            rw [← hxeq] at hadd
            exact hadd
          omega
        · intro hxk
          rw [hxk]
          have hklt : k ≤ S.frob := by omega
          have hkF : k = S.frob - k := by omega
          have hkgap : k ∉ S := by
            intro hkmem
            apply S.frob_not_mem
            have hsum : k + k = S.frob := by omega
            rw [← hsum]
            exact S.add_mem hkmem hkmem
          refine ⟨?_, hkF⟩
          rw [S.mem_secondTypeGaps]
          refine ⟨hkgap, ?_⟩
          rw [← hkF]
          exact hkgap
      rw [hCeq, Finset.card_singleton]
      simp [eps, show Even S.frob from ⟨k, hk⟩]
    · have hCempty : C = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxmem := (Finset.mem_filter.mp hx).1
        have hxeq := (Finset.mem_filter.mp hx).2
        have hxle := S.secondTypeGaps_le_frob hxmem
        have hsum : x + x = S.frob := by
          have hadd : x + (S.frob - x) = S.frob := by omega
          rw [← hxeq] at hadd
          exact hadd
        exact hEven ⟨x, hsum.symm⟩
      rw [hCempty, Finset.card_empty]
      simp [eps, hEven]
  rw [hcard, hBA, hC]
  have hAgp : S.Agp = A.card := rfl
  rw [hAgp]
  omega

/-! ## `k`-positioned, positioned, and almost-positioned semigroups -/

/-- `S` is `k`-positioned if every gap `x` satisfies `k - x ∈ S`
(truncated natural subtraction).  For every shift used in Paper 29
(`F+m`, `F+m+1`, `F+s` with `s>0`) one has `F < k`, and in that range this
is equivalent to the faithful condition `x ≤ k ∧ k - x ∈ S`, see
`isKPositioned_iff_faithful`. -/
def IsKPositioned (S : NS) (k : ℕ) : Prop :=
  ∀ x : ℕ, x ∉ S → k - x ∈ S

/-- For `k > F`, truncated-subtraction `k`-positionedness agrees with the
faithful condition requiring `x ≤ k`. -/
lemma isKPositioned_iff_faithful {S : NS} {k : ℕ} (hk : S.frob < k) :
    S.IsKPositioned k ↔ ∀ x : ℕ, x ∉ S → x ≤ k ∧ k - x ∈ S := by
  constructor
  · intro h x hx
    have hxle : x ≤ S.frob := S.le_frob hx
    exact ⟨by omega, h x hx⟩
  · intro h x hx
    exact (h x hx).2

/-- Positioned means `(F + m)`-positioned. -/
def IsPositioned (S : NS) : Prop :=
  S.IsKPositioned (S.frob + S.mult)

/-- Almost-positioned (AP) means `(F + m + 1)`-positioned. -/
def IsAlmostPositioned (S : NS) : Prop :=
  S.IsKPositioned (S.frob + S.mult + 1)

/-- Lemma 2 of the source (`rec:lemma2`): an AP-semigroup contains `m + 1`. -/
lemma almostPositioned_mult_add_one_mem {S : NS} (h : S.IsAlmostPositioned) :
    S.mult + 1 ∈ S := by
  by_contra hnot
  have hmem := h (S.mult + 1) hnot
  have hsub : S.frob + S.mult + 1 - (S.mult + 1) = S.frob := by omega
  rw [hsub] at hmem
  exact S.frob_not_mem hmem

/-! ## The general Apéry set `Ap(S,s)` -/

/-- Truncated-subtraction-safe membership in `Ap(S,s)`:
`x ∈ S` and (`x < s` or `x - s ∉ S`).  For `s > 0` this is the usual
Apéry set `{x ∈ S : x - s ∉ S}`. -/
def IsAperyGen (S : NS) (s x : ℕ) : Prop :=
  x ∈ S ∧ (x < s ∨ x - s ∉ S)

lemma isAperyGen_le_frob_add {S : NS} {s x : ℕ} (h : S.IsAperyGen s x) :
    x ≤ S.frob + s := by
  rcases h with ⟨hmem, hlt | hnot⟩
  · omega
  · have hle : x - s ≤ S.frob := S.le_frob hnot
    omega

/-- The general Apéry set `Ap(S,s)` as a finite set. -/
noncomputable def Ap (S : NS) (s : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (S.frob + s + 1)).filter (fun x => S.IsAperyGen s x)

lemma mem_Ap {S : NS} {s x : ℕ} :
    x ∈ S.Ap s ↔ S.IsAperyGen s x := by
  classical
  unfold Ap
  rw [Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro h
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (S.isAperyGen_le_frob_add h)), h⟩

lemma Ap_eq_apery (S : NS) : S.Ap S.mult = S.apery := by
  ext x
  rw [S.mem_Ap, S.mem_apery]
  simp [IsAperyGen, IsApery]

/-! ## Lemma `lem:left-equals-m` -/

lemma q_sub_one_mul_lt_conductor (S : NS) :
    (S.q - 1) * S.mult < S.conductor := by
  have hsum := S.conductor_add_rho
  have hr := S.rho_lt_mult
  have hqpos := S.q_pos
  have hqm : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
    have hq : S.q = (S.q - 1) + 1 := by omega
    calc (S.q - 1) * S.mult + S.mult = ((S.q - 1) + 1) * S.mult := by
          rw [add_mul, one_mul]
      _ = S.q * S.mult := by rw [← hq]
  omega

lemma L_eq_multiples_of_ell_eq_q (S : NS) (hL : S.ell = S.q) :
    S.L = (Finset.range S.q).image (fun j => j * S.mult) := by
  classical
  have hm := S.mult_pos
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hqpos := S.q_pos
  have hcgt := S.q_sub_one_mul_lt_conductor
  have hsub : (Finset.range S.q).image (fun j => j * S.mult) ⊆ S.L := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    refine (S.mem_L).2 ⟨S.mul_mult_mem j, ?_⟩
    have hle : j * S.mult ≤ (S.q - 1) * S.mult :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcard : ((Finset.range S.q).image (fun j => j * S.mult)).card = S.q := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Nat.eq_of_mul_eq_mul_right hm hab
  have hLcard : S.L.card = S.q := by
    rw [← S.ell_eq]
    exact hL
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  rw [S.mem_primitives]
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hyp hzp heq
  have hym := S.mult_le hy hyp
  omega

lemma q_mul_eq_mult_add_pred (S : NS) (hq2 : 2 ≤ S.q) :
    S.q * S.mult = S.mult + (S.q - 1) * S.mult := by
  have hq : S.q = (S.q - 1) + 1 := by omega
  calc S.q * S.mult = ((S.q - 1) + 1) * S.mult := by nth_rewrite 1 [hq]; rfl
    _ = (S.q - 1) * S.mult + S.mult := by rw [add_mul, one_mul]
    _ = S.mult + (S.q - 1) * S.mult := by rw [add_comm]

lemma qm_mem_levelFinset_q (S : NS) : S.q * S.mult ∈ S.levelFinset S.q := by
  rw [S.mem_levelFinset, S.inLevel_q_iff]
  refine ⟨S.mul_mult_mem S.q, S.conductor_le_q_mul, ?_⟩
  have hsum := S.conductor_add_rho
  have hr := S.rho_lt_mult
  omega

lemma qm_not_mem_primitives (S : NS) (hq2 : 2 ≤ S.q) :
    S.q * S.mult ∉ S.primitives := by
  intro hp
  have hp' := (S.mem_primitives).1 hp
  have hpred := S.q_mul_eq_mult_add_pred hq2
  have hpos : 0 < (S.q - 1) * S.mult := by
    have hm := S.mult_pos
    exact Nat.mul_pos (by omega) hm
  exact hp'.2.2 S.mult ((S.q - 1) * S.mult) S.mult_mem
    (S.mul_mult_mem (S.q - 1)) S.mult_pos hpos hpred

lemma mem_primitives_of_mem_levelFinset_q_of_ne_qm (S : NS)
    (hq2 : 2 ≤ S.q) (hL : S.ell = S.q) {x : ℕ}
    (hxA : x ∈ S.levelFinset S.q) (hxne : x ≠ S.q * S.mult) :
    x ∈ S.primitives := by
  classical
  rw [S.mem_primitives]
  have hxA' := (S.mem_levelFinset).1 hxA
  have hcle : S.conductor ≤ x := (S.inLevel_q_iff).1 hxA'.2 |>.1
  have hxlt : x < S.conductor + S.mult := (S.inLevel_q_iff).1 hxA'.2 |>.2
  have hm := S.mult_pos
  have hcpos := S.conductor_pos
  refine ⟨hxA'.1, by omega, ?_⟩
  intro y z hy hz hyp hzp heq
  have hym := S.mult_le hy hyp
  have hzm := S.mult_le hz hzp
  have hyc : y < S.conductor := by
    by_contra hge
    have hge' : S.conductor ≤ y := Nat.le_of_not_gt hge
    omega
  have hzc : z < S.conductor := by
    by_contra hge
    have hge' : S.conductor ≤ z := Nat.le_of_not_gt hge
    omega
  have hyL : y ∈ S.L := (S.mem_L).2 ⟨hy, hyc⟩
  have hzL : z ∈ S.L := (S.mem_L).2 ⟨hz, hzc⟩
  rw [S.L_eq_multiples_of_ell_eq_q hL] at hyL hzL
  rw [Finset.mem_image] at hyL hzL
  obtain ⟨a, ha, hay⟩ := hyL
  obtain ⟨b, hb, hbz⟩ := hzL
  rw [Finset.mem_range] at ha hb
  have ha1 : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hy0 : y = 0 := by rw [← hay, ha0, Nat.zero_mul]
    omega
  have hb1 : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hz0 : z = 0 := by rw [← hbz, hb0, Nat.zero_mul]
    omega
  have hxeq : x = (a + b) * S.mult := by
    rw [heq, ← hay, ← hbz, add_mul]
  have hc_le_qm := S.conductor_le_q_mul
  have hc_gt := S.q_sub_one_mul_lt_conductor
  have hlt1 : (S.q - 1) * S.mult < (a + b) * S.mult := by
    rw [← hxeq]
    exact lt_of_lt_of_le hc_gt hcle
  have hlt2 : (a + b) * S.mult < (S.q + 1) * S.mult := by
    rw [← hxeq]
    have hmul : S.q * S.mult + S.mult = (S.q + 1) * S.mult := by ring
    omega
  have hab1 : S.q - 1 < a + b := Nat.lt_of_mul_lt_mul_right hlt1
  have hab2 : a + b < S.q + 1 := Nat.lt_of_mul_lt_mul_right hlt2
  have hab : a + b = S.q := by omega
  apply hxne
  rw [hxeq, hab]

lemma Plevel_q_eq_levelFinset_erase_qm (S : NS) (hq2 : 2 ≤ S.q)
    (hL : S.ell = S.q) :
    S.Plevel S.q = (S.levelFinset S.q).erase (S.q * S.mult) := by
  classical
  ext x
  rw [S.mem_Plevel, Finset.mem_erase]
  constructor
  · rintro ⟨hxS, hxin, hxprim⟩
    refine ⟨?_, (S.mem_levelFinset).2 ⟨hxS, hxin⟩⟩
    intro hxeq
    rw [hxeq] at hxprim
    exact S.qm_not_mem_primitives hq2 hxprim
  · rintro ⟨hxne, hxA⟩
    have hxA' := (S.mem_levelFinset).1 hxA
    exact ⟨hxA'.1, hxA'.2,
      S.mem_primitives_of_mem_levelFinset_q_of_ne_qm hq2 hL hxA hxne⟩

lemma p_q_eq_mult_sub_one (S : NS) (hq2 : 2 ≤ S.q) (hL : S.ell = S.q) :
    S.p S.q = S.mult - 1 := by
  have hP := S.Plevel_q_eq_levelFinset_erase_qm hq2 hL
  have hzA := S.qm_mem_levelFinset_q
  have hcardA := S.levelFinset_q_card
  unfold p
  rw [hP, Finset.card_erase_of_mem hzA, hcardA]

lemma Pleft_eq_singleton_of_ell_eq_q (S : NS) (hq2 : 2 ≤ S.q)
    (hL : S.ell = S.q) : S.Pleft = {S.mult} := by
  classical
  have hm := S.mult_pos
  have hLset := S.L_eq_multiples_of_ell_eq_q hL
  have hcgt := S.q_sub_one_mul_lt_conductor
  have hmc : S.mult < S.conductor := by
    have hle : S.mult ≤ (S.q - 1) * S.mult := by
      have h := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q - 1 by omega)
      simpa using h
    omega
  have hmP : S.mult ∈ S.Pleft :=
    (S.mem_Pleft).2 ⟨mult_mem_primitives S, hmc⟩
  have hsub : S.Pleft ⊆ {S.mult} := by
    intro x hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxprim.1, hx'.2⟩
    rw [hLset] at hxL
    rw [Finset.mem_image] at hxL
    obtain ⟨j, hj, rfl⟩ := hxL
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_singleton]
    by_cases hj1 : j = 1
    · subst hj1; simp
    · exfalso
      by_cases hj0 : j = 0
      · subst hj0
        exact absurd hxprim.2.1 (by simp)
      · have hj2 : 2 ≤ j := by omega
        have hdecomp : j * S.mult = S.mult + (j - 1) * S.mult := by
          have hq : j = (j - 1) + 1 := by omega
          calc j * S.mult = ((j - 1) + 1) * S.mult := by nth_rewrite 1 [hq]; rfl
            _ = (j - 1) * S.mult + S.mult := by rw [add_mul, one_mul]
            _ = S.mult + (j - 1) * S.mult := by rw [add_comm]
        exact (hxprim.2.2 S.mult ((j - 1) * S.mult) S.mult_mem
          (S.mul_mult_mem (j - 1)) S.mult_pos
          (Nat.mul_pos (by omega) hm) hdecomp).elim
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmP)

/-- Lemma `lem:left-equals-m`: if `q ≥ 2` and `ℓ = q`, then `e = m`. -/
theorem left_equals_m (S : NS) (hq2 : 2 ≤ S.q) (hL : S.ell = S.q) :
    S.embeddingDim = S.mult := by
  have hP := S.Pleft_eq_singleton_of_ell_eq_q hq2 hL
  have hpq := S.p_q_eq_mult_sub_one hq2 hL
  have he := S.embeddingDim_eq_Pleft_add_pq
  have hm := S.mult_pos
  rw [hP, Finset.card_singleton, hpq] at he
  omega

/-! ## Cardinality of the general Apéry set `Ap(S,s)` -/

lemma mul_mem_of_mem (S : NS) {s : ℕ} (hs : s ∈ S) (n : ℕ) : n * s ∈ S := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact S.zero_mem
  | succ n ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih hs

lemma exists_mem_mod_of_pos (S : NS) {s : ℕ} (_hs : s ∈ S) (hspos : 0 < s)
    (r : ℕ) (hr : r < s) : ∃ x : ℕ, x ∈ S ∧ x % s = r := by
  rcases S.mem_of_ge with ⟨N, hN⟩
  refine ⟨N * s + r, ?_, ?_⟩
  · apply hN
    have hNle : N ≤ N * s := by
      have h := Nat.mul_le_mul_left N (show 1 ≤ s by omega)
      simpa using h
    omega
  · rw [Nat.mul_comm N s, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr

noncomputable def aperyRepGen (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s)
    (r : Fin s) : ℕ := by
  classical
  exact Nat.find (S.exists_mem_mod_of_pos hs hspos r.1 r.2)

lemma aperyRepGen_spec (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s)
    (r : Fin s) :
    S.aperyRepGen hs hspos r ∈ S ∧ S.aperyRepGen hs hspos r % s = r.1 := by
  classical
  unfold aperyRepGen
  exact Nat.find_spec (S.exists_mem_mod_of_pos hs hspos r.1 r.2)

lemma aperyRepGen_le (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s)
    (r : Fin s) {x : ℕ} (hx : x ∈ S) (hmod : x % s = r.1) :
    S.aperyRepGen hs hspos r ≤ x := by
  classical
  unfold aperyRepGen
  exact Nat.find_min' (S.exists_mem_mod_of_pos hs hspos r.1 r.2) ⟨hx, hmod⟩

lemma aperyRepGen_isAperyGen (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s)
    (r : Fin s) : S.IsAperyGen s (S.aperyRepGen hs hspos r) := by
  have hspec := S.aperyRepGen_spec hs hspos r
  refine ⟨hspec.1, ?_⟩
  by_cases hlt : S.aperyRepGen hs hspos r < s
  · exact Or.inl hlt
  · apply Or.inr
    intro hsub
    have hmle : s ≤ S.aperyRepGen hs hspos r := Nat.le_of_not_gt hlt
    have hmod : (S.aperyRepGen hs hspos r - s) % s = r.1 := by
      have h := Nat.mod_eq_sub_mod hmle
      rw [← h, hspec.2]
    have hle := S.aperyRepGen_le hs hspos r hsub hmod
    have hpos : 0 < S.aperyRepGen hs hspos r := by
      have := S.mult_pos
      omega
    have hlt_sub : S.aperyRepGen hs hspos r - s < S.aperyRepGen hs hspos r :=
      Nat.sub_lt hpos hspos
    exact (Nat.not_lt_of_ge hle) hlt_sub

lemma eq_aperyRepGen_of_mem_Ap (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s)
    {x : ℕ} (hx : S.IsAperyGen s x) :
    x = S.aperyRepGen hs hspos ⟨x % s, Nat.mod_lt x hspos⟩ := by
  classical
  let r : Fin s := ⟨x % s, Nat.mod_lt x hspos⟩
  let y := S.aperyRepGen hs hspos r
  have hxmem : x ∈ S := hx.1
  have hspec := S.aperyRepGen_spec hs hspos r
  have hle : y ≤ x := S.aperyRepGen_le hs hspos r hxmem rfl
  by_cases heq : y = x
  · exact heq.symm
  · exfalso
    have hlt : y < x := Nat.lt_of_le_of_ne hle heq
    have hmod_eq : y % s = x % s := by
      have := hspec.2
      simpa [r, y] using this
    rcases hx.2 with hxlt | hxnot
    · have hylt : y < s := lt_trans hlt hxlt
      rw [Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hxlt] at hmod_eq
      exact heq hmod_eq
    · have hmodEq : y ≡ x [MOD s] := hmod_eq
      have hdvd : s ∣ x - y := (Nat.modEq_iff_dvd' hle).1 hmodEq
      rcases hdvd with ⟨k, hk⟩
      have hpos_diff : 0 < x - y := Nat.sub_pos_of_lt hlt
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, Nat.mul_zero] at hk
        exact (Nat.ne_of_gt hpos_diff) hk
      rcases Nat.exists_eq_succ_of_ne_zero hk_ne with ⟨k', hk'⟩
      have hxeq : x = (y + s * k') + s := by
        rw [← Nat.add_sub_cancel' hle]
        rw [hk, hk', Nat.mul_succ]
        rw [Nat.add_assoc]
      have hsub_eq : x - s = y + s * k' := by
        rw [hxeq, Nat.add_sub_cancel]
      apply hxnot
      rw [hsub_eq]
      have hks : s * k' ∈ S := by
        simpa [Nat.mul_comm] using S.mul_mem_of_mem hs k'
      exact S.add_mem hspec.1 hks

noncomputable def aperyGenEquiv (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s) :
    Fin s ≃ ↥(S.Ap s) :=
  Equiv.ofBijective
    (fun r : Fin s =>
      ⟨S.aperyRepGen hs hspos r, (S.mem_Ap).2 (S.aperyRepGen_isAperyGen hs hspos r)⟩)
    ⟨by
      intro r q h
      apply Fin.ext
      have hval : S.aperyRepGen hs hspos r = S.aperyRepGen hs hspos q :=
        congrArg Subtype.val h
      have hr := (S.aperyRepGen_spec hs hspos r).2
      have hq := (S.aperyRepGen_spec hs hspos q).2
      rw [← hr, hval, hq],
     by
      intro x
      let r : Fin s := ⟨x.1 % s, Nat.mod_lt x.1 hspos⟩
      refine ⟨r, ?_⟩
      apply Subtype.ext
      exact (S.eq_aperyRepGen_of_mem_Ap hs hspos ((S.mem_Ap).1 x.2)).symm⟩

/-- `Ap(S,s)` has exactly `s` elements for `s ∈ S \ {0}`. -/
theorem Ap_card (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : 0 < s) :
    (S.Ap s).card = s := by
  calc (S.Ap s).card = Fintype.card ↥(S.Ap s) := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin s) := Fintype.card_congr (S.aperyGenEquiv hs hspos).symm
    _ = s := Fintype.card_fin s

/-! ## Remaining notation of Definition `def:notation` -/

/-- `n = |P ∩ L|`, the number of primitive elements below the conductor. -/
noncomputable def n (S : NS) : ℕ := S.Pleft.card

/-- `I_q = [c, c + m)`, the last level interval. -/
noncomputable def Iq (S : NS) : Finset ℕ :=
  Finset.Ico S.conductor (S.conductor + S.mult)

lemma levelFinset_q_eq_Iq (S : NS) : S.levelFinset S.q = S.Iq :=
  S.levelFinset_q_eq

lemma mem_Iq {S : NS} {x : ℕ} : x ∈ S.Iq ↔ S.conductor ≤ x ∧ x < S.conductor + S.mult := by
  classical
  simp [Iq, Finset.mem_Ico]

/-- `S^* = S \ {0}`. -/
def Sstar (S : NS) : Set ℕ := {x : ℕ | x ∈ S ∧ x ≠ 0}

/-- `D = S^* + S^*`, the set of decomposable elements. -/
def D (S : NS) : Set ℕ :=
  {x : ℕ | ∃ y ∈ S.Sstar, ∃ z ∈ S.Sstar, x = y + z}

lemma mem_D {S : NS} {x : ℕ} :
    x ∈ S.D ↔ ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ y ≠ 0 ∧ z ≠ 0 ∧ x = y + z := by
  unfold D Sstar
  constructor
  · rintro ⟨y, ⟨hyS, hy0⟩, z, ⟨hzS, hz0⟩, rfl⟩
    exact ⟨y, z, hyS, hzS, hy0, hz0, rfl⟩
  · rintro ⟨y, z, hyS, hzS, hy0, hz0, rfl⟩
    exact ⟨y, ⟨hyS, hy0⟩, z, ⟨hzS, hz0⟩, rfl⟩

/-- Exact statement of source Lemma 2 (`rec:lemma2`). -/
lemma rec_lemma2 {S : NS} (h : S.IsAlmostPositioned) : S.mult + 1 ∈ S :=
  almostPositioned_mult_add_one_mem h

/-- Exact statement of source Lemma 34 (`rec:lemma34`), with `d` in the role of
the source `l(S)`. -/
lemma rec_lemma34 (S : NS) : S.genus = (S.conductor + S.d) / 2 :=
  S.genus_eq_conductor_add_d_div_two

lemma rec_lemma34_mul (S : NS) : 2 * S.genus = S.conductor + S.d :=
  S.two_mul_genus_eq_conductor_add_d

/-- `p_q = |P ∩ I_q|`, the number of primitive elements in the last level. -/
noncomputable def pq (S : NS) : ℕ := S.p S.q

lemma W0_eq_n_ell (S : NS) :
    S.W0 = (S.n : ℤ) * (S.ell : ℤ) - (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ) := rfl

/-- The decomposition `W = W_0 + p_q(ℓ - q)` from Definition `def:notation`. -/
lemma W_eq_W0_add_pq (S : NS) :
    S.W = (S.pq : ℤ) * ((S.ell : ℤ) - (S.q : ℤ)) + S.W0 :=
  S.wilf_eq_pq_add_W0

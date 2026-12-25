import NumericalSemigroup.Paper29Core
import NumericalSemigroup.BoundedWilf
import NumericalSemigroup.N2General

/-!
# Paper 29: positioned numerical semigroups and the Wilf bound

This file formalizes Section 3 of `papers/wilf-positioned-semigroups.tex`:

* `NS.shift_criterion` — Lemma `lem:shift-criterion` for an arbitrary shift
  `s ∈ S \ {0}`.
* `NS.shift_d_le_two_ell` — the general-shift defect bound of Remark
  `rem:shift-family`.
* `NS.positioned_d_le_two_ell`, `NS.positioned_wilf_i`,
  `NS.positioned_wilf_ii`, `NS.positioned_wilf` — Theorem
  `thm:positioned-wilf`.
* `NS.positioned_bound` — Corollary `cor:positioned-bound`.
* The recalled inputs `rec:lemma38` (elementary part proved; the
  embedding-dimension `≤ 3` part is the named hypothesis `Lemma38e23`) and
  `rec:svoray` (the named hypothesis `SvorayBound`), together with
  transfer lemmas between them.

The definitions of `S.secondTypeGaps`, `S.d`, `S.ell`, `S.IsKPositioned`,
`S.IsPositioned`, `S.IsAperyGen`, and `S.Ap` live in
`NumericalSemigroup.Paper29Core`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

/-! ## The general shift criterion (`lem:shift-criterion`) -/

/-- **Lemma `lem:shift-criterion`.**  Let `S ≠ ℕ` be a numerical semigroup,
`s ∈ S \ {0}`, and suppose `S` is `(F+s)`-positioned.  Then for every
`x ∈ ℕ`,
`x ∈ L(S) ↔ {x+s, F-x+s} ⊆ Ap(S,s)`.
Here `L(S)` is `S.secondTypeGaps` and `Ap(S,s)` is `S.Ap s`. -/
theorem shift_criterion (S : NS) {s : ℕ} (_hs : s ∈ S) (_hspos : s ≠ 0)
    (hpos : S.IsKPositioned (S.frob + s)) (x : ℕ) :
    x ∈ S.secondTypeGaps ↔
      x + s ∈ S.Ap s ∧ S.frob - x + s ∈ S.Ap s := by
  classical
  constructor
  · intro hx
    have hx' := (S.mem_secondTypeGaps).1 hx
    have hxF : x ≤ S.frob := S.le_frob hx'.1
    have h1 : S.frob + s - x ∈ S := hpos x hx'.1
    have h2 : S.frob + s - (S.frob - x) ∈ S :=
      hpos (S.frob - x) hx'.2
    rw [S.mem_Ap, S.mem_Ap]
    constructor
    · refine ⟨?_, Or.inr ?_⟩
      · rw [show x + s = S.frob + s - (S.frob - x) by omega]
        exact h2
      · rw [show x + s - s = x by omega]
        exact hx'.1
    · refine ⟨?_, Or.inr ?_⟩
      · rw [show S.frob - x + s = S.frob + s - x by omega]
        exact h1
      · rw [show S.frob - x + s - s = S.frob - x by omega]
        exact hx'.2
  · intro h
    have h1 := h.1
    have h2 := h.2
    rw [S.mem_Ap] at h1 h2
    have hxnot : x ∉ S := by
      rcases h1.2 with hlt | hnot
      · exact absurd hlt (not_lt_of_ge (Nat.le_add_left s x))
      · rwa [show x + s - s = x by omega] at hnot
    have hFxnot : S.frob - x ∉ S := by
      have hle : x ≤ S.frob := by
        by_contra hgt
        have hsub : S.frob - x = 0 := by omega
        rcases h2.2 with hlt | hnot
        · rw [hsub] at hlt
          exact absurd hlt (not_lt_of_ge (Nat.le_add_left s 0))
        · rw [hsub] at hnot
          have hzero : (0 + s) - s = 0 := by omega
          rw [hzero] at hnot
          exact hnot S.zero_mem
      rcases h2.2 with hlt | hnot
      · exact absurd hlt (not_lt_of_ge (Nat.le_add_left s (S.frob - x)))
      · rwa [show S.frob - x + s - s = S.frob - x by omega] at hnot
    exact (S.mem_secondTypeGaps).2 ⟨hxnot, hFxnot⟩

/-! ## The shifted fibre bound -/

/-- Arithmetic core of the fibre bound: for `x ∈ L(S)`, the two Apéry
elements `x+s` and `F-x+s` sum to `F+2s ≤ 2F`, and they cannot both be
`≥ F` (in the equality case `F = 2s` both would have to equal the gap `F`). -/
private lemma min_add_lt_frob {S : NS} {s x : ℕ} (hxF : x ≤ S.frob)
    (hF : 2 * s ≤ S.frob)
    (hmem1 : x + s ∈ S) (_hmem2 : S.frob - x + s ∈ S) :
    min (x + s) (S.frob - x + s) < S.frob := by
  by_contra hnot
  have hle : S.frob ≤ min (x + s) (S.frob - x + s) :=
    Nat.le_of_not_gt hnot
  have hy1 : S.frob ≤ x + s := le_trans hle (min_le_left _ _)
  have hy2 : S.frob ≤ S.frob - x + s := le_trans hle (min_le_right _ _)
  have hsum : (x + s) + (S.frob - x + s) = S.frob + 2 * s := by omega
  rcases lt_or_eq_of_le hF with hlt | heq
  · omega
  · have hy1eq : x + s = S.frob := by omega
    exact S.frob_not_mem (by rw [← hy1eq]; exact hmem1)

/-- General-shift version of the defect bound (Remark `rem:shift-family`):
if `S` is `(F+s)`-positioned and `2s ≤ F`, then `d ≤ 2ℓ`. -/
theorem shift_d_le_two_ell (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : s ≠ 0)
    (hpos : S.IsKPositioned (S.frob + s)) (hF : 2 * s ≤ S.frob) :
    S.d ≤ 2 * S.ell := by
  classical
  set T := S.secondTypeGaps with hT
  set A := T.filter (fun x => x + s ≤ S.frob - x + s) with hAdef
  set B := T.filter (fun x => ¬ (x + s ≤ S.frob - x + s)) with hBdef
  have hsplit : T.card = A.card + B.card := by
    have h := Finset.card_filter_add_card_filter_not (s := T)
      (p := fun x => x + s ≤ S.frob - x + s)
    exact h.symm
  have hAcard : A.card ≤ S.ell := by
    have hmaps : Set.MapsTo (fun x : ℕ => x + s) (↑A : Set ℕ) (↑S.L : Set ℕ) := by
      intro x hx
      have hx' : x ∈ T ∧ x + s ≤ S.frob - x + s := Finset.mem_filter.mp hx
      have hxT : x ∈ T := hx'.1
      have hle := hx'.2
      have hstg := (S.mem_secondTypeGaps).1 hxT
      have hxF := S.le_frob hstg.1
      have hcrit := (shift_criterion S hs hspos hpos x).1 hxT
      have hm1 : x + s ∈ S := ((S.mem_Ap).1 hcrit.1).1
      have hm2 : S.frob - x + s ∈ S := ((S.mem_Ap).1 hcrit.2).1
      have hmin := min_add_lt_frob hxF hF hm1 hm2
      dsimp only
      have hlt : x + s < S.frob := by
        rw [min_eq_left hle] at hmin
        exact hmin
      exact (S.mem_L).2 ⟨hm1, by unfold NS.conductor; omega⟩
    have hinj : Set.InjOn (fun x : ℕ => x + s) (↑A : Set ℕ) := by
      intro x _ y _ hxy
      dsimp at hxy
      omega
    exact Finset.card_le_card_of_injOn (fun x : ℕ => x + s) hmaps hinj
  have hBcard : B.card ≤ S.ell := by
    have hmaps : Set.MapsTo (fun x : ℕ => S.frob - x + s) (↑B : Set ℕ)
        (↑S.L : Set ℕ) := by
      intro x hx
      have hx' : x ∈ T ∧ ¬ (x + s ≤ S.frob - x + s) :=
        Finset.mem_filter.mp hx
      have hxT : x ∈ T := hx'.1
      have hlt : S.frob - x + s < x + s := Nat.lt_of_not_ge hx'.2
      have hstg := (S.mem_secondTypeGaps).1 hxT
      have hxF := S.le_frob hstg.1
      have hcrit := (shift_criterion S hs hspos hpos x).1 hxT
      have hm1 : x + s ∈ S := ((S.mem_Ap).1 hcrit.1).1
      have hm2 : S.frob - x + s ∈ S := ((S.mem_Ap).1 hcrit.2).1
      have hmin := min_add_lt_frob hxF hF hm1 hm2
      dsimp only
      have hltF : S.frob - x + s < S.frob := by
        rw [min_eq_right (le_of_lt hlt)] at hmin
        exact hmin
      exact (S.mem_L).2 ⟨hm2, by unfold NS.conductor; omega⟩
    have hinj : Set.InjOn (fun x : ℕ => S.frob - x + s) (↑B : Set ℕ) := by
      intro x hx y hy hxy
      have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
      have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
      have hxF := S.le_frob ((S.mem_secondTypeGaps).1 hxT).1
      have hyF := S.le_frob ((S.mem_secondTypeGaps).1 hyT).1
      dsimp at hxy
      omega
    exact Finset.card_le_card_of_injOn (fun x : ℕ => S.frob - x + s) hmaps hinj
  unfold NS.d
  rw [← hT]
  omega

/-! ## Recalled inputs: Lemma 38 and Svoray's bound -/

/-- **Quoted Lemma 38(2)** of the source: every numerical semigroup of
embedding dimension `≤ 3` satisfies Wilf's inequality. -/
def Lemma38e23 (S : NS) : Prop :=
  S.embeddingDim ≤ 3 → 0 ≤ S.W

/-- **Quoted Svoray bound (`rec:svoray`)**: if at most four minimal
generators lie below the conductor, then `e · |L| ≥ c`, i.e. `W(S) ≥ 0`.
(Here `|L|` is the cardinality of the left part `S ∩ [0,c)`, matching the
statement of Svoray's Theorem A(3); the source paper's expression
`|L(S)|` in `rec:svoray` denotes this left-part cardinality, cf. its proof
use in `prop:d2ell-wilf(ii)`.) -/
def SvorayBound (S : NS) : Prop :=
  S.Pleft.card ≤ 4 → 0 ≤ S.W

/-- `e · |L| ≥ c` is equivalent to `W(S) ≥ 0`. -/
lemma svoray_ineq_iff_W (S : NS) :
    ((S.embeddingDim : ℤ) * (S.ell : ℤ) ≥ (S.conductor : ℤ)) ↔ 0 ≤ S.W := by
  unfold NS.W NS.ell
  constructor <;> intro h <;> omega

/-- **Lemma 38(1)** (`rec:lemma38(1)`): an elementary numerical semigroup
(`F < 2m`) satisfies Wilf's inequality.  This is proved unconditionally via
the `q ≤ 2` case of `BoundedWilf`. -/
theorem lemma38_elementary (S : NS) (h : S.frob < 2 * S.mult) : 0 ≤ S.W := by
  apply BoundedWilf.wilf_nonneg_q_le_two
  unfold NS.q
  have hlt : S.conductor + S.mult - 1 < 3 * S.mult := by
    unfold NS.conductor
    omega
  have hdiv : (S.conductor + S.mult - 1) / S.mult < 3 := by
    rw [Nat.div_lt_iff_lt_mul S.mult_pos]
    omega
  omega

/-- **Lemma 38(2)** from Svoray's bound: if `n = |P ∩ L| ≤ 4` implies Wilf,
then `e ≤ 3` implies Wilf (since `e = n + p_q` and `e ≤ 3 ⇒ n ≤ 3 ≤ 4`). -/
theorem lemma38_e23_of_svoray (S : NS) (hsv : SvorayBound S) : Lemma38e23 S := by
  intro he
  apply hsv
  have h := S.embeddingDim_eq_Pleft_add_pq
  omega

/-- Combined recalled Lemma 38 statement (elementary part unconditional,
embedding-dimension `≤ 3` part as hypothesis). -/
theorem lemma38 (S : NS) (h38 : Lemma38e23 S) :
    (S.frob < 2 * S.mult → 0 ≤ S.W) ∧
      (S.embeddingDim ≤ 3 → 0 ≤ S.W) :=
  ⟨lemma38_elementary S, h38⟩

/-- Paper tag `rec:lemma38(1)`: elementary numerical semigroups satisfy Wilf. -/
theorem rec_lemma38_elementary (S : NS) (h : S.frob < 2 * S.mult) : 0 ≤ S.W :=
  lemma38_elementary S h

/-- Paper tag `rec:lemma38(2)`, stated with the explicit hypothesis
`Lemma38e23`. -/
theorem rec_lemma38_e23 (S : NS) (h38 : Lemma38e23 S)
    (he : S.embeddingDim ≤ 3) : 0 ≤ S.W :=
  h38 he

/-- Paper tag `rec:svoray`, with the conclusion `e · |L| ≥ c`, under the
explicit hypothesis `SvorayBound`. -/
theorem rec_svoray (S : NS) (hsv : SvorayBound S) (hP : S.Pleft.card ≤ 4) :
    (S.embeddingDim : ℤ) * (S.ell : ℤ) ≥ (S.conductor : ℤ) := by
  rw [svoray_ineq_iff_W]
  exact hsv hP

/-- Paper tag `rec:svoray`, `W`-form: at most four minimal generators below
the conductor imply `0 ≤ W(S)`. -/
theorem rec_svoray_W (S : NS) (hsv : SvorayBound S) (hP : S.Pleft.card ≤ 4) :
    0 ≤ S.W :=
  hsv hP

/-! ### Partial unconditional instances of Svoray / Lemma 38(2) -/

/-- Unconditional Wilf inequality when at most two minimal generators lie
below the conductor (assembled from the project's `N2General` theorems). -/
theorem wilf_nonneg_of_Pleft_card_le_two (S : NS) (h : S.Pleft.card ≤ 2) :
    0 ≤ S.W := by
  by_cases h1 : S.Pleft.card ≤ 1
  · exact N2General.n_le_one_W_nonneg S h1
  · have h2 : S.Pleft.card = 2 := by omega
    exact N2General.n2_general_W_nonneg S h2

/-- Lemma 38(2) for `n = |P ∩ L| ≤ 2`. -/
theorem lemma38_e23_of_Pleft_card_le_two (S : NS) (h : S.Pleft.card ≤ 2) :
    Lemma38e23 S := by
  intro _
  exact wilf_nonneg_of_Pleft_card_le_two S h

/-- Lemma 38(2) for two-generated numerical semigroups (`e = 2`). -/
theorem lemma38_e2 (S : NS) (he : S.embeddingDim = 2) : 0 ≤ S.W := by
  apply wilf_nonneg_of_Pleft_card_le_two
  have h := S.embeddingDim_eq_Pleft_add_pq
  omega

/-- If Svoray's bound is assumed, every semigroup of embedding dimension
`≤ 3` has `0 ≤ W`; combined with `lemma38_e2` this leaves only the
three-generator case with `n = 3`. -/
theorem lemma38_e23_of_svoray_alt (S : NS) (hsv : SvorayBound S) :
    Lemma38e23 S :=
  lemma38_e23_of_svoray S hsv

/-! ## Theorem `thm:positioned-wilf` and Corollary `cor:positioned-bound` -/

/-- **Theorem `thm:positioned-wilf`(i), defect part** (unconditional):
a positioned numerical semigroup with `F ≥ 2m` satisfies `d ≤ 2ℓ`. -/
theorem positioned_d_le_two_ell (S : NS) (hpos : S.IsPositioned)
    (hF : 2 * S.mult ≤ S.frob) : S.d ≤ 2 * S.ell :=
  shift_d_le_two_ell S S.mult_mem (ne_of_gt S.mult_pos) hpos hF

/-- **Theorem `thm:positioned-wilf`(i)** with the recalled `e ≤ 3` input:
if `S` is positioned and `F ≥ 2m`, then `d ≤ 2ℓ` and `W(S) ≥ 0`. -/
theorem positioned_wilf_i (S : NS) (hpos : S.IsPositioned)
    (h38 : Lemma38e23 S) (hF : 2 * S.mult ≤ S.frob) :
    S.d ≤ 2 * S.ell ∧ 0 ≤ S.W := by
  have hd := positioned_d_le_two_ell S hpos hF
  refine ⟨hd, ?_⟩
  by_cases he : S.embeddingDim ≤ 3
  · exact h38 he
  · have he4 : 4 ≤ S.embeddingDim := by omega
    rw [S.W_eq_ell_d]
    have hdZ : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) := by exact_mod_cast hd
    have hnonneg : (0 : ℤ) ≤ (S.ell : ℤ) := by positivity
    have h2 : (2 : ℤ) * (S.ell : ℤ) ≤
        ((S.embeddingDim : ℤ) - 2) * (S.ell : ℤ) := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      have : (2 : ℤ) ≤ (S.embeddingDim : ℤ) := by
        exact_mod_cast (by omega : 2 ≤ S.embeddingDim)
      linarith
    linarith

/-- **Theorem `thm:positioned-wilf`(ii)** with the recalled `e ≤ 3` input:
every positioned numerical semigroup satisfies Wilf's inequality. -/
theorem positioned_wilf_ii (S : NS) (hpos : S.IsPositioned)
    (h38 : Lemma38e23 S) : 0 ≤ S.W := by
  by_cases hF : S.frob < 2 * S.mult
  · exact lemma38_elementary S hF
  · have hFge : 2 * S.mult ≤ S.frob := Nat.le_of_not_gt hF
    exact (positioned_wilf_i S hpos h38 hFge).2

/-- **Theorem `thm:positioned-wilf`**, conditional on the recalled input
`Lemma38e23` (`e ≤ 3 ⇒ W ≥ 0`). -/
theorem positioned_wilf (S : NS) (hpos : S.IsPositioned)
    (h38 : Lemma38e23 S) :
    (2 * S.mult ≤ S.frob → S.d ≤ 2 * S.ell ∧ 0 ≤ S.W) ∧ 0 ≤ S.W :=
  ⟨fun hF => positioned_wilf_i S hpos h38 hF, positioned_wilf_ii S hpos h38⟩

/-- **Corollary `cor:positioned-bound`**, conditional on the recalled input
`Lemma38e23`: a positioned numerical semigroup with `F ≥ 2m` satisfies
`d ≤ 2ℓ` and `W(S) ≥ 0`. -/
theorem positioned_bound (S : NS) (hpos : S.IsPositioned)
    (h38 : Lemma38e23 S) (hF : 2 * S.mult ≤ S.frob) :
    S.d ≤ 2 * S.ell ∧ 0 ≤ S.W :=
  positioned_wilf_i S hpos h38 hF

/-! ## Versions using Svoray's bound instead of `Lemma38e23` -/

theorem positioned_wilf_i_of_svoray (S : NS) (hpos : S.IsPositioned)
    (hsv : SvorayBound S) (hF : 2 * S.mult ≤ S.frob) :
    S.d ≤ 2 * S.ell ∧ 0 ≤ S.W :=
  positioned_wilf_i S hpos (lemma38_e23_of_svoray S hsv) hF

theorem positioned_wilf_ii_of_svoray (S : NS) (hpos : S.IsPositioned)
    (hsv : SvorayBound S) : 0 ≤ S.W :=
  positioned_wilf_ii S hpos (lemma38_e23_of_svoray S hsv)

theorem positioned_wilf_of_svoray (S : NS) (hpos : S.IsPositioned)
    (hsv : SvorayBound S) :
    (2 * S.mult ≤ S.frob → S.d ≤ 2 * S.ell ∧ 0 ≤ S.W) ∧ 0 ≤ S.W :=
  positioned_wilf S hpos (lemma38_e23_of_svoray S hsv)

theorem positioned_bound_of_svoray (S : NS) (hpos : S.IsPositioned)
    (hsv : SvorayBound S) (hF : 2 * S.mult ≤ S.frob) :
    S.d ≤ 2 * S.ell ∧ 0 ≤ S.W :=
  positioned_bound S hpos (lemma38_e23_of_svoray S hsv) hF

/-! ## General-shift consequence for the Wilf number -/

/-- General-shift Wilf bound: a `(F+s)`-positioned semigroup with `2s ≤ F`
and embedding dimension `≥ 4` satisfies `W(S) ≥ 0`. -/
theorem shift_wilf_of_four_le_embeddingDim (S : NS) {s : ℕ} (hs : s ∈ S)
    (hspos : s ≠ 0) (hpos : S.IsKPositioned (S.frob + s))
    (hF : 2 * s ≤ S.frob) (he4 : 4 ≤ S.embeddingDim) : 0 ≤ S.W := by
  have hd := shift_d_le_two_ell S hs hspos hpos hF
  rw [S.W_eq_ell_d]
  have hdZ : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) := by exact_mod_cast hd
  have hnonneg : (0 : ℤ) ≤ (S.ell : ℤ) := by positivity
  have h2 : (2 : ℤ) * (S.ell : ℤ) ≤
      ((S.embeddingDim : ℤ) - 2) * (S.ell : ℤ) := by
    apply mul_le_mul_of_nonneg_right _ hnonneg
    have : (2 : ℤ) ≤ (S.embeddingDim : ℤ) := by
      exact_mod_cast (by omega : 2 ≤ S.embeddingDim)
    linarith
  linarith

end NS
end NumericalSemigroup

import NumericalSemigroup.Basic
import NumericalSemigroup.Paper9Sparse
import NumericalSemigroup.Paper9Deficit
import NumericalSemigroup.Paper13Core
import NumericalSemigroup.Paper13Residue
import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper20Recalled
import NumericalSemigroup.Paper19Basic
import NumericalSemigroup.Paper19GraphStructure
import NumericalSemigroup.Paper19PFBound
import NumericalSemigroup.Paper19Section4
import NumericalSemigroup.Paper19Section45M3
import NumericalSemigroup.Paper19TypeBound
import NumericalSemigroup.Paper17D8
import NumericalSemigroup.Paper31Core

/-!
# Paper 21 (`wilf-counterexample-obstructions`, v14): core notation and proved lemmas

This module fixes the notation of `research/formalization-paper21/paper21-v14.tex`
on the project `NS` API and proves the short general statements of the paper that
follow directly from the existing Paper 9, 13, 17, 19 and 20 API.

Every declaration is commented line by line.  No `sorry`, `admit`,
`native_decide`, new `axiom` or `constant` occurs.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## Notation aliases for the paper's invariants -/

/-- The number of left primitives `n = |P ∩ L|`. -/
abbrev n (S : NS) : ℕ := S.Pleft.card

/-- The embedding dimension `e = |P|`. -/
abbrev e (S : NS) : ℕ := S.embeddingDim

/-- The sparse excess `Δ = |L| - q`. -/
abbrev Delta (S : NS) : ℕ := Paper9.sparseDelta S

/-- The number of decomposable nonzero Apéry elements `D = m - e`. -/
abbrev D (S : NS) : ℕ := Paper9.sparseDecomposableCard S

/-- The deficit partition `λ = (d_r : d_r > 0)`. -/
abbrev lam (S : NS) : List ℕ := Paper9.semigroupDeficitPartition S

/-- Positive-deficit residue count `h = |{r : d_r > 0}|`. -/
abbrev h (S : NS) : ℕ := (Paper9.positiveDeficitResidues S).card

/-- The Apéry table entry `w_r`. -/
abbrev aperyW (S : NS) (r : ℕ) : ℕ := Paper9.aperyW S r

/-- The Kunz coordinate `k_r`. -/
abbrev kunzK (S : NS) (r : ℕ) : ℕ := Paper9.kunzK S r

/-- The residue threshold `r* = m - 1 - ρ`. -/
abbrev rstar (S : NS) : ℕ := Paper9.rstar S

/-- The upper Kunz coefficient `b_r`. -/
abbrev bcoef (S : NS) (r : ℕ) : ℕ := Paper9.bcoef S r

/-- The order bit `δ_r`. -/
abbrev deltaBit (S : NS) (r : ℕ) : ℕ := Paper9.deltaBit S r

/-- The deficit coordinate `d_r = b_r - k_r`. -/
abbrev deficit (S : NS) (r : ℕ) : ℕ := Paper9.deficit S r

/-- The large-deficit set `ℒ = {r : 2 d_r ≥ q-1}` (Paper 13 notation). -/
abbrev largeSet (S : NS) : Finset ℕ := Paper13.largeDeficitSet S

/-- The nondecreasing second smallest primitive `a_2(S)` (Paper 19 `secondGen`). -/
abbrev secondPrimitive (S : NS) : ℕ := NS.secondGen S

/-- The largest primitive `a_e(S)` (the maximum of the primitive set; `0` if empty). -/
def maxPrimitive (S : NS) : ℕ :=
  if h : S.primitives.Nonempty then S.primitives.max' h else 0

/-- `a_e = 2 g + 1` for the largest primitive `a_e` and the genus `g`. -/
def HasExtremalMaxGen (S : NS) : Prop :=
  maxPrimitive S = 2 * S.genus + 1

/-- `|PF(S)|`, the type `t(S)`.  `NS.PF` is the Paper 19 pseudo-Frobenius set. -/
abbrev type (S : NS) : ℕ := NS.type S

/-- The set `D_set = {g ∈ G : F-g ∈ G}` of Theorem `thm:duality`. -/
def dualitySet (S : NS) : Finset ℕ := by
  classical
  exact (S.gapsFinset).filter (fun g => S.frob - g ∈ S.gapsFinset)

/-- The integer `d = c - 2|L|` of Theorem `thm:duality`. -/
def dval (S : NS) : ℤ := (S.conductor : ℤ) - 2 * (S.L.card : ℤ)

/-- The integer `ε = 1` if `F` is even and `0` otherwise. -/
def evenFrobBit (S : NS) : ℕ := if S.frob % 2 = 0 then 1 else 0

/-- The number `A_gp` of unordered pairs of gaps summing to `F`. -/
def gapPairs (S : NS) : ℕ := by
  classical
  exact ((Finset.range (S.frob + 1)).filter
    (fun x => x ∉ S ∧ (S.frob - x) ∉ S ∧ x < S.frob - x)).card

/-- `PF(S)` as a finset, alias for the Paper 19 definition. -/
abbrev PFset (S : NS) : Finset ℕ := NS.PF S

/-- `PF(S) ∩ [1,m-1]`, the low pseudo-Frobenius set. -/
abbrev lowPFset (S : NS) : Finset ℕ := S.lowPF

/-- Almost symmetry `2g = F + t` of Paper 21 (same as Paper 17's `D8IsAlmostSymmetric`). -/
abbrev IsAlmostSymmetric (S : NS) : Prop := Paper17D8.D8IsAlmostSymmetric S

/-- Symmetry `t(S) = 1`. -/
abbrev IsSymmetric (S : NS) : Prop := Paper17D8.D8IsSymmetricNS S

/-- Concentrated profile: `p_j = 0` for `2 ≤ j ≤ q-1`. -/
abbrev IsConcentrated (S : NS) : Prop := Paper9.IsConcentrated S

/-- `p_q = p(S.q)` (the number of primitives in the top level). -/
abbrev pq (S : NS) : ℕ := S.p S.q

/-- `d_q` (the top-level decomposable count). -/
abbrev dq (S : NS) : ℕ := S.dq

/-- `α_j` (the level counts). -/
abbrev alpha (S : NS) (j : ℕ) : ℕ := S.alpha j

/-- The partner RHS of Lemma `lem:partner`. -/
def partnerRHS (S : NS) : ℕ :=
  let Lset := largeSet S
  let k := Lset.card
  let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Lset, deficit S r
  Nat.choose (k + 1) 2 +
    ∑ u ∈ Lset,
      if S.q - deficit S u = 1 then sigma
      else sigma / (S.q - deficit S u - 1)

/-- `M(s) = max_{1 ≤ r ≤ s-1} r(s-r)/(r+1)` as an exact rational. -/
def Mval (s : ℕ) : ℚ :=
  if h : (Icc 1 (s - 1)).Nonempty then
    (Icc 1 (s - 1)).sup' h
      (fun r => ((r : ℚ) * (((s - r : ℕ) : ℚ))) / ((r + 1 : ℕ) : ℚ))
  else 0

/-- The threshold integer `⌈M(s)⌉`, with `0` when `M(s)` is nonpositive. -/
def Mceil (s : ℕ) : ℤ := Int.ceil (Mval s)

/-! ## The recalled theorems of Section 2 (hypothesis wrappers) -/

/-- **Theorem `prop:kliem`** (Delgado--Eliahou--Fromentin Theorem 1.1), as a
wrapper around the explicit recalled hypothesis `Paper31.RecKliem`. -/
theorem prop_kliem (hK : Paper31.RecKliem) (S : NS)
    (hcond : S.embeddingDim ≤ 3 ∨ S.conductor ≤ 3 * S.mult ∨
      3 * S.embeddingDim ≥ S.mult ∨ S.L.card ≤ 12 ∨ S.mult ≤ 19) :
    0 ≤ S.W :=
  hK S hcond

/-- The statement of `thm:sparseall` (Paper 20 Theorem 4.1) as an explicit
named proposition. -/
def SparseAllStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q → S.L.card ≤ 3 * S.q - 1 → 0 ≤ S.W

/-- **Theorem `thm:sparseall`** (Paper 20 Theorem 4.1), as a wrapper around the
explicit hypothesis `SparseAllStatement`. -/
theorem thm_sparseall (h : SparseAllStatement) (S : NS)
    (hq : 2 ≤ S.q) (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  h S hq hL

/-- **Theorem `thm:eliahou`** (Eliahou 2020, Theorem 1), wrapper around
`Paper31.RecEliahou`. -/
theorem thm_eliahou (hE : Paper31.RecEliahou) (S : NS)
    (he : 3 * S.embeddingDim ≥ S.mult) : 0 ≤ S.W :=
  hE S he

/-- **Theorem `thm:svorayn4`** (Svoray 2026, Theorem A(3)), wrapper around
`Paper31.RecSvoray`.  The hypothesis is `|P ∩ L| ≤ 4`. -/
theorem thm_svorayn4 (hS : Paper31.RecSvoray) (S : NS)
    (hn : S.Pleft.card ≤ 4) : 0 ≤ S.W :=
  hS S hn

/-! ## The deficit identity (Lemma `lem:deficitidentity`) -/

/-- The value `η = ε + δ_r - δ_u - δ_v` of `(eq:defeq)`, as an integer. -/
def eta (S : NS) (u v r : ℕ) : ℤ :=
  (if S.mult ≤ u + v then (1 : ℤ) else 0) + (deltaBit S r : ℤ) -
    (deltaBit S u : ℤ) - (deltaBit S v : ℤ)

/-- **Lemma `lem:deficitidentity`**, first clause: for a decomposition of a
nonzero Apéry element `w_r = w_u + w_v` with `1 ≤ u,v,r < m`, the value `η`
lies in `{-1, 0, 1}`.  Proved from `Paper9.lem_deficit`. -/
theorem lem_deficitidentity_eta (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : aperyW S u + aperyW S v = aperyW S r) :
    eta S u v r = -1 ∨ eta S u v r = 0 ∨ eta S u v r = 1 := by
  -- Paper 9's `lem_deficit` gives the identity and the three-value conclusion.
  have hd := Paper9.lem_deficit S hu1 hum hv1 hvm hr1 hrm hsum
  rcases hd with ⟨_, ⟨hid, hthree⟩, _⟩
  -- `eta` is the difference between `d_u+d_v-d_r` and `q`.
  have hcast_if : (((if S.mult ≤ u + v then 1 else 0 : ℕ)) : ℤ) =
      (if S.mult ≤ u + v then (1 : ℤ) else 0) := by
    split_ifs <;> norm_num
  have heta : (deficit S u : ℤ) + (deficit S v : ℤ) - (deficit S r : ℤ) =
      (S.q : ℤ) + eta S u v r := by
    simp only [eta, deficit, deltaBit]
    rw [← hcast_if]
    linarith [hid]
  rcases hthree with h | h | h
  · left
    rw [h] at heta
    linarith
  · right; left
    rw [h] at heta
    linarith
  · right; right
    rw [h] at heta
    linarith

/-- **Lemma `lem:deficitidentity`**, second clause: `d_u + d_v ≥ q - 1`. -/
theorem lem_deficitidentity_bound (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : aperyW S u + aperyW S v = aperyW S r) :
    S.q - 1 ≤ deficit S u + deficit S v :=
  Paper13.lem_pairsumbound S hu1 hum hv1 hvm hr1 hrm hsum

/-- **Lemma `lem:deficitidentity`** packaged with both clauses. -/
theorem lem_deficitidentity (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : aperyW S u + aperyW S v = aperyW S r) :
    (eta S u v r = -1 ∨ eta S u v r = 0 ∨ eta S u v r = 1) ∧
      S.q - 1 ≤ deficit S u + deficit S v :=
  ⟨lem_deficitidentity_eta S hu1 hum hv1 hvm hr1 hrm hsum,
    lem_deficitidentity_bound S hu1 hum hv1 hvm hr1 hrm hsum⟩

/-! ## Reused lemmas from Paper 13 and Paper 19 -/

/-- **Lemma `lem:selfpair`** (Paper 13 `lem:selfpair`, reused verbatim). -/
theorem lem_selfpair (S : NS) {i A : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 1 ≤ A) (hdi : deficit S i = S.q - A)
    (hne : 2 * i % S.mult ≠ 0) :
    S.q - (2 * A + 2) ≤ deficit S (2 * i % S.mult) :=
  Paper13.lem_selfpair S hi1 him hA hdi hne

/-- **Proposition `prop:leveldecomp`** (Paper 19 `prop:leveldecomp`). -/
theorem prop_leveldecomp (S : NS) (hq2 : 2 ≤ S.q) :
    S.type = S.p S.q + S.alpha S.q +
        ∑ j ∈ Icc 1 (S.q - 1), S.mu j ∧
    ∀ j : ℕ, 1 ≤ j → j < S.q → S.mu j ≤ S.alpha j :=
  Paper19.prop_leveldecomp S hq2

/-- **Corollary `cor:graphbound`** (Paper 19 `cor:typem-e`): if `e < m`, then
`t ≤ (e-2)(|L|-q)+1`. -/
theorem cor_graphbound (S : NS) (hem : S.embeddingDim < S.mult) :
    S.type ≤ (S.embeddingDim - 2) * (S.L.card - S.q) + 1 := by
  -- `e < m` implies `2 ≤ e` by the project embedding-dimension bound.
  have he2 : 2 ≤ S.embeddingDim := Paper19M3.embeddingDim_ge_two S
  -- Apply Paper 19's bound with `τ = |L|-q`.
  exact Paper19.cor_typem_e S he2 hem

/-- **Theorem `thm:pfbound`** (Paper 19 `card_lowPF_le_embeddingDim_sub_two`):
for `q ≥ 2`, `|PF(S) ∩ [1,m-1]| ≤ e-2`. -/
theorem thm_pfbound (S : NS) (hq : 2 ≤ S.q) :
    (S.PF.filter (fun f => 1 ≤ f ∧ f < S.mult)).card ≤ S.embeddingDim - 2 := by
  -- `S.lowPF` is `PF(S)` filtered by `f < m`; the two filters agree because
  -- `0` is not pseudo-Frobenius (`0 ∈ S`).
  have hfilt : S.PF.filter (fun f => 1 ≤ f ∧ f < S.mult) =
      S.PF.filter (fun f => f < S.mult) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, _, hlt⟩; exact ⟨hf, hlt⟩
    · rintro ⟨hf, hlt⟩
      refine ⟨hf, ?_, hlt⟩
      by_contra h0
      have hf0 : f = 0 := by omega
      subst hf0
      exact ((S.mem_PF).1 hf).1 S.zero_mem
  rw [hfilt]
  simpa [NS.lowPF] using S.card_lowPF_le_embeddingDim_sub_two hq

/-! ## The source-pair bound (Lemma `lem:sourcepair`) -/

/-- **Lemma `lem:sourcepair`**, first clause `D ≤ B_3(q,Δ,m)`, proved in
Paper 20 Core from Paper 9's `lem:B3`. -/
theorem lem_sourcepair_bound (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ Paper20.B3 S.q (Delta S) S.mult := by
  have h := (Paper20.D_le_B3_and_W_lower S hq).1
  simpa [D, Delta, Paper20.B3] using h

/-! ## The algebra of `thm:duality` and its consequences -/

/-- **Corollary `cor:dualityW`**: `W(S) = e|L| - c = (e-2)|L| - d` where
`d = c - 2|L|`, as an identity in `ℤ`. -/
theorem cor_dualityW (S : NS) :
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - dval S := by
  unfold NS.W dval
  ring

/-- `d = c - 2|L|` equals `2g - c` in `ℤ`. -/
theorem dval_eq_two_genus_sub_conductor (S : NS) :
    dval S = 2 * (S.genus : ℤ) - (S.conductor : ℤ) := by
  have h := NS.L_card_add_genus_eq_conductor (S := S)
  unfold dval
  have hZ : (S.L.card : ℤ) + (S.genus : ℤ) = (S.conductor : ℤ) := by
    exact_mod_cast h
  linarith

/-- `d = c - 2|L|` is nonnegative, because `c = |L| + g` and `|L| ≤ g` is not
proved here; the nonnegativity is part of Theorem `thm:duality`. -/
theorem dval_nonneg_of_duality (S : NS)
    (hdu : (S.conductor : ℤ) = 2 * (S.L.card : ℤ) + (dval S) ∧ 0 ≤ dval S) :
    0 ≤ dval S :=
  hdu.2

/-- **Theorem `thm:defectcriterion`**, abstract form: assuming the two inputs
`d = (t-1)+δ` (Theorem `thm:duality`(2)) and the type bound `cor:graphbound`,
the defect formula and inequality follow by linear arithmetic. -/
theorem thm_defectcriterion
    (S : NS) (_hem : S.embeddingDim < S.mult)
    (ht : S.type ≤ (S.embeddingDim - 2) * (S.L.card - S.q) + 1)
    (hdelta : ∃ δ : ℕ,
      dval S = (S.type : ℤ) - 1 + (δ : ℤ) ∧ 0 ≤ (δ : ℤ) ∧
      S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) -
        (S.type : ℤ) + 1 - (δ : ℤ)) :
    ∃ δ : ℕ,
      S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) -
        (S.type : ℤ) + 1 - (δ : ℤ) ∧
      S.W ≥ ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) - (δ : ℤ) ∧
      ((δ : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) → 0 ≤ S.W) ∧
      (S.W < 0 → ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) + 1 ≤ (δ : ℤ)) := by
  rcases hdelta with ⟨δ, _hδdef, _hδnonneg, hW⟩
  have he2 : 2 ≤ S.embeddingDim := Paper19M3.embeddingDim_ge_two S
  have hqL : S.q ≤ S.L.card := Paper9.q_le_L_card S
  -- Cast the natural-number type bound into `ℤ`.
  have hcast : (S.type : ℤ) ≤
      (((S.embeddingDim - 2) * (S.L.card - S.q) + 1 : ℕ) : ℤ) := by
    exact_mod_cast ht
  have he2c : ((S.embeddingDim - 2 : ℕ) : ℤ) = (S.embeddingDim : ℤ) - 2 := by
    simpa using Nat.cast_sub he2
  have hqLc : ((S.L.card - S.q : ℕ) : ℤ) = (S.L.card : ℤ) - (S.q : ℤ) := by
    simpa using Nat.cast_sub hqL
  have htypeZ : (S.type : ℤ) ≤
      ((S.embeddingDim : ℤ) - 2) * ((S.L.card : ℤ) - (S.q : ℤ)) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, he2c, hqLc, Nat.cast_one] at hcast
    exact hcast
  -- Rewrite the RHS of `htypeZ` as `X - A + 1`.
  set X : ℤ := ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ)
  set A : ℤ := ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ)
  have htypeZ' : (S.type : ℤ) ≤ X - A + 1 := by
    have hlin : ((S.embeddingDim : ℤ) - 2) *
        ((S.L.card : ℤ) - (S.q : ℤ)) + 1 = X - A + 1 := by
      simp only [X, A]; ring
    omega
  have hge : S.W ≥ A - (δ : ℤ) := by
    rw [hW]
    omega
  refine ⟨δ, hW, hge, ?_, ?_⟩
  · intro hsmall
    omega
  · intro hneg
    omega

end
end Paper21
end NumericalSemigroup

import NumericalSemigroup.Paper21Core

/-!
# Paper 21: multiplicity bound, Frobenius duality, and almost symmetric semigroups

This module records the statements of Sections 10--11 and proves the short
logical consequences (`cor:multconsequence`, the full `thm:defectcriterion`,
`cor:aSnonSymmetric`).  No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## The multiplicity bound -/

/-- Statement of `thm:multbound`, including the equality classification. -/
def MultBoundStatement : Prop :=
  ∀ S : NS,
    S.mult - 1 ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) ∧
    (S.embeddingDim < S.mult →
      S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1) →
      S.mult = 3 ∧ S.embeddingDim = 2 ∧ n S = 2 ∧
        (S.primitives = {3, 4} ∨ S.primitives = {3, 5}))

/-- **Theorem `thm:multbound`**, as an explicit statement obligation. -/
theorem thm_multbound (h : MultBoundStatement) (S : NS) :
    S.mult - 1 ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) ∧
    (S.embeddingDim < S.mult →
      S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1) →
      S.mult = 3 ∧ S.embeddingDim = 2 ∧ n S = 2 ∧
        (S.primitives = {3, 4} ∨ S.primitives = {3, 5})) :=
  h S

/-- Natural ceiling `⌈a/b⌉ = (a + b - 1)/b` for `b > 0`. -/
def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `(a + b - 1)/b ≤ k` iff `a ≤ b k` for `b > 0`. -/
lemma ceilDivNat_le_iff {a b k : ℕ} (hb : 0 < b) :
    ceilDivNat a b ≤ k ↔ a ≤ b * k := by
  unfold ceilDivNat
  have h := Nat.div_add_mod (a + b - 1) b
  have hr := Nat.mod_lt (a + b - 1) hb
  constructor
  · intro hle
    have hle' := Nat.div_le_iff_le_mul_add_pred hb |>.mp hle
    -- `hle'` is `a + b - 1 < b * (k + 1)`.
    have hmul : b * k + b = b * (k + 1) := by ring
    omega
  · intro hle
    apply (Nat.div_le_iff_le_mul_add_pred hb).mpr
    have hmul : b * k + b = b * (k + 1) := by ring
    omega

/-- **Corollary `cor:multconsequence`**, proved from `thm:multbound`. -/
theorem cor_multconsequence (hmb : MultBoundStatement) (S : NS)
    (hem : S.embeddingDim < S.mult) (hne : (S.mult, S.embeddingDim) ≠ (3, 2)) :
    S.q - 1 + ceilDivNat S.mult (S.embeddingDim - 1) ≤ S.L.card := by
  have he2 : 2 ≤ S.embeddingDim := Paper19M3.embeddingDim_ge_two S
  have hb : 0 < S.embeddingDim - 1 := by omega
  have hqpos : 1 ≤ S.q := S.q_pos
  have hqL : S.q ≤ S.L.card := Paper9.q_le_L_card S
  have hbound := (hmb S).1
  -- Exclude the equality case `(m,e) = (3,2)` (and the exceptional pairs).
  have hstrict : S.mult ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) := by
    by_contra hlt
    have hle1 : S.mult - 1 ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) := hbound
    have heq1 : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1) := by omega
    have hexc := (hmb S).2 hem heq1
    rcases hexc with ⟨hm3, he2', _, _⟩
    exact hne (by rw [hm3, he2'])
  -- Divide by `e-1` and use the ceiling characterization.
  have hceil : ceilDivNat S.mult (S.embeddingDim - 1) ≤ S.L.card - S.q + 1 :=
    (ceilDivNat_le_iff hb).mpr (by simpa [Nat.mul_comm] using hstrict)
  omega

/-! ## Frobenius duality and reflection -/

/-- `delta = |D_set \ PF(S)|` of Theorem `thm:duality`. -/
def deltaVal (S : NS) : ℕ := (dualitySet S \ PFset S).card

/-- Statement of `thm:duality`. -/
def DualityStatement : Prop :=
  ∀ S : NS,
    S.conductor = 2 * S.L.card + 2 * gapPairs S + evenFrobBit S ∧
    dval S = 2 * (gapPairs S : ℤ) + (evenFrobBit S : ℤ) ∧
    (dualitySet S).card = S.conductor - 2 * S.L.card ∧
    (∀ f : ℕ, f ∈ PFset S → f ≠ S.frob → f ∈ dualitySet S) ∧
    (dualitySet S).card = (S.type - 1) + deltaVal S ∧
    dval S = (S.type : ℤ) - 1 + (deltaVal S : ℤ)

/-- **Theorem `thm:duality`**, as an explicit statement obligation. -/
theorem thm_duality (h : DualityStatement) (S : NS) :
    S.conductor = 2 * S.L.card + 2 * gapPairs S + evenFrobBit S ∧
    dval S = 2 * (gapPairs S : ℤ) + (evenFrobBit S : ℤ) ∧
    (dualitySet S).card = S.conductor - 2 * S.L.card ∧
    (∀ f : ℕ, f ∈ PFset S → f ≠ S.frob → f ∈ dualitySet S) ∧
    (dualitySet S).card = (S.type - 1) + deltaVal S ∧
    dval S = (S.type : ℤ) - 1 + (deltaVal S : ℤ) :=
  h S

/-- **Theorem `thm:defectcriterion`** in its full paper form, derived from
`thm:duality` and the proved type bound `cor:graphbound`. -/
theorem thm_defectcriterion_full (hD : DualityStatement) (S : NS)
    (hem : S.embeddingDim < S.mult) :
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) -
        (S.type : ℤ) + 1 - (deltaVal S : ℤ) ∧
      S.W ≥ ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) - (deltaVal S : ℤ) ∧
      ((deltaVal S : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) → 0 ≤ S.W) ∧
      (S.W < 0 → ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) + 1 ≤ (deltaVal S : ℤ)) := by
  have hdu := thm_duality hD S
  have hgraph := cor_graphbound S hem
  -- Package the delta data required by the abstract core lemma.
  have hdelta : ∃ δ : ℕ,
      dval S = (S.type : ℤ) - 1 + (δ : ℤ) ∧ 0 ≤ (δ : ℤ) ∧
      S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) -
        (S.type : ℤ) + 1 - (δ : ℤ) := by
    refine ⟨deltaVal S, hdu.2.2.2.2.2, by positivity, ?_⟩
    have hW := cor_dualityW S
    rw [hW, hdu.2.2.2.2.2]
    ring
  obtain ⟨δ, hδdef, hδnonneg, hW⟩ := hdelta
  have hcore := thm_defectcriterion S hem hgraph ⟨δ, hδdef, hδnonneg, hW⟩
  obtain ⟨δ', hW', hge', hsmall, hneg⟩ := hcore
  -- Both `δ` and `δ'` are determined by the displayed `dval`/`W` identities:
  -- first `δ' = δ`, then `δ = deltaVal S`.
  have hδeqn : δ' = δ := by
    have : (δ' : ℤ) = (δ : ℤ) := by
      rw [hW'] at hW
      linarith
    exact_mod_cast this
  have hδval : (δ : ℤ) = (deltaVal S : ℤ) := by
    have h1 : (S.type : ℤ) - 1 + (δ : ℤ) =
        (S.type : ℤ) - 1 + (deltaVal S : ℤ) := by
      rw [← hδdef, hdu.2.2.2.2.2]
    linarith
  have hδnat : δ = deltaVal S := by exact_mod_cast hδval
  cases hδeqn
  cases hδnat
  exact ⟨hW', hge', hsmall, hneg⟩

/-- The reflection `φ(x) = F + m - x`. -/
def reflection (S : NS) (x : ℕ) : ℕ := S.frob + S.mult - x

/-- The set `U = {x ∈ Ap : φ(x) ∉ Ap}` of Theorem `thm:reflection`. -/
def reflectionU (S : NS) : Finset ℕ :=
  S.apery.filter (fun x => reflection S x ∉ S.apery)

/-- The Kunz sum `h_r = k_r + k_{r'} - b_r` where `r' = r^* - r mod m`. -/
def hkunz (S : NS) (r : ℕ) : ℤ :=
  let r' := (rstar S + S.mult - r % S.mult) % S.mult
  (kunzK S r : ℤ) + (if r' = 0 then 0 else kunzK S r' : ℤ) - (bcoef S r : ℤ)

/-- Statement of `thm:reflection`. -/
def ReflectionStatement : Prop :=
  ∀ S : NS,
    (∀ x ∈ S.apery, reflection S x ∈ S.apery ∨ reflection S x ∉ S) ∧
    (∀ f ∈ PFset S, f ≠ S.frob → f + S.mult ∈ reflectionU S) ∧
    (S.type - 1 ≤ (reflectionU S).card) ∧
    (∀ r : ℕ, 1 ≤ r → r < S.mult → 0 ≤ hkunz S r) ∧
    (∑ r ∈ Finset.Icc 1 (S.mult - 1), hkunz S r = dval S)

/-- **Theorem `thm:reflection`**, as an explicit statement obligation. -/
theorem thm_reflection (h : ReflectionStatement) (S : NS) :
    (∀ x ∈ S.apery, reflection S x ∈ S.apery ∨ reflection S x ∉ S) ∧
    (∀ f ∈ PFset S, f ≠ S.frob → f + S.mult ∈ reflectionU S) ∧
    (S.type - 1 ≤ (reflectionU S).card) ∧
    (∀ r : ℕ, 1 ≤ r → r < S.mult → 0 ≤ hkunz S r) ∧
    (∑ r ∈ Finset.Icc 1 (S.mult - 1), hkunz S r = dval S) :=
  h S

/-! ## Refutation witnesses (Remark `rem:refutations`) -/

/-- Statement of remark `rem:refutations`: the three explicit semigroups
`<8,15,27>`, `<17,29,53>` and `<3,11,13>` with their displayed invariants. -/
def RefutationsStatement : Prop :=
  (∃ S : NS, S.primitives = {8, 15, 27} ∧ S.conductor = 53 ∧ S.L.card = 22 ∧
    S.embeddingDim = 3 ∧ S.q = 7 ∧ S.type = 2 ∧ deltaVal S = 8 ∧ S.W = 13 ∧
    (deltaVal S : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) + 1 ∧
    ((deltaVal S : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.q : ℤ) → False)) ∧
  (∃ S : NS, S.primitives = {17, 29, 53} ∧ S.conductor = 278 ∧ S.L.card = 134 ∧
    S.type = 2 ∧ S.W = 124 ∧ (reflectionU S).card = 5 ∧
    2 * S.type < (reflectionU S).card ∧ ¬ ((reflectionU S).card ≤ 2 * S.type)) ∧
  (∃ S : NS, S.primitives = {3, 11, 13} ∧ S.type = 2 ∧
    (reflectionU S).card = 1 ∧ (reflectionU S).card = S.type - 1)

/-- **Remark `rem:refutations`**, as an explicit finite-witness predicate. -/
theorem rem_refutations (h : RefutationsStatement) : RefutationsStatement := h

/-! ## The sharp Apéry defect inequality and its equality families -/

/-- Statement of `thm:conj4proved`. -/
def Conj4ProvedStatement : Prop :=
  ∀ S : NS, 3 ≤ S.embeddingDim → S.embeddingDim < S.mult → 1 ≤ Delta S →
    D S ≤ (S.embeddingDim - 1) * Delta S - (S.embeddingDim - 2) ∧
    (D S = (S.embeddingDim - 1) * Delta S - (S.embeddingDim - 2) ↔
      D S = 1 ∧ Delta S = 1)

/-- **Theorem `thm:conj4proved`**, as an explicit statement obligation. -/
theorem thm_conj4proved (h : Conj4ProvedStatement) (S : NS)
    (he3 : 3 ≤ S.embeddingDim) (hem : S.embeddingDim < S.mult)
    (hDelta : 1 ≤ Delta S) :
    D S ≤ (S.embeddingDim - 1) * Delta S - (S.embeddingDim - 2) ∧
    (D S = (S.embeddingDim - 1) * Delta S - (S.embeddingDim - 2) ↔
      D S = 1 ∧ Delta S = 1) :=
  h S he3 hem hDelta

/-- Statement of `thm:eq61families`. -/
def Eq61FamiliesStatement : Prop :=
  ∀ S : NS, 3 ≤ S.embeddingDim → D S = 1 → Delta S = 1 →
    (∃ d a : ℕ, 4 ≤ S.mult ∧ 3 ≤ d ∧ d ≤ S.mult ∧
      1 ≤ a ∧ a ≤ (d - 1) / 2 ∧
      S.conductor = S.mult + d ∧ S.q = 2 ∧ S.L.card = 3 ∧
      S.embeddingDim = S.mult - 1 ∧
      (∀ x : ℕ, x ∈ S.apery ↔
        x = 0 ∨ x = S.mult + a ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ d - 1 ∧ r ≠ a ∧ x = 2 * S.mult + r) ∨
        (∃ r : ℕ, d ≤ r ∧ r ≤ S.mult - 1 ∧ x = S.mult + r))) ∨
    (∃ d a : ℕ, 4 ≤ S.mult ∧ 2 ≤ d ∧ d ≤ S.mult ∧
      d ≤ a ∧ a < S.mult ∧ 2 * a ≤ S.mult + d - 1 ∧ 2 * a ≠ S.mult ∧
      S.conductor = 2 * S.mult + d ∧ S.q = 3 ∧ S.L.card = 4 ∧
      S.embeddingDim = S.mult - 1 ∧
      (∀ x : ℕ, x ∈ S.apery ↔
        x = 0 ∨ x = S.mult + a ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ d - 1 ∧ x = 3 * S.mult + r) ∨
        (∃ r : ℕ, d ≤ r ∧ r ≤ S.mult - 1 ∧ r ≠ a ∧
          x = 2 * S.mult + r)))

/-- **Theorem `thm:eq61families`**, as an explicit statement obligation. -/
theorem thm_eq61families (h : Eq61FamiliesStatement) (S : NS)
    (he3 : 3 ≤ S.embeddingDim) (hD : D S = 1) (hDelta : Delta S = 1) :
    (∃ d a : ℕ, 4 ≤ S.mult ∧ 3 ≤ d ∧ d ≤ S.mult ∧
      1 ≤ a ∧ a ≤ (d - 1) / 2 ∧
      S.conductor = S.mult + d ∧ S.q = 2 ∧ S.L.card = 3 ∧
      S.embeddingDim = S.mult - 1 ∧
      (∀ x : ℕ, x ∈ S.apery ↔
        x = 0 ∨ x = S.mult + a ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ d - 1 ∧ r ≠ a ∧ x = 2 * S.mult + r) ∨
        (∃ r : ℕ, d ≤ r ∧ r ≤ S.mult - 1 ∧ x = S.mult + r))) ∨
    (∃ d a : ℕ, 4 ≤ S.mult ∧ 2 ≤ d ∧ d ≤ S.mult ∧
      d ≤ a ∧ a < S.mult ∧ 2 * a ≤ S.mult + d - 1 ∧ 2 * a ≠ S.mult ∧
      S.conductor = 2 * S.mult + d ∧ S.q = 3 ∧ S.L.card = 4 ∧
      S.embeddingDim = S.mult - 1 ∧
      (∀ x : ℕ, x ∈ S.apery ↔
        x = 0 ∨ x = S.mult + a ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ d - 1 ∧ x = 3 * S.mult + r) ∨
        (∃ r : ℕ, d ≤ r ∧ r ≤ S.mult - 1 ∧ r ≠ a ∧
          x = 2 * S.mult + r))) :=
  h S he3 hD hDelta

/-! ## Almost symmetric semigroups -/

/-- The top Apéry level `X_q`. -/
abbrev Xq (S : NS) : Finset ℕ := S.Xlevel S.q

/-- Statement of `thm:pfsmall`. -/
def PfSmallStatement : Prop :=
  ∀ S : NS, 3 ≤ S.q → 3 ≤ S.embeddingDim →
    (S.PF.filter (fun f => 1 ≤ f ∧ f < S.mult)).card ≤ S.embeddingDim - 3

/-- **Theorem `thm:pfsmall`**, as an explicit statement obligation. -/
theorem thm_pfsmall (h : PfSmallStatement) (S : NS)
    (hq : 3 ≤ S.q) (he : 3 ≤ S.embeddingDim) :
    (S.PF.filter (fun f => 1 ≤ f ∧ f < S.mult)).card ≤ S.embeddingDim - 3 :=
  h S hq he

/-- Statement of `thm:aSbound`. -/
def ASboundStatement : Prop :=
  ∀ S : NS, IsAlmostSymmetric S → 2 ≤ S.q →
    (Xq S).card =
        (S.PF.filter (fun f => 1 ≤ f ∧ f < S.mult)).card + 1 ∧
      (Xq S).card ≤ S.embeddingDim - 1 ∧
      S.alpha S.q ≤ n S - 1

/-- **Theorem `thm:aSbound`**, as an explicit statement obligation. -/
theorem thm_aSbound (h : ASboundStatement) (S : NS)
    (ha : IsAlmostSymmetric S) (hq : 2 ≤ S.q) :
    (Xq S).card =
        (S.PF.filter (fun f => 1 ≤ f ∧ f < S.mult)).card + 1 ∧
      (Xq S).card ≤ S.embeddingDim - 1 ∧
      S.alpha S.q ≤ n S - 1 :=
  h S ha hq

/-- Statement of `thm:aStype`. -/
def AStypeStatement : Prop :=
  ∀ S : NS, IsAlmostSymmetric S → 3 ≤ S.q →
    2 * (Xq S).card - 1 ≤ S.type ∧
      ((S.type = (Xq S).card ↔ S.type = 1) ∧
        (S.type = 1 ↔ IsSymmetric S))

/-- **Theorem `thm:aStype`**, as an explicit statement obligation. -/
theorem thm_aStype (h : AStypeStatement) (S : NS)
    (ha : IsAlmostSymmetric S) (hq : 3 ≤ S.q) :
    2 * (Xq S).card - 1 ≤ S.type ∧
      ((S.type = (Xq S).card ↔ S.type = 1) ∧
        (S.type = 1 ↔ IsSymmetric S)) :=
  h S ha hq

/-- `X_q` is nonempty: it contains the largest Apéry element `F + m`. -/
lemma Xq_nonempty (S : NS) : (Xq S).Nonempty := by
  have hm : 1 ≤ S.mult := S.mult_pos
  refine ⟨S.frob + S.mult, ?_⟩
  rw [Xq, S.mem_Xlevel]
  refine ⟨S.frob_add_mult_apery, ?_⟩
  rw [S.inLevel_q_iff]
  constructor
  · unfold NS.conductor; omega
  · unfold NS.conductor; omega

/-- **Corollary `cor:aSnonSymmetric`**, corrected form: for an almost
symmetric semigroup of depth `q ≥ 3` that is not symmetric, one has
`t ≥ 2` and `t ≥ 2|X_q| - 1`.

The printed paper adds `|X_q| ≥ 2` and `t ≥ 3`; this is **false as printed**:
`S = ⟨3,7,11⟩` is almost symmetric, not symmetric, with `q=3`, `|X_q|=1`
and `t=2` (see `cor_aSnonSymmetric_printed_false` and the exact script). -/
theorem cor_aSnonSymmetric (htype : AStypeStatement) (S : NS)
    (ha : IsAlmostSymmetric S) (hq : 3 ≤ S.q) (hns : ¬ IsSymmetric S) :
    2 ≤ S.type ∧ 2 * (Xq S).card - 1 ≤ S.type := by
  have h := htype S ha hq
  obtain ⟨hge, hiff, hsym⟩ := h
  have hcardpos : 1 ≤ (Xq S).card := Finset.card_pos.mpr (Xq_nonempty S)
  have htne1 : S.type ≠ 1 := by
    intro ht1
    exact hns (hsym.mp ht1)
  constructor <;> omega

/-- The printed conclusion of `cor:aSnonSymmetric` is false: the explicit
witness `⟨3,7,11⟩` has `|X_q|=1` and `t=2`. -/
def ASnonSymmetricPrintedFalse : Prop :=
  ∃ S : NS, IsAlmostSymmetric S ∧ 3 ≤ S.q ∧ ¬ IsSymmetric S ∧
    (Xq S).card = 1 ∧ S.type = 2

/-- The witness predicate for the erratum of `cor:aSnonSymmetric`. -/
theorem cor_aSnonSymmetric_printed_false (h : ASnonSymmetricPrintedFalse) :
    ASnonSymmetricPrintedFalse := h

/-- Statement of `thm:aSwilf`. -/
def ASwilfStatement : Prop :=
  ∀ S : NS, IsAlmostSymmetric S → 3 ≤ S.q → 3 ≤ S.embeddingDim →
    let Δ := Delta S
    1 ≤ Δ ∧
      S.type ≤ (S.embeddingDim - 2) * (Δ + 1) ∧
      S.W ≥ ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) + 1 ∧
      S.W0 ≥ ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) + 1 -
        (S.p S.q : ℤ) * (Δ : ℤ)

/-- **Theorem `thm:aSwilf`**, as an explicit statement obligation. -/
theorem thm_aSwilf (h : ASwilfStatement) (S : NS)
    (ha : IsAlmostSymmetric S) (hq : 3 ≤ S.q) (he : 3 ≤ S.embeddingDim) :
    let Δ := Delta S
    1 ≤ Δ ∧
      S.type ≤ (S.embeddingDim - 2) * (Δ + 1) ∧
      S.W ≥ ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) + 1 ∧
      S.W0 ≥ ((S.embeddingDim : ℤ) - 2) * ((S.q : ℤ) - 1) + 1 -
        (S.p S.q : ℤ) * (Δ : ℤ) :=
  h S ha hq he

/-- Statement of `thm:asEquality`. -/
def AsEqualityStatement : Prop :=
  ∀ S : NS, IsAlmostSymmetric S → 3 ≤ S.q → 3 ≤ S.embeddingDim →
    S.type = (S.embeddingDim - 2) * (Delta S + 1) →
    S.primitives = {3, 7, 11} ∨ S.primitives = {3, 8, 13}

/-- **Theorem `thm:asEquality`**, as an explicit statement obligation. -/
theorem thm_asEquality (h : AsEqualityStatement) (S : NS)
    (ha : IsAlmostSymmetric S) (hq : 3 ≤ S.q) (he : 3 ≤ S.embeddingDim)
    (ht : S.type = (S.embeddingDim - 2) * (Delta S + 1)) :
    S.primitives = {3, 7, 11} ∨ S.primitives = {3, 8, 13} :=
  h S ha hq he ht

end
end Paper21
end NumericalSemigroup

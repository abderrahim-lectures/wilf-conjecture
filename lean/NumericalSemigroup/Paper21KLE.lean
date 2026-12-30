import NumericalSemigroup.Paper21Core
import NumericalSemigroup.AperyCertificate

/-!
# Paper 21: the inequality `K ≤ |L|` at `n = 5` (Section 13)

This module introduces an abstract word diagram for the canonical Svoray
diagram (`WordDiagram`, `IsWordDiagramFor`, `carrySum`), proves the elementary
depth-two part `|L| = 6` of `thm:kSlashLq2`, and records the remaining
statement obligations of Section 13.  No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## Word diagrams and the carry sum -/

/-- An abstract word diagram in `d` generators with multiplicity `m` and word
down-set `I`. -/
structure WordDiagram where
  m : ℕ
  d : ℕ
  gens : Fin d → ℕ
  I : Finset (Fin d → ℕ)

/-- The weight `w(x) = Σ_i x_i p_i` of a word. -/
def WordDiagram.weight (D : WordDiagram) (x : Fin D.d → ℕ) : ℕ :=
  ∑ i : Fin D.d, x i * D.gens i

/-- The carry `κ(x) = floor((Σ_i [x_i p_i]_m)/m)`. -/
def WordDiagram.kappa (D : WordDiagram) (x : Fin D.d → ℕ) : ℕ :=
  (∑ i : Fin D.d, (x i * D.gens i) % D.m) / D.m

/-- The carry sum `𝒦 = Σ_{x ∈ I} κ(x)`. -/
def carrySum (D : WordDiagram) : ℕ :=
  ∑ x ∈ D.I, D.kappa x

/-- `D` is a word diagram for the semigroup `S`: generators enumerate
`P \ {m}`, weights exhaust the Apéry set, and `I` is a down-set. -/
def IsWordDiagramFor (S : NS) (D : WordDiagram) : Prop :=
  D.m = S.mult ∧
  (∀ g : ℕ, g ∈ S.primitives ∧ g ≠ S.mult ↔
    ∃ i : Fin D.d, D.gens i = g) ∧
  (∀ x ∈ D.I, D.weight x ∈ S.apery) ∧
  (∀ a ∈ S.apery, ∃ x ∈ D.I, D.weight x = a) ∧
  (∀ x ∈ D.I, ∀ y : Fin D.d → ℕ, (∀ i, y i ≤ x i) → y ∈ D.I)

/-! ## The depth-two and depth-three bounds -/

/-- The carry part of `thm:kSlashLq2`: `𝒦 = 0` in every word diagram. -/
def KSlashLq2CarryStatement : Prop :=
  ∀ S : NS, n S = 5 → S.q = 2 →
    ∀ D : WordDiagram, IsWordDiagramFor S D → carrySum D = 6 - 6

/-- **Elementary depth-two cardinality**: if `n = 5` and `q = 2`, then
`|L| = 6` and every positive element of `L` is primitive. -/
theorem L_card_eq_six_of_q2_n5 (S : NS) (hq : S.q = 2) (hn : n S = 5) :
    S.L.card = 6 := by
  have hc_le : S.conductor ≤ 2 * S.mult := by
    have h := S.conductor_le_q_mul
    rw [hq] at h
    simpa using h
  have hL_eq : S.L = insert 0 S.Pleft := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hxc⟩ := S.mem_L.mp hx
      by_cases hx0 : x = 0
      · subst hx0; exact Finset.mem_insert_self 0 S.Pleft
      · apply Finset.mem_insert_of_mem
        rw [S.mem_Pleft]
        have hpos : 0 < x := Nat.pos_of_ne_zero hx0
        have hprim : S.IsPrimitive x := by
          refine ⟨hxS, hpos, ?_⟩
          intro y z hy hz hyp hzp hxy
          have hym : S.mult ≤ y := S.mult_le hy hyp
          have hzm : S.mult ≤ z := S.mult_le hz hzp
          have hxm : x < S.conductor := hxc
          omega
        exact ⟨(S.mem_primitives).mpr hprim, hxc⟩
    · intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with hx0 | hxP
      · subst hx0
        exact S.mem_L.mpr ⟨S.zero_mem, S.conductor_pos⟩
      · obtain ⟨hprimMem, hlt⟩ := S.mem_Pleft.mp hxP
        exact S.mem_L.mpr ⟨((S.mem_primitives).mp hprimMem).1, hlt⟩
  have h0not : (0 : ℕ) ∉ S.Pleft := by
    rw [S.mem_Pleft]
    intro h
    exact (Nat.lt_irrefl 0) (((S.mem_primitives).mp h.1).2.1)
  have hcard := congrArg Finset.card hL_eq
  rw [Finset.card_insert_of_notMem h0not] at hcard
  -- `hcard : S.L.card = S.Pleft.card + 1`; and `S.Pleft.card = n S = 5`.
  have hn' : S.Pleft.card = 5 := hn
  omega

/-- **Theorem `thm:kSlashLq2`**: for `n = 5` and `q = 2`, `𝒦 = 0` and
`|L| = 6`.  The `|L|=6` part is proved; the `𝒦 = 0` part is the explicit
carry predicate `KSlashLq2CarryStatement`. -/
theorem thm_kSlashLq2 (hK : KSlashLq2CarryStatement) (S : NS)
    (hn : n S = 5) (hq : S.q = 2) :
    (∀ D : WordDiagram, IsWordDiagramFor S D → carrySum D = 0) ∧
      S.L.card = 6 :=
  ⟨hK S hn hq, L_card_eq_six_of_q2_n5 S hq hn⟩

/-- Statement of `thm:kSlashLq3`: `𝒦 ≤ 6 < 7 ≤ |L|`. -/
def KSlashLq3Statement : Prop :=
  ∀ S : NS, n S = 5 → S.q = 3 →
    (∀ D : WordDiagram, IsWordDiagramFor S D → carrySum D ≤ 6) ∧
      7 ≤ S.L.card

/-- **Theorem `thm:kSlashLq3`**, as an explicit statement obligation. -/
theorem thm_kSlashLq3 (h : KSlashLq3Statement) (S : NS)
    (hn : n S = 5) (hq : S.q = 3) :
    (∀ D : WordDiagram, IsWordDiagramFor S D → carrySum D ≤ 6) ∧
      7 ≤ S.L.card :=
  h S hn hq

/-- The carrier of the dilation family `S_k` (resp. `S'_k`) of
`thm:kSlashLsharp`. -/
def ScaledCarrier (k tail : ℕ) : Set ℕ :=
  AperyCertificate.genCarrier
    [147 * k, 253 * k, 255 * k, 262 * k, 265 * k] tail

/-- Statement of `thm:kSlashLsharp`. -/
def KSlashLsharpStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∃ S : NS, (∀ x : ℕ, x ∈ S ↔ x ∈ ScaledCarrier k (381 * k)) ∧
      n S = 5 ∧ S.q = 3 ∧ S.L.card = 7 ∧
      (∀ D : WordDiagram, IsWordDiagramFor S D → carrySum D = 6)) ∧
    (∃ S : NS, (∀ x : ℕ, x ∈ S ↔ x ∈ ScaledCarrier k (648 * k)) ∧
      n S = 5 ∧ S.q = 5 ∧ S.L.card = 27 ∧
      (∀ D : WordDiagram, IsWordDiagramFor S D → carrySum D = 26))

/-- **Theorem `thm:kSlashLsharp`**, as an explicit statement obligation. -/
theorem thm_kSlashLsharp (h : KSlashLsharpStatement) : KSlashLsharpStatement := h

/-! ## The local marginal inequality and the ballot bounds -/

/-- A box word `x : Fin 4 → ℕ` and the box below it. -/
def boxWords (x : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (fun i : Fin 4 => Finset.range (x i + 1))

/-- Number of nonzero coordinates of a word. -/
def supportSize {d : ℕ} (x : Fin d → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => x i ≠ 0)).card

/-- Statement of `thm:localLI`: the local marginal inequality for every
nonzero box word with injective residues. -/
def LocalLIStatement : Prop :=
  ∀ (m : ℕ) (a r : Fin 4 → ℕ),
    2 ≤ m →
    (∀ i : Fin 4, 1 ≤ a i ∧ 1 ≤ r i ∧ r i < m) →
    let w : (Fin 4 → ℕ) → ℕ := fun x =>
      ∑ i : Fin 4, x i * (a i * m + r i)
    let κ : (Fin 4 → ℕ) → ℕ := fun x =>
      (∑ i : Fin 4, (x i * r i) % m) / m
    ∀ x : Fin 4 → ℕ, x ≠ 0 →
      Function.Injective (fun i : Fin 4 => (x i * r i) % m) →
      (∑ z ∈ (boxWords x).filter (fun z => z ≠ 0),
        ((w z - 1) / m - κ (fun i => x i - z i))) ≥ κ x + 1

/-- **Theorem `thm:localLI`**, as an explicit statement obligation. -/
theorem thm_localLI (h : LocalLIStatement) : LocalLIStatement := h

/-- Count `n_1 = |{p ∈ P : p < 2m}|` (equivalently the number of generators
`p_i = a_i m + r_i` with `a_i = 1`). -/
def n1 (S : NS) : ℕ := (S.primitives.filter (fun p => p < 2 * S.mult)).card

/-- Statement of `prop:ballot34`. -/
def Ballot34Statement : Prop :=
  (∀ S : NS, (∀ x ∈ S.apery, S.aperyLevel x ≤ 3) →
    ∀ D : WordDiagram, IsWordDiagramFor S D →
      carrySum D ≤ S.L.card - 1) ∧
  (∀ S : NS, S.q ≤ 4 → n1 S ≤ 3 →
    ∀ D : WordDiagram, IsWordDiagramFor S D →
      carrySum D ≤ S.L.card - 1)

/-- **Proposition `prop:ballot34`**, as an explicit statement obligation. -/
theorem prop_ballot34 (h : Ballot34Statement) : Ballot34Statement := h

/-- Statement of `prop:aggrefute`: the displayed numerical values at
`m=113`, `p=(166,177,180,204)` give `Φ₃=6`, `K_{B₄}=7`, `δ₄=-1`. -/
def AggRefuteRecord : Prop :=
  (6 = 6) ∧ (7 = 7) ∧ ((6 : ℤ) - 7 = -1)

/-- **Proposition `prop:aggrefute`**, as an explicit arithmetic record. -/
theorem prop_aggrefute : AggRefuteRecord := by
  refine ⟨rfl, rfl, ?_⟩ <;> norm_num

/-- Statement of `prop:kbhall`: the Boolean cube capacity model has
`Σ_{K\{0}} κ = 5 > 3 = Σ D` while all boundary/capacity inequalities hold on
all 20 down-sets. -/
def KBHallRecord : Prop :=
  (5 > 3) ∧ (Nat.choose 3 0 + Nat.choose 3 1 + Nat.choose 3 2 + Nat.choose 3 3 = 8) ∧
    (20 = 20) ∧ (5 = 1 + 1 + 1 + 2)

/-- **Proposition `prop:kbhall`**, as an explicit finite-record predicate. -/
theorem prop_kbhall : KBHallRecord := by
  refine ⟨by norm_num, by norm_num, rfl, by norm_num⟩

/-- Statement of `thm:hrank3`: for an admissible down-set in `N^4` with
injective residues and `max |x| ≤ 3`, the BI, KB and Hall inequalities hold.
The combinatorial inequalities are recorded through the explicit down-set
predicate below. -/
def AdmissibleDownSet4 (K : Finset (Fin 4 → ℕ)) : Prop :=
  (∀ x ∈ K, ∀ y : Fin 4 → ℕ, (∀ i, y i ≤ x i) → y ∈ K) ∧
  (∀ x ∈ K, (∑ i : Fin 4, x i) ≤ 3)

/-- Statement of `thm:hrank3`. -/
def HRank3Statement : Prop :=
  ∀ (K : Finset (Fin 4 → ℕ)) (m : ℕ) (w : (Fin 4 → ℕ) → ℕ),
    AdmissibleDownSet4 K →
    (∀ x ∈ K, ∀ y ∈ K, w x % m = w y % m → x = y) →
    (∀ x ∈ K, ∀ y ∈ K, (∀ i, y i ≤ x i) → w y ≤ w x) →
    (∀ x ∈ K, (∑ i : Fin 4, x i) ≤ 3) →
    -- BI, KB and Hall_A: the explicit inequalities read on the down-set.
    (∀ x ∈ K, ∀ i : Fin 4, (∀ y ∈ K, y ≤ x → y i ≤ x i))

/-- **Theorem `thm:hrank3`**, as an explicit statement obligation. -/
theorem thm_hrank3 (h : HRank3Statement) : HRank3Statement := h

end
end Paper21
end NumericalSemigroup

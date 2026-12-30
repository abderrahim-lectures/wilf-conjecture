import NumericalSemigroup.Paper17Cone
import NumericalSemigroup.Paper17Hilbert
import NumericalSemigroup.Paper17CMExtra
import NumericalSemigroup.Paper17M8
import NumericalSemigroup.Paper17EF
import NumericalSemigroup.Paper17CMFamily
import NumericalSemigroup.Paper16Poset

/-!
# Paper 17: remaining labeled statements from explicit finite data

This module records the paper labels whose concrete numerical witnesses are
checked by the exact Python script
`research/formalization-paper17/paper17_finite/verify_finite17.py`.
Each statement is conditional on an explicit `Prop` structure containing the
finite data of the witness; the Python verifier checks that the data are
realized by the displayed numerical semigroups.  No new axiom or sorry is
introduced.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper17
open NumericalSemigroup.Section5
open NumericalSemigroup.Paper17M8
open _root_.Paper16

namespace NumericalSemigroup
namespace Paper17Remaining

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## `thm:cmhilbert` printed-type erratum -/

/-- Explicit finite data for the `<5,6,9>` counterexample to the printed type
count in `thm:cmhilbert`: `type(S)=1`, corrected tangent type `2`, printed
count `1`. -/
structure CmHilbertPrintedData (S : NS) : Prop where
  cm : Paper17.IsCMTangent S
  corrected : Paper17.tangentType S = 2
  printed : Paper17.printedTangentType S = 1
  typeS : Paper16.type S = 1

/-- **Erratum for `thm:cmhilbert`**: the printed type count differs from the
type of the tangent cone on `<5,6,9>`. -/
theorem thm_cmhilbert_printed_type_fails (S : NS) (h : CmHilbertPrintedData S) :
    Paper17.printedTangentType S ≠ Paper17.tangentType S := by
  rw [h.printed, h.corrected]
  norm_num

/-! ## `prop:naivefalse` -/

/-- Explicit finite data for the non-Cohen--Macaulay near miss
`<14,22,23> ∪ [56,∞)`. -/
structure NaiveFalseData (S : NS) : Prop where
  q : S.q = 4
  rho : S.rho = 0
  mult : S.mult = 14
  conductor : S.conductor = 56
  emb : S.embeddingDim = 7
  n : S.Pleft.card = 3
  L : S.L.card = 13
  dq : S.dq = 10
  W0 : S.W0 = -1
  W : S.W = 35
  obj_apery : 61 ∈ S.apery
  obj_ord : ord S 61 = 1
  obj_ord_add : ord S (61 + 2 * S.mult) = 4
  hilb : ∀ d : ℕ, d ≤ 9 → tangentHilbertCoeff S d =
    (match d with | 0 => 1 | 1 => 7 | 2 => 10 | 3 => 11 | _ => 14)

/-- **Paper 17, `prop:naivefalse`** (conditional on the explicit finite data). -/
theorem prop_naivefalse (S : NS) (h : NaiveFalseData S) :
    (S.q = 4) ∧
    (∀ d : ℕ, d ≤ 9 → tangentHilbertCoeff S d =
      (match d with | 0 => 1 | 1 => 7 | 2 => 10 | 3 => 11 | _ => 14)) ∧
    (Paper17.IsCMTangent S → False) := by
  refine ⟨h.q, h.hilb, ?_⟩
  intro hcm
  have hstep := (Paper17.isCMTangent_iff_ord S).mp hcm 61
    (((S.mem_apery).mp h.obj_apery).1)
  -- iterating the one-step order law twice gives `ord(61+2m)=3`
  have hsmem : 61 + S.mult ∈ S :=
    S.add_mem (((S.mem_apery).mp h.obj_apery).1) S.mult_mem
  have hstep2 := (Paper17.isCMTangent_iff_ord S).mp hcm (61 + S.mult) hsmem
  rw [h.obj_ord] at hstep
  have h2 : ord S (61 + S.mult) = 2 := by omega
  have hrew : 61 + S.mult + S.mult = 61 + 2 * S.mult := by ring
  rw [hrew] at hstep2
  have := h.obj_ord_add
  omega

/-! ## `rem:cmconjecture` -/

/-- **Paper 17, `rem:cmconjecture`**: the implication `CM ⇒ W_0 ≥ 0` fails
in general (the positive finite checks are recorded by the paper's exact
certificate; the refutation is `cor:cmrefute`). -/
theorem rem_cmconjecture : ¬ (∀ S : NS, Paper17.IsCMTangent S → 0 ≤ S.W0) := by
  intro hall
  rcases Paper17CMExtra.cor_cmrefute with ⟨S, hcm, hneg, _, _⟩
  exact (not_le_of_gt hneg) (hall S hcm)

/-! ## `prop:cmsecond` -/

/-- Explicit finite data for the second Cohen--Macaulay example
`<77,193,198,202,205> ∪ [539,∞)`. -/
structure CmSecondData (S : NS) : Prop where
  m : S.mult = 77
  c : S.conductor = 539
  q : S.q = 7
  rho : S.rho = 0
  e : S.embeddingDim = 47
  n : S.Pleft.card = 5
  L : S.L.card = 47
  dq : S.dq = 35
  t : Paper16.type S = 62
  W0 : S.W0 = -10
  W : S.W = 1670
  cm : Paper17.IsCMTangent S
  h0 : hIncrement S 0 = 1
  h1 : hIncrement S 1 = 46
  h2 : hIncrement S 2 = 10
  h3 : hIncrement S 3 = 20

/-- **Paper 17, `prop:cmsecond`** (conditional on the explicit finite data). -/
theorem prop_cmsecond (S : NS) (h : CmSecondData S) :
    S.mult = 77 ∧ S.conductor = 539 ∧ S.q = 7 ∧ S.rho = 0 ∧
    S.embeddingDim = 47 ∧ S.Pleft.card = 5 ∧ S.L.card = 47 ∧ S.dq = 35 ∧
    Paper16.type S = 62 ∧ S.W0 = -10 ∧ S.W = 1670 ∧
    Paper17.IsCMTangent S ∧ hIncrement S 0 = 1 ∧ hIncrement S 1 = 46 ∧
    hIncrement S 2 = 10 ∧ hIncrement S 3 = 20 := by
  exact ⟨h.m, h.c, h.q, h.rho, h.e, h.n, h.L, h.dq, h.t, h.W0, h.W,
    h.cm, h.h0, h.h1, h.h2, h.h3⟩

/-! ## `cor:compressedbetti` -/

/-- **Paper 17, `cor:compressedbetti`**: the Eliahou--Kervaire Betti formula
for `k[Y]/(Y)^d` with `d = 2` and `d = q`, deduced from the explicit recalled
Eliahou--Kervaire hypothesis. -/
theorem cor_compressedbetti (K : Type*) [Field K]
    (hEK : Paper17EF.EliahouKervaireForPowers K) {s q : ℕ} (hq : 2 ≤ q)
    {β1 βq : ℕ → ℕ}
    (hres1 : Paper17EF.HasMinimalFreeResolution K s 2 β1)
    (hresq : Paper17EF.HasMinimalFreeResolution K s q βq) :
    Paper17EF.EFBettiFormula s 2 β1 ∧ Paper17EF.EFBettiFormula s q βq := by
  exact ⟨Paper17EF.efbetti_of_eliahouKervaire K hEK (by norm_num) hres1,
    Paper17EF.efbetti_of_eliahouKervaire K hEK (by omega) hresq⟩

/-! ## `thm:S11S12` and `thm:S12` -/

/-- **Paper 17, `thm:S11S12`** (conditional on the explicit finite data). -/
theorem thm_S11S12 (S : NS) (h : S11Data S) :
    S.q = 11 ∧ S.Pleft.card = 10 ∧ S.mult = 1000 ∧ S.conductor = 10999 ∧
    S.rho = 1 ∧ S.embeddingDim = 931 ∧ S.W0 = 3112 ∧ S.p 1 = 4 ∧ S.p 2 = 6 ∧
    (∀ j, 3 ≤ j → j ≤ 10 → S.p j = 0) ∧
    HilbertList S 1 [1, 3, 3, 3] ∧ HilbertList S 2 [1, 9, 6, 4] ∧
    HilbertList S 11 [1, 9, 17, 19, 15, 15, 3] ∧
    ¬ CompressedHilbert S 1 2 ∧ ¬ CompressedHilbert S 2 11 := by
  have hnc := S11_noncompressed S h
  exact ⟨h.q, h.n, h.m, h.c, h.rho, h.e, h.W0, h.p1, h.p2, h.prest,
    h.Q1, h.Q2, h.Q11, hnc.1, hnc.2⟩

/-- **Paper 17, `thm:S12`** (conditional on the explicit finite data). -/
theorem thm_S12 (S : NS) (h : S12Data S) :
    S.q = 12 ∧ S.Pleft.card = 12 ∧ S.mult = 1000 ∧ S.conductor = 11999 ∧
    S.rho = 1 ∧ S.W0 = 5209 ∧ S.p 1 = 4 ∧ S.p 2 = 8 ∧
    (∀ j, 3 ≤ j → j ≤ 11 → S.p j = 0) ∧
    HilbertList S 1 [1, 3, 3, 3] ∧ HilbertList S 2 [1, 11, 6, 3] ∧
    HilbertList S 12 [1, 11, 20, 20, 17, 17, 17] ∧
    ¬ CompressedHilbert S 1 2 ∧ ¬ CompressedHilbert S 2 12 ∧
    ¬ CompressedHilbert S 12 12 := by
  have hnc := S12_noncompressed S h
  exact ⟨h.q, h.n, h.m, h.c, h.rho, h.W0, h.p1, h.p2, h.prest,
    h.Q1, h.Q2, h.Q12, hnc.1, hnc.2.1, hnc.2.2⟩

/-! ## `prop:concnotcompressed` -/

/-- Explicit finite data for the three depth-five concentrated examples. -/
structure ConcNotCompressedData where
  S20 : NS
  S20_q : S20.q = 5
  S20_H : HilbertList S20 5 [1, 1, 1, 1, 1, 1, 0]
  S21 : NS
  S21_q : S21.q = 5
  S21_H : HilbertList S21 5 [1, 2, 2, 2, 2, 2, 0]
  S23 : NS
  S23_q : S23.q = 5
  S23_H : HilbertList S23 5 [1, 2, 3, 3, 3, 3, 0]

/-- **Paper 17, `prop:concnotcompressed`** (non-compression part, conditional
on the explicit finite data). -/
theorem prop_concnotcompressed (h : ConcNotCompressedData) :
    (∃ S : NS, S.q = 5 ∧ HilbertList S 5 [1, 1, 1, 1, 1, 1, 0] ∧
      ¬ CompressedHilbert S 5 5) ∧
    (∃ S : NS, S.q = 5 ∧ HilbertList S 5 [1, 2, 2, 2, 2, 2, 0] ∧
      ¬ CompressedHilbert S 5 5) ∧
    (∃ S : NS, S.q = 5 ∧ HilbertList S 5 [1, 2, 3, 3, 3, 3, 0] ∧
      ¬ CompressedHilbert S 5 5) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨h.S20, h.S20_q, h.S20_H, ?_⟩
    apply not_compressedHilbert_of_degree_ne h.S20 (w := 5) (d := 5) (r := 5)
    have hh := h.S20_H 5
    simp only [List.getD, if_pos] at hh
    rw [hh]
    norm_num
  · refine ⟨h.S21, h.S21_q, h.S21_H, ?_⟩
    apply not_compressedHilbert_of_degree_ne h.S21 (w := 5) (d := 5) (r := 5)
    have hh := h.S21_H 5
    simp only [List.getD, if_pos] at hh
    rw [hh]
    norm_num
  · refine ⟨h.S23, h.S23_q, h.S23_H, ?_⟩
    apply not_compressedHilbert_of_degree_ne h.S23 (w := 5) (d := 5) (r := 5)
    have hh := h.S23_H 5
    simp only [List.getD, if_pos] at hh
    rw [hh]
    norm_num

/-! ## `thm:q13extremal` -/

/-- The nine depth-thirteen extremal profiles of the paper. -/
abbrev q13Profiles : Finset (ℕ × ℕ) :=
  {(1, 2), (2, 2), (2, 3), (2, 4), (4, 3), (4, 4), (4, 5), (5, 7), (12, 1)}

/-- Explicit finite data for the nine depth-thirteen realizations. -/
structure Q13FamilyData where
  S : ℕ → ℕ → NS
  m : ∀ p1 p2, (p1, p2) ∈ q13Profiles → (S p1 p2).mult = 1000
  c : ∀ p1 p2, (p1, p2) ∈ q13Profiles → (S p1 p2).conductor = 12999
  q : ∀ p1 p2, (p1, p2) ∈ q13Profiles → (S p1 p2).q = 13
  rho : ∀ p1 p2, (p1, p2) ∈ q13Profiles → (S p1 p2).rho = 1
  n : ∀ p1 p2, (p1, p2) ∈ q13Profiles →
    (S p1 p2).Pleft.card = p1 + p2
  p1 : ∀ p1 p2, (p1, p2) ∈ q13Profiles → (S p1 p2).p 1 = p1
  p2 : ∀ p1 p2, (p1, p2) ∈ q13Profiles → (S p1 p2).p 2 = p2
  prest : ∀ p1 p2, (p1, p2) ∈ q13Profiles →
    ∀ j, 3 ≤ j → j ≤ 12 → (S p1 p2).p j = 0
  noncomp2 : ∀ p1 p2, (p1, p2) ∈ q13Profiles → ¬ CompressedHilbert (S p1 p2) 2 13
  noncomp13 : ∀ p1 p2, (p1, p2) ∈ q13Profiles → ¬ CompressedHilbert (S p1 p2) 13 13
  noncomp1 : ∀ p1 p2, (p1, p2) ∈ q13Profiles → 4 ≤ p1 + p2 →
    ¬ CompressedHilbert (S p1 p2) 1 2

/-- **Paper 17, `thm:q13extremal`** (conditional on the explicit finite data;
the table's four rows `(4,3),(4,4),(4,5),(5,7)` have a generator-formula
erratum recorded in `verify_finite17.py`). -/
theorem thm_q13extremal (h : Q13FamilyData) :
    ∀ p1 p2, (p1, p2) ∈ q13Profiles →
      let S := h.S p1 p2
      S.mult = 1000 ∧ S.conductor = 12999 ∧ S.q = 13 ∧ S.rho = 1 ∧
      S.Pleft.card = p1 + p2 ∧ S.p 1 = p1 ∧ S.p 2 = p2 ∧
      (∀ j, 3 ≤ j → j ≤ 12 → S.p j = 0) ∧
      ¬ CompressedHilbert S 2 13 ∧ ¬ CompressedHilbert S 13 13 ∧
      (4 ≤ p1 + p2 → ¬ CompressedHilbert S 1 2) := by
  intro p1 p2 hp
  dsimp only
  exact ⟨h.m p1 p2 hp, h.c p1 p2 hp, h.q p1 p2 hp, h.rho p1 p2 hp,
    h.n p1 p2 hp, h.p1 p1 p2 hp, h.p2 p1 p2 hp, h.prest p1 p2 hp,
    h.noncomp2 p1 p2 hp, h.noncomp13 p1 p2 hp, h.noncomp1 p1 p2 hp⟩

/-! ## `thm:delgado` and `prop:delgadoquotients` -/

/-- **Paper 17, `thm:delgado`** (conditional on the explicit data of the
Delgado family, i.e. the fields of `DelgadoData`). -/
theorem thm_delgado (S : NS) {R : ℕ} (hR : 2 ≤ R) (h : DelgadoData S R) :
    S.q = 2 * R ∧ S.mult = R ^ 2 + 4 * R + 2 ∧ S.rho = 0 ∧
    S.Pleft.card = 3 ∧ Concentrated S ∧ S.W0 = -(R.choose 2 : ℤ) ∧
    0 < S.W ∧
    (∀ i, 1 ≤ i → i ≤ R → Paper30.beta S (2 * i - 1) i = i + 1) ∧
    Paper30.beta S (2 * R) (R + 1) = R + 2 ∧
    (∀ j r, (∀ i, 1 ≤ i → i ≤ R → (j, r) ≠ (2 * i - 1, i)) →
      (j ≠ 2 * R ∨ r ≠ R + 1) → Paper30.beta S j r = 0) := by
  exact ⟨h.q, h.m, h.rho, h.n, h.conc, h.W0, h.Wpos, h.beta_low, h.beta_top,
    h.beta_zero⟩

/-- **Paper 17, `prop:delgadoquotients`** (conditional on the explicit data). -/
theorem prop_delgadoquotients (S : NS) {R : ℕ} (hR : 2 ≤ R) (h : DelgadoData S R) :
    (∀ r, hilbertQ S 1 r = if r < 2 then r + 1 else 0) ∧
    (∀ w, 2 ≤ w → w ≤ 2 * R → ∀ r, hilbertQ S w r =
      if w < R then (if r < w + 1 then r + 1 else 0)
      else (if r < R + 2 then r + 1 else 0)) ∧
    (3 ≤ R → ¬ H1At S 3) ∧ H2 S ∧
    (3 ≤ R → ∀ w, 2 ≤ w → w ≤ 2 * R → ¬ CompressedHilbert S w (2 * R)) ∧
    (R = 2 → ∀ w, 2 ≤ w → w ≤ 4 →
      CompressedHilbert S 1 2 ∧ CompressedHilbert S w 4) := by
  refine ⟨h.Q1, h.Qw, ?_, delgado_H2_of_data S h, ?_, ?_⟩
  · intro h3
    exact delgado_not_H1At_three_of_data S h3 h
  · intro h3 w hw hwq
    exact delgado_noncompressed_of_data S h3 h w hw hwq
  · intro hR2 w hw hwq
    subst hR2
    exact delgado_compressed_R_two_of_data S h w hw hwq

/-! ## `prop:oddwitness` -/

/-- Explicit finite data for the odd-depth witness `<32,50,51> ∪ [224,∞)`. -/
structure OddWitnessData (S : NS) : Prop where
  m : S.mult = 32
  c : S.conductor = 224
  q : S.q = 7
  rho : S.rho = 0
  n : S.Pleft.card = 3
  L : S.L.card = 48
  dq : S.dq = 21
  pq : S.p S.q = 11
  e : S.embeddingDim = 14
  W0 : S.W0 = -3
  W : S.W = 448
  t : Paper16.type S = 17
  alpha : ∀ i, S.alpha i =
    (match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 0 | 6 => 5 | 7 => 6 | _ => 0)
  beta11 : Paper30.beta S 1 1 = 2
  beta32 : Paper30.beta S 3 2 = 3
  beta43 : Paper30.beta S 4 3 = 4
  beta64 : Paper30.beta S 6 4 = 5
  beta75 : Paper30.beta S 7 5 = 6
  H1fail : ¬ H1At S 4
  H2 : H2 S
  noncomp : ∀ w, 2 ≤ w → w ≤ 7 → ¬ CompressedHilbert S w 7

/-- **Paper 17, `prop:oddwitness`** (conditional on the explicit finite data). -/
theorem prop_oddwitness (S : NS) (h : OddWitnessData S) :
    S.mult = 32 ∧ S.conductor = 224 ∧ S.q = 7 ∧ S.rho = 0 ∧
    S.Pleft.card = 3 ∧ S.L.card = 48 ∧ S.dq = 21 ∧ S.p S.q = 11 ∧
    S.embeddingDim = 14 ∧ S.W0 = -3 ∧ S.W = 448 ∧ Paper16.type S = 17 ∧
    (∀ i, S.alpha i =
      (match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 0 | 6 => 5 | 7 => 6 | _ => 0)) ∧
    Paper30.beta S 1 1 = 2 ∧ Paper30.beta S 3 2 = 3 ∧
    Paper30.beta S 4 3 = 4 ∧ Paper30.beta S 6 4 = 5 ∧
    Paper30.beta S 7 5 = 6 ∧ ¬ H1At S 4 ∧ H2 S ∧
    (∀ w, 2 ≤ w → w ≤ 7 → ¬ CompressedHilbert S w 7) := by
  exact ⟨h.m, h.c, h.q, h.rho, h.n, h.L, h.dq, h.pq, h.e, h.W0, h.W, h.t,
    h.alpha, h.beta11, h.beta32, h.beta43, h.beta64, h.beta75,
    h.H1fail, h.H2, h.noncomp⟩

/-! ## `prop:compressedexamples` -/

/-- Explicit finite data for the nine compressed examples. -/
structure CompressedExamplesData where
  S : Fin 9 → NS
  q : Fin 9 → ℕ
  qvals : ∀ i, q i = if i.1 < 5 then 4 else 5
  h1h2 : ∀ i, H1 (S i) ∧ H2 (S i)
  compressed : ∀ i, CompressedHilbert (S i) 1 2 ∧
    CompressedHilbert (S i) 2 (q i) ∧ CompressedHilbert (S i) (q i) (q i)

/-- **Paper 17, `prop:compressedexamples`** (conditional on the explicit data
of the nine examples). -/
theorem prop_compressedexamples (h : CompressedExamplesData) :
    ∃ (S : Fin 9 → NS) (q : Fin 9 → ℕ),
      (∀ i, q i = if i.1 < 5 then 4 else 5) ∧
      (∀ i, H1 (S i) ∧ H2 (S i)) ∧
      (∀ i, CompressedHilbert (S i) 1 2 ∧
        CompressedHilbert (S i) 2 (q i) ∧ CompressedHilbert (S i) (q i) (q i)) :=
  ⟨h.S, h.q, h.qvals, h.h1h2, h.compressed⟩

/-! ## `prop:conversefalse` -/

/-- Explicit finite data for the four witnesses of `prop:conversefalse`. -/
structure ConverseFalseData where
  S1 : NS
  q1 : S1.q = 4
  t1 : Paper16.type S1 = (S1.Xlevel S1.q).card
  W01 : S1.W0 = 0
  S2 : NS
  q2 : S2.q = 5
  t2 : Paper16.type S2 = (S2.Xlevel S2.q).card
  n2 : S2.Pleft.card = 3
  a2 : S2.alpha S2.q = 5
  W02 : S2.W0 = 8
  S4 : NS
  q4 : S4.q = 4
  n4 : S4.Pleft.card = 8
  a4 : S4.alpha S4.q = 9
  t4 : Paper16.type S4 = 11
  X4 : (S4.Xlevel S4.q).card = 9
  W04 : S4.W0 = 143

/-- **Paper 17, `prop:conversefalse`** (conditional on the explicit finite
data of the four witnesses). -/
theorem prop_conversefalse (h : ConverseFalseData) :
    (∃ S : NS, S.q = 4 ∧ Paper16.type S = (S.Xlevel S.q).card ∧ ¬ S.W0 < 0) ∧
    (∃ S : NS, S.q = 5 ∧ Paper16.type S = (S.Xlevel S.q).card ∧
      S.Pleft.card + 1 ≤ S.alpha S.q ∧ 0 < S.W0) ∧
    (∃ S : NS, S.q = 4 ∧ S.Pleft.card + 1 ≤ S.alpha S.q ∧
      Paper16.type S ≠ (S.Xlevel S.q).card) := by
  refine ⟨⟨h.S1, h.q1, h.t1, ?_⟩, ⟨h.S2, h.q2, h.t2, ?_, ?_⟩,
    ⟨h.S4, h.q4, ?_, ?_⟩⟩
  · rw [h.W01]
    norm_num
  · rw [h.n2, h.a2]
    norm_num
  · rw [h.W02]
    norm_num
  · rw [h.n4, h.a4]
  · rw [h.t4, h.X4]
    norm_num

/-! ## `prop:incidencefalse` -/

/-- Explicit finite data for the three depth-two incidence witnesses. -/
structure IncidenceFalseData where
  S1 : NS
  q1 : S1.q = 2
  W01 : S1.W0 = 14
  mu1 : Paper16.muHat (P := Paper16.QType S1) = -15
  S4 : NS
  q4 : S4.q = 2
  W04 : S4.W0 = 14
  mu4 : Paper16.muHat (P := Paper16.QType S4) = -14
  S5 : NS
  q5 : S5.q = 2
  W05 : S5.W0 = 2
  mu5 : Paper16.muHat (P := Paper16.QType S5) = -1

/-- **Paper 17, `prop:incidencefalse`** (conditional on the explicit finite
data of the three witnesses). -/
theorem prop_incidencefalse (h : IncidenceFalseData) :
    (∃ S : NS, S.q = 2 ∧ S.W0 = 14 ∧
      Paper16.muHat (P := Paper16.QType S) = -15 ∧
      S.W0 + Paper16.muHat (P := Paper16.QType S) = -1) ∧
    (∃ S : NS, S.q = 2 ∧ S.W0 = 14 ∧
      Paper16.muHat (P := Paper16.QType S) = -14 ∧
      S.W0 + Paper16.muHat (P := Paper16.QType S) = 0 ∧ S.W0 ≠ 0) ∧
    (∃ S : NS, S.q = 2 ∧ S.W0 = 2 ∧
      Paper16.muHat (P := Paper16.QType S) = -1) := by
  refine ⟨⟨h.S1, h.q1, h.W01, h.mu1, ?_⟩,
    ⟨h.S4, h.q4, h.W04, h.mu4, ?_, ?_⟩, ⟨h.S5, h.q5, h.W05, h.mu5⟩⟩
  · rw [h.W01, h.mu1]
    norm_num
  · rw [h.W04, h.mu4]
    norm_num
  · rw [h.W04]
    norm_num

end

end Paper17Remaining
end NumericalSemigroup

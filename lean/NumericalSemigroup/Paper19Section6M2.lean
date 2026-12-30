import NumericalSemigroup.Paper16GraphLabels
import NumericalSemigroup.Paper16GraphBounds
import NumericalSemigroup.Paper31Core

/-!
# Paper 19, Section 6: the cases `K = 5, 6, 7, 8`

This module formalizes the statements of Section 6 of
`papers/wilf-graph-type.tex` (version 7):
`prop:residuebound`, `thm:K5all`, `thm:K6`, `thm:K7`, `thm:K7all`, `thm:K8`.

The residue bound is unconditional.  The finite classifications are stated
with explicit certificate predicates `K5FiniteCensus`, `K6FiniteCensus`,
`K7RangeCensus`, `K7m38Census` and `K8FiniteCensus`, which are checked by the
standalone exact scripts in `.ultramath/smy9rbwnx/m2/work/`.  They are
hypotheses of the corresponding theorems, never axioms.
-/

open Finset

namespace NumericalSemigroup
namespace Paper19
namespace Sec6

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Graph size `K` and the residue bound -/

/-- `K(S) = |V(G(S))|`, the number of vertices of Eliahou's graph. -/
def K (S : NS) : ℕ := S.eliahouVertices.card

/-- `d(S) = |X ∩ D|`, the number of decomposable nonzero Apéry elements. -/
def d (S : NS) : ℕ := S.decomposableApery.card

/-- The graph--type identity `K(S) = m - 1 - t(S)`. -/
theorem K_eq_mult_sub_one_sub_type (S : NS) :
    K S = S.mult - 1 - Paper16.type S :=
  (Paper16.thm_vertices S).2

/-- `d(S) = m - e(S)`. -/
theorem d_eq_mult_sub_embeddingDim (S : NS) :
    d S = S.mult - S.embeddingDim := by
  unfold d
  rw [Paper16.decomposableApery_eq_XcapD]
  exact Paper32.XcapD_card S

/-- Restricted pair-sum residues modulo `m` of a finite set `R` of residues:
the distinct nonzero residues among `r₁ + r₂ (mod m)` with `r₁ ≤ r₂` in `R`. -/
def restrictedResidues (m : ℕ) (R : Finset ℕ) : Finset ℕ :=
  ((((R.product R).filter (fun p => p.1 ≤ p.2)).image
      (fun p => (p.1 + p.2) % m)).erase 0)

/-- The family of `K`-element subsets of `ℤ/mℤ`, represented by
`{0, 1, …, m-1}`. -/
def residueSubsets (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range m).powersetCard k

/-- `β(m,K)`: the largest number of distinct nonzero residues modulo `m`
among the `K(K+1)/2` restricted sums `R_i + R_j` (`1 ≤ i ≤ j ≤ K`) of a
`K`-subset `R ⊂ ℤ/mℤ`, as printed in `prop:residuebound`. -/
def beta (m k : ℕ) : ℕ :=
  (residueSubsets m k).sup (fun R => (restrictedResidues m R).card)

/-- Two Apéry elements in the same residue class modulo `m` are equal. -/
lemma apery_eq_of_mod_eq {S : NS} {x y : ℕ}
    (hx : x ∈ S.apery) (hy : y ∈ S.apery)
    (hmod : x % S.mult = y % S.mult) : x = y := by
  have hx' := S.eq_aperyRep_of_mem_apery hx
  have hy' := S.eq_aperyRep_of_mem_apery hy
  let rx : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  let ry : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
  have hr : rx = ry := Fin.ext hmod
  calc
    x = S.aperyRep rx := hx'
    _ = S.aperyRep ry := by rw [hr]
    _ = y := hy'.symm

/-- A nonzero Apéry element has nonzero residue modulo `m`. -/
lemma apery_mod_ne_zero {S : NS} {x : ℕ}
    (hx : x ∈ S.apery) (hx0 : x ≠ 0) : x % S.mult ≠ 0 := by
  intro hmod0
  have hxap := (S.mem_apery).1 hx
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
  have hmpos : 0 < S.mult := S.mult_pos
  have hmul : S.mult * (x / S.mult) = x := by
    have h := Nat.div_add_mod x S.mult
    rw [hmod0, add_zero] at h
    exact h
  have hdivpos : 0 < x / S.mult := by
    by_contra h
    have hzero : x / S.mult = 0 := Nat.eq_zero_of_not_pos h
    have hzero' : x = 0 := by
      rw [← hmul, hzero, Nat.mul_zero]
    exact hx0 hzero'
  have hge : S.mult ≤ x := by
    rw [← hmul]
    exact Nat.le_mul_of_pos_right S.mult hdivpos
  have hk : x / S.mult = (x / S.mult - 1) + 1 :=
    (Nat.sub_add_cancel hdivpos).symm
  have hmul_sub : S.mult * (x / S.mult - 1) + S.mult = x := by
    calc
      S.mult * (x / S.mult - 1) + S.mult
          = S.mult * ((x / S.mult - 1) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
      _ = S.mult * (x / S.mult) := by rw [← hk]
      _ = x := hmul
  have hsubmem : x - S.mult ∈ S := by
    have hsub : x - S.mult = S.mult * (x / S.mult - 1) := by omega
    rw [hsub, Nat.mul_comm]
    exact S.mul_mult_mem (x / S.mult - 1)
  rcases hxap.2 with hlt | hnot
  · exact (Nat.not_lt_of_ge hge) hlt
  · exact hnot hsubmem

/-! ### Membership in the restricted residue set -/

lemma mem_restrictedResidues {m : ℕ} {R : Finset ℕ} {z : ℕ} :
    z ∈ restrictedResidues m R ↔
      z ≠ 0 ∧ ∃ r ∈ R, ∃ s ∈ R, r ≤ s ∧ (r + s) % m = z := by
  unfold restrictedResidues
  rw [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hz, p, hp, hpz⟩
    have hp' := Finset.mem_filter.mp hp
    have hpp := Finset.mem_product.mp hp'.1
    exact ⟨hz, p.1, hpp.1, p.2, hpp.2, hp'.2, hpz⟩
  · rintro ⟨hz, r, hr, s, hs, hrs, hsum⟩
    refine ⟨hz, (r, s), ?_, hsum⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hs⟩, hrs⟩

/-- The residue map `x ↦ x % m` is injective on any subset of `Ap(S,m)`. -/
lemma image_mod_card_of_apery_subset (S : NS) {A : Finset ℕ}
    (hA : ∀ x ∈ A, x ∈ S.apery) :
    (A.image (fun x => x % S.mult)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hmod
  exact apery_eq_of_mod_eq (hA x hx) (hA y hy) hmod

/-- The residues of the vertices of `G(S)` form a `K(S)`-subset of the
nonzero residues modulo `m`. -/
lemma vertexResidues_mem_residueSubsets (S : NS) :
    (S.eliahouVertices.image (fun x => x % S.mult)) ∈
      residueSubsets S.mult (K S) := by
  rw [residueSubsets, Finset.mem_powersetCard]
  constructor
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    -- Every residue modulo `m` lies in `{0, …, m-1}`.
    exact Finset.mem_range.mpr (Nat.mod_lt x S.mult_pos)
  · exact image_mod_card_of_apery_subset S (fun x hx => (Finset.mem_filter.mp hx).1)

/-- The residues of `X ∩ D` are contained in the restricted pair-sum residues
of the vertex residues. -/
lemma decomposableResidues_subset_restrictedResidues (S : NS) :
    (S.decomposableApery.image (fun x => x % S.mult)) ⊆
      restrictedResidues S.mult
        (S.eliahouVertices.image (fun x => x % S.mult)) := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  have hwdec : w ∈ S.decomposableApery := hw
  have hwmem := Finset.mem_filter.mp (show w ∈ S.apery.filter S.IsDecomposable from hwdec)
  have hwap : w ∈ S.apery := hwmem.1
  have hw0 : w ≠ 0 := by
    rcases hwmem.2 with ⟨a, ha, hap, b, hb, hbp, hsum⟩
    omega
  have hwmodne : w % S.mult ≠ 0 := apery_mod_ne_zero hwap hw0
  have hwimg : w ∈ S.eliahouEdges.image (fun p => p.1 + p.2) := by
    rw [NS.image_weight_eliahouEdges]
    exact hwdec
  rcases Finset.mem_image.mp hwimg with ⟨p, hp, hpw⟩
  have hp' := NS.mem_schurPairs.mp hp
  obtain ⟨hp1ap, hp10, hp2ap, hp20, hple, hsumap⟩ := hp'
  have hv1 : p.1 ∈ S.eliahouVertices := by
    unfold NS.eliahouVertices
    exact Finset.mem_filter.mpr ⟨hp1ap, hp10, p.2, hp2ap, hp20, by rwa [hpw]⟩
  have hv2 : p.2 ∈ S.eliahouVertices := by
    unfold NS.eliahouVertices
    exact Finset.mem_filter.mpr ⟨hp2ap, hp20, p.1, hp1ap, hp10,
      by simpa [Nat.add_comm] using hsumap⟩
  let r := p.1 % S.mult
  let s := p.2 % S.mult
  have hsumres : (r + s) % S.mult = w % S.mult := by
    have h : w % S.mult = (r + s) % S.mult := by
      dsimp [r, s]
      rw [← hpw, Nat.add_mod]
    exact h.symm
  have hr : r ∈ S.eliahouVertices.image (fun x => x % S.mult) :=
    Finset.mem_image.mpr ⟨p.1, hv1, rfl⟩
  have hs : s ∈ S.eliahouVertices.image (fun x => x % S.mult) :=
    Finset.mem_image.mpr ⟨p.2, hv2, rfl⟩
  rw [mem_restrictedResidues]
  refine ⟨hwmodne, ?_⟩
  rcases le_total r s with hrs | hsr
  · exact ⟨r, hr, s, hs, hrs, hsumres⟩
  · refine ⟨s, hs, r, hr, hsr, ?_⟩
    rw [Nat.add_comm]
    exact hsumres

/-- **Proposition `prop:residuebound`**: the number of decomposable nonzero
Apéry elements is bounded by the maximum number `β(m,K)` of distinct nonzero
restricted pair-sum residues of a `K`-subset of the nonzero residues. -/
theorem prop_residuebound (S : NS) :
    d S ≤ beta S.mult (K S) := by
  have hcardD : (S.decomposableApery.image (fun x => x % S.mult)).card = d S := by
    unfold d
    apply image_mod_card_of_apery_subset
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hsub := decomposableResidues_subset_restrictedResidues S
  have hle1 : d S ≤ (restrictedResidues S.mult
      (S.eliahouVertices.image (fun x => x % S.mult))).card := by
    rw [← hcardD]
    exact Finset.card_le_card hsub
  have hmem := vertexResidues_mem_residueSubsets S
  have hle2 : (restrictedResidues S.mult
      (S.eliahouVertices.image (fun x => x % S.mult))).card ≤ beta S.mult (K S) := by
    unfold beta
    exact Finset.le_sup (f := fun R : Finset ℕ => (restrictedResidues S.mult R).card) hmem
  exact Nat.le_trans hle1 hle2


/-! ## Edges of the Eliahou graph and the high-type criterion -/

/-- Loop edges inject into the vertex set. -/
lemma eliahouLambda_le_vertices (S : NS) :
    S.eliahouLambda ≤ S.eliahouVertices.card := by
  unfold NS.eliahouLambda NS.eliahouLoops
  let L := S.eliahouEdges.filter (fun p => p.1 = p.2)
  let f : ℕ × ℕ → ℕ := fun p => p.1
  have hsub : L.image f ⊆ S.eliahouVertices := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_filter.mp hp
    have hsch := NS.mem_schurPairs.mp hp'.1
    obtain ⟨hp1ap, hp10, hp2ap, hp20, hple, hsumap⟩ := hsch
    have hdiag : p.2 = p.1 := hp'.2.symm
    rw [hdiag] at hsumap hp20
    unfold NS.eliahouVertices
    exact Finset.mem_filter.mpr ⟨hp1ap, hp10, p.1, hp1ap, hp10, hsumap⟩
  have hinj : Set.InjOn f ↑L := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, L, Finset.mem_filter] at hp hq
    have hdiagp : p.1 = p.2 := hp.2
    have hdiagq : q.1 = q.2 := hq.2
    dsimp [f] at hpq
    apply Prod.ext
    · exact hpq
    · rw [← hdiagp, ← hdiagq]
      exact hpq
  calc
    L.card = (L.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.eliahouVertices.card := Finset.card_le_card hsub

/-- A loopy graph on `K` vertices has at most `K(K+1)/2` edges. -/
lemma card_eliahouEdges_le_K_mul_succ (S : NS) :
    S.eliahouEdges.card ≤ K S * (K S + 1) / 2 := by
  have htrue : S.eliahouTrueEdges.card ≤ Nat.choose (K S) 2 := by
    unfold K
    exact Paper16.card_trueEdges_le_choose S
  have hloop : S.eliahouLambda ≤ K S := by
    unfold K
    exact eliahouLambda_le_vertices S
  have hsplit := NS.card_trueEdges_add_lambda S
  have hchoose : Nat.choose (K S) 2 = K S * (K S - 1) / 2 :=
    Nat.choose_two_right (K S)
  have harith : K S * (K S - 1) / 2 + K S = K S * (K S + 1) / 2 := by
    by_cases hk0 : K S = 0
    · simp [hk0]
    · have hk1 : 1 ≤ K S := Nat.one_le_iff_ne_zero.mpr hk0
      have hprod : K S * (K S + 1) = K S * (K S - 1) + 2 * K S := by
        calc
          K S * (K S + 1) = K S * ((K S - 1) + 2) := by
            congr 1
            omega
          _ = K S * (K S - 1) + K S * 2 := by rw [Nat.mul_add]
          _ = K S * (K S - 1) + 2 * K S := by rw [Nat.mul_comm (K S) 2]
      rw [hprod, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

/-- **Theorem `thm:hightype`** in integer form: if `4m ≥ 3K(K+1)`, then
`W(S) ≥ 0`, conditional on Eliahou's embedding-dimension theorem. -/
theorem thm_hightype (hE : Paper31.RecEliahou) (S : NS)
    (hm : 3 * K S * (K S + 1) ≤ 4 * S.mult) : 0 ≤ S.W := by
  have hEcard : S.eliahouEdges.card ≤ K S * (K S + 1) / 2 :=
    card_eliahouEdges_le_K_mul_succ S
  have hDle : d S ≤ K S * (K S + 1) / 2 :=
    Nat.le_trans (by unfold d; exact NS.card_decomposableApery_le_card_edges S) hEcard
  have hEeq : S.embeddingDim + d S = S.mult := by
    have hge := Paper32.embeddingDim_le_mult S
    rw [d_eq_mult_sub_embeddingDim]
    omega
  have h2d : 2 * d S ≤ K S * (K S + 1) := by
    have h2 : 2 * (K S * (K S + 1) / 2) = K S * (K S + 1) := by
      have heven : 2 ∣ K S * (K S + 1) := by
        rcases Nat.even_or_odd (K S) with he | ho
        · rw [even_iff_two_dvd] at he
          exact dvd_mul_of_dvd_left he (K S + 1)
        · have hev : Even (K S + 1) := ho.add_one
          rw [even_iff_two_dvd] at hev
          exact dvd_mul_of_dvd_right hev (K S)
      rw [Nat.mul_div_cancel' heven]
    omega
  have hmA : 3 * (K S * (K S + 1)) ≤ 4 * S.mult := by
    rw [Nat.mul_assoc] at hm
    exact hm
  have h6 : 6 * d S ≤ 4 * S.mult := by omega
  have h3 : 3 * d S ≤ 2 * S.mult := by omega
  have hege : 3 * S.embeddingDim ≥ S.mult := by omega
  exact hE S hege

/-- Paper's literal ceiling form of `thm:hightype`:
`m ≥ ⌈3K(K+1)/4⌉` implies `W(S) ≥ 0`. -/
theorem thm_hightype_ceil (hE : Paper31.RecEliahou) (S : NS)
    (hm : (3 * K S * (K S + 1) + 3) / 4 ≤ S.mult) : 0 ≤ S.W := by
  apply thm_hightype hE S
  have hle := (Nat.div_le_iff_le_mul (k := 4) (x := 3 * K S * (K S + 1) + 3)
    (y := S.mult) (by norm_num)).mp hm
  omega

/-- Contrapositive residue-bound consequence: if `β(m,K) ≤ ⌊2m/3⌋`, then
every semigroup with `K(S)=K` satisfies `W ≥ 0`, conditional on Eliahou. -/
theorem W_nonneg_of_beta_le (hE : Paper31.RecEliahou) (S : NS)
    (hbeta : beta S.mult (K S) ≤ 2 * S.mult / 3) : 0 ≤ S.W := by
  by_contra hnot
  have hW : S.W < 0 := lt_of_not_ge hnot
  have h3e : 3 * S.embeddingDim < S.mult := hE.three_mul_lt hW
  have hd : d S = S.mult - S.embeddingDim := d_eq_mult_sub_embeddingDim S
  have hge : S.embeddingDim ≤ S.mult := Paper32.embeddingDim_le_mult S
  have hdgt : 2 * S.mult < 3 * d S := by omega
  have hle : d S ≤ beta S.mult (K S) := prop_residuebound S
  have hle3 : 3 * d S ≤ 3 * beta S.mult (K S) := by omega
  have hbetamul : 3 * beta S.mult (K S) ≤ 2 * S.mult := by omega
  omega


/-! ## Finite census certificates and the `K = 5, 6, 7, 8` theorems -/

/-- Finite certificate for the `K = 5` range `m = 20,21,22` of `thm:K5all`.
Checked externally by the exact residue/linear-feasibility enumeration in
`work/verify_k5.py` (copied from the audited `smxxgnllr/m4` checker). -/
def K5FiniteCensus : Prop :=
  ∀ S : NS, K S = 5 → 20 ≤ S.mult → S.mult ≤ 22 → 0 ≤ S.W

/-- Finite certificate for `thm:K6`: the range `26 ≤ m ≤ 31` (the range
`m ≥ 32` is covered by `thm:hightype`).  Checked externally by the exact
residue/DFS enumeration in `work/verify_k6.py`. -/
def K6FiniteCensus : Prop :=
  ∀ S : NS, K S = 6 → 26 ≤ S.mult → S.mult ≤ 31 → 0 ≤ S.W

/-- Exact values `β(m,7)` for `m = 38,39,40,41`, checked by the exact C++
enumerator `work/beta7.cpp` (copied from the audited source). -/
def BetaK7Values : Prop :=
  beta 38 7 = 26 ∧ beta 39 7 = 26 ∧ beta 40 7 = 26 ∧ beta 41 7 = 26

/-- Finite certificate for the single multiplicity `m = 38` of `thm:K7`
(the `(m,d)=(38,26)` residue/DFS census in the paper). -/
def K7m38Census : Prop :=
  ∀ S : NS, K S = 7 → S.mult = 38 → 0 ≤ S.W

/-- Finite certificate for the range `20 ≤ m ≤ 37` of `thm:K7all`
(the 94 pairs / 60 DFS jobs recorded in the paper's range checks). -/
def K7RangeCensus : Prop :=
  ∀ S : NS, K S = 7 → 20 ≤ S.mult → S.mult ≤ 37 → 0 ≤ S.W

/-- Finite certificate for `thm:K8`: the range `44 ≤ m ≤ 53` (the range
`m ≥ 54` is covered by `thm:hightype`).  Checked externally by the exact
difference-bound/analytic/DFS scan in `work/verify_k8.py`. -/
def K8FiniteCensus : Prop :=
  ∀ S : NS, K S = 8 → 44 ≤ S.mult → S.mult ≤ 53 → 0 ≤ S.W

/-- Recalled `thm:eliahou1`: `e ≥ m/3` implies `W(S) ≥ 0`. -/
theorem thm_eliahou1 (hE : Paper31.RecEliahou) (S : NS)
    (hm : S.mult ≤ 3 * S.embeddingDim) : 0 ≤ S.W :=
  hE S hm

/-- Recalled `prop:kliem` (the multiplicity clause used here):
`m ≤ 19` implies `W(S) ≥ 0`. -/
theorem prop_kliem_mult_le_19 (hK : Paper31.RecKliem) (S : NS)
    (hm : S.mult ≤ 19) : 0 ≤ S.W :=
  hK S (Or.inr (Or.inr (Or.inr (Or.inr hm))))

/-- **Theorem `thm:K5all`**: every numerical semigroup with `K = 5` satisfies
`W(S) ≥ 0`, conditional on Kliem--Stump (`m ≤ 19`), Eliahou's theorem
(`e ≥ m/3`) and the exact finite census `K5FiniteCensus` (`m = 20,21,22`). -/
theorem thm_K5all (hKliem : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hK5 : K5FiniteCensus) (S : NS) (hK : K S = 5) : 0 ≤ S.W := by
  by_cases hm19 : S.mult ≤ 19
  · exact prop_kliem_mult_le_19 hKliem S hm19
  · by_cases hm22 : S.mult ≤ 22
    · exact hK5 S hK (by omega) hm22
    · apply thm_hightype_ceil hE S
      have hm23 : 23 ≤ S.mult := by omega
      rw [hK]
      norm_num
      exact hm23

/-- **Theorem `thm:K6`**: every numerical semigroup with `K = 6` and
`m ≥ 26` satisfies `W(S) ≥ 0`, conditional on Eliahou's theorem and the
exact finite census `K6FiniteCensus` (`26 ≤ m ≤ 31`). -/
theorem thm_K6 (hK6 : K6FiniteCensus) (hE : Paper31.RecEliahou) (S : NS)
    (hK : K S = 6) (hm : 26 ≤ S.mult) : 0 ≤ S.W := by
  by_cases hm31 : S.mult ≤ 31
  · exact hK6 S hK hm hm31
  · apply thm_hightype_ceil hE S
    have hm32 : 32 ≤ S.mult := by omega
    rw [hK]
    norm_num
    exact hm32

/-- **Theorem `thm:K7`**: every numerical semigroup with `K = 7` and
`m ≥ 38` satisfies `W(S) ≥ 0`, conditional on Eliahou's theorem, the exact
`β(m,7)` values for `m=38..41`, and the `m=38` finite census. -/
theorem thm_K7 (hbeta : BetaK7Values) (h38 : K7m38Census)
    (hE : Paper31.RecEliahou) (S : NS) (hK : K S = 7)
    (hm : 38 ≤ S.mult) : 0 ≤ S.W := by
  by_cases hm41 : S.mult ≤ 41
  · have hcases : S.mult = 38 ∨ S.mult = 39 ∨ S.mult = 40 ∨ S.mult = 41 := by omega
    rcases hcases with hm38 | hm39 | hm40 | hm41eq
    · exact h38 S hK hm38
    · apply W_nonneg_of_beta_le hE S
      rw [hK, hm39, hbeta.2.1]
    · apply W_nonneg_of_beta_le hE S
      rw [hK, hm40, hbeta.2.2.1]
    · apply W_nonneg_of_beta_le hE S
      rw [hK, hm41eq, hbeta.2.2.2]
      norm_num
  · apply thm_hightype_ceil hE S
    have hm42 : 42 ≤ S.mult := by omega
    rw [hK]
    norm_num
    exact hm42

/-- **Theorem `thm:K7all`**: every numerical semigroup with `K = 7` satisfies
`W(S) ≥ 0`, conditional on Kliem--Stump (`m ≤ 19`), Eliahou's theorem, the
`m ≥ 38` theorem `thm:K7`, and the range census `20 ≤ m ≤ 37`. -/
theorem thm_K7all (hKliem : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hbeta : BetaK7Values) (h38 : K7m38Census) (hrange : K7RangeCensus)
    (S : NS) (hK : K S = 7) : 0 ≤ S.W := by
  by_cases hm19 : S.mult ≤ 19
  · exact prop_kliem_mult_le_19 hKliem S hm19
  · by_cases hm37 : S.mult ≤ 37
    · exact hrange S hK (by omega) hm37
    · exact thm_K7 hbeta h38 hE S hK (by omega)

/-- **Theorem `thm:K8`**: every numerical semigroup with `K = 8` and
`m ≥ 44` satisfies `W(S) ≥ 0`, conditional on Eliahou's theorem and the
exact finite census `K8FiniteCensus` (`44 ≤ m ≤ 53`). -/
theorem thm_K8_of_census (hK8 : K8FiniteCensus) (hE : Paper31.RecEliahou) (S : NS)
    (hK : K S = 8) (hm : 44 ≤ S.mult) : 0 ≤ S.W := by
  by_cases hm53 : S.mult ≤ 53
  · exact hK8 S hK hm hm53
  · apply thm_hightype_ceil hE S
    have hm54 : 54 ≤ S.mult := by omega
    rw [hK]
    norm_num
    exact hm54


/-! ## Paper-route dependencies for `thm:K7all` -/

/-- Recalled `thm:L19` plus the `|L| = 20` certificates: every numerical
semigroup with `|L| ≤ 20` satisfies Wilf's inequality. -/
def WilfSmallL20 : Prop :=
  ∀ S : NS, S.L.card ≤ 20 → 0 ≤ S.W

/-- Recalled Eliahou--Fromentin Theorem 1.3 at depth at most three:
`W(S) ≥ 0` when `q(S) ≤ 3`. -/
def RecDepth3W : Prop :=
  ∀ S : NS, S.q ≤ 3 → 0 ≤ S.W

/-- The form of Eliahou's matching bound (Theorem 37 of Eliahou 2020) used in
the paper: with `k = vm(G(S))`, `2τ ≥ k(q-1)+ν+2(K-k)`, and `ν ≥ 0`, hence
`2τ ≥ k(q-1)+2(K-k)`. -/
def RecMatchingLower : Prop :=
  ∀ S : NS,
    2 * Paper32.tau S ≥
      Paper32.vm S * (S.q - 1) + 2 * (K S - Paper32.vm S)

/-- The exact `M_7` table: maximum number of edges of a loopy graph on 7
non-isolated vertices with vertex-maximal matching number `k`. -/
def M7 (k : ℕ) : ℕ :=
  match k with
  | 2 => 7
  | 3 => 8
  | 4 => 13
  | 5 => 14
  | 6 => 21
  | 7 => 28
  | _ => 0

/-- Certificate from the exhaustive graph enumeration: for `K = 7`,
`d(S) ≤ M_7(vm(G(S)))`. -/
def K7EdgeTable : Prop :=
  ∀ S : NS, K S = 7 → d S ≤ M7 (Paper32.vm S)

/-- The finite integer scan for the `K = 7` range `38 ≤ m ≤ 41` (as stated
in the paper's range checks): all solutions of the Eliahou/matching
inequalities with `W < 0` have `|L| = q + τ ≤ 20`. -/
def K7Scan38to41 : Prop :=
  ∀ (m d e q τ ρ k : ℕ),
    38 ≤ m → m ≤ 41 → d = m - e → 3 * e < m → 4 ≤ q →
    2 * τ ≥ k * (q - 1) + 2 * (7 - k) →
    d ≤ M7 k → ρ < m →
    (e : ℤ) * (τ : ℤ) - (q : ℤ) * (d : ℤ) + (ρ : ℤ) < 0 →
    q + τ ≤ 20

lemma L_card_eq_q_add_tau (S : NS) :
    S.L.card = S.q + Paper32.tau S := by
  have h := (Paper16.prop_eliahou10 S).1
  simpa [Paper16.tauX] using h

lemma W_eq_tau_formula (S : NS) :
    S.W = (S.embeddingDim : ℤ) * (Paper32.tau S : ℤ) -
      (S.q : ℤ) * (d S : ℤ) + (S.rho : ℤ) := by
  have h := (Paper16.prop_eliahou10 S).2.1
  have hX : Paper16.XcapD S = S.decomposableApery :=
    (Paper16.decomposableApery_eq_XcapD S).symm
  have hd : d S = (Paper32.XcapD S).card := by
    unfold d
    rw [Paper16.decomposableApery_eq_XcapD]
  -- `Paper32.XcapD S` and `Paper16.XcapD S` are definitionally equal via `XcapD`.
  have hd' : (d S : ℤ) = ((Paper16.XcapD S).card : ℤ) := by
    have hdecomp : S.decomposableApery = Paper16.XcapD S :=
      (Paper16.decomposableApery_eq_XcapD S).trans rfl
    have : d S = (Paper16.XcapD S).card := by
      unfold d
      rw [hdecomp]
    exact_mod_cast this
  rw [h]
  have htau : (Paper16.tauX S : ℤ) = (Paper32.tau S : ℤ) := by
    rfl
  rw [htau, hd']

lemma q_ge_four_of_W_neg (h3 : RecDepth3W) {S : NS} (hW : S.W < 0) :
    4 ≤ S.q := by
  by_contra hnot
  have hq : S.q ≤ 3 := by omega
  have hnonneg := h3 S hq
  omega

/-- The `K = 7`, `38 ≤ m ≤ 41` range of `thm:K7all` via the paper's analytic
scan: conditional on Eliahou's theorem, depth-three Wilf, Eliahou's matching
bound, the `M_7` edge table, the finite integer scan and `|L| ≤ 20` Wilf. -/
theorem thm_K7_38_41_of_scan (hE : Paper31.RecEliahou)
    (h3 : RecDepth3W) (hmatch : RecMatchingLower)
    (hM7 : K7EdgeTable) (hscan : K7Scan38to41) (hL20 : WilfSmallL20)
    (S : NS) (hK : K S = 7) (hm38 : 38 ≤ S.mult) (hm41 : S.mult ≤ 41) :
    0 ≤ S.W := by
  by_contra hnot
  have hWneg : S.W < 0 := lt_of_not_ge hnot
  have h3e : 3 * S.embeddingDim < S.mult := hE.three_mul_lt hWneg
  have hq4 : 4 ≤ S.q := q_ge_four_of_W_neg h3 hWneg
  let k := Paper32.vm S
  have hmatchS := hmatch S
  rw [hK] at hmatchS
  have hM7S : d S ≤ M7 k := hM7 S hK
  have hρ : S.rho < S.mult := S.rho_lt_mult
  have hWformula := W_eq_tau_formula S
  have hnegformula :
      (S.embeddingDim : ℤ) * (Paper32.tau S : ℤ) -
        (S.q : ℤ) * (d S : ℤ) + (S.rho : ℤ) < 0 := by
    rw [← hWformula]
    exact hWneg
  have hscanS := hscan S.mult (d S) S.embeddingDim S.q (Paper32.tau S)
    S.rho k hm38 hm41 (d_eq_mult_sub_embeddingDim S) h3e hq4 hmatchS hM7S hρ hnegformula
  have hLcard : S.L.card ≤ 20 := by
    rw [L_card_eq_q_add_tau]
    exact hscanS
  have hnonneg := hL20 S hLcard
  omega


/-! ## Paper-route dependencies for `thm:K8` -/

/-- The exact `M_8` table: maximum number of edges of a loopy graph on 8
non-isolated vertices with vertex-maximal matching number `k`. -/
def M8 (k : ℕ) : ℕ :=
  match k with
  | 2 => 8
  | 3 => 9
  | 4 => 15
  | 5 => 16
  | 6 => 21
  | 7 => 23
  | 8 => 36
  | _ => 0

/-- Certificate from the exhaustive graph enumeration: for `K = 8`,
`d(S) ≤ M_8(vm(G(S)))`. -/
def K8EdgeTable : Prop :=
  ∀ S : NS, K S = 8 → d S ≤ M8 (Paper32.vm S)

/-- The difference/Sidon bound of the proof of `thm:K8` (paper Lemma 2.1):
for an 8-set of distinct nonzero residues with `d` distinct nonzero restricted
sums, `m - 1 ≥ 56 - 4 * C(37-d, 2)`. -/
def K8DifferenceBound : Prop :=
  ∀ S : NS, K S = 8 →
    S.mult - 1 ≥ 56 - 4 * Nat.choose (37 - d S) 2

/-- The finite analytic scan of the proof of `thm:K8`: all solutions of the
difference, matching and edge-count inequalities with `44 ≤ m ≤ 53` and
`W < 0` have `|L| = q + τ ≤ 20`. -/
def K8TupleScan : Prop :=
  ∀ (m d e q τ ρ k : ℕ),
    44 ≤ m → m ≤ 53 → d = m - e → 3 * e < m → 4 ≤ q →
    m - 1 ≥ 56 - 4 * Nat.choose (37 - d) 2 →
    2 * τ ≥ k * (q - 1) + 2 * (8 - k) →
    d ≤ M8 k → ρ < m →
    (e : ℤ) * (τ : ℤ) - (q : ℤ) * (d : ℤ) + (ρ : ℤ) < 0 →
    q + τ ≤ 20

/-- **Theorem `thm:K8` via the paper's main proof**: conditional on Eliahou's
theorem, depth-three Wilf, Eliahou's matching bound, the `M_8` table, the
difference bound, the finite analytic scan, and `|L| ≤ 20` Wilf. -/
theorem thm_K8 (hE : Paper31.RecEliahou) (h3 : RecDepth3W)
    (hmatch : RecMatchingLower) (hM8 : K8EdgeTable)
    (hdiff : K8DifferenceBound) (hscan : K8TupleScan) (hL20 : WilfSmallL20)
    (S : NS) (hK : K S = 8) (hm : 44 ≤ S.mult) : 0 ≤ S.W := by
  by_cases hm54 : 54 ≤ S.mult
  · apply thm_hightype hE S
    rw [hK]
    norm_num
    omega
  · have hm53 : S.mult ≤ 53 := by omega
    by_contra hnot
    have hWneg : S.W < 0 := lt_of_not_ge hnot
    have h3e : 3 * S.embeddingDim < S.mult := hE.three_mul_lt hWneg
    have hq4 : 4 ≤ S.q := q_ge_four_of_W_neg h3 hWneg
    let k := Paper32.vm S
    have hmatchS := hmatch S
    rw [hK] at hmatchS
    have hM8S : d S ≤ M8 k := hM8 S hK
    have hdiffS : S.mult - 1 ≥ 56 - 4 * Nat.choose (37 - d S) 2 := hdiff S hK
    have hρ : S.rho < S.mult := S.rho_lt_mult
    have hWformula := W_eq_tau_formula S
    have hnegformula :
        (S.embeddingDim : ℤ) * (Paper32.tau S : ℤ) -
          (S.q : ℤ) * (d S : ℤ) + (S.rho : ℤ) < 0 := by
      rw [← hWformula]
      exact hWneg
    have hscanS := hscan S.mult (d S) S.embeddingDim S.q (Paper32.tau S)
      S.rho k hm hm53 (d_eq_mult_sub_embeddingDim S) h3e hq4 hdiffS
      hmatchS hM8S hρ hnegformula
    have hLcard : S.L.card ≤ 20 := by
      rw [L_card_eq_q_add_tau]
      exact hscanS
    have hnonneg := hL20 S hLcard
    omega


end

end Sec6
end Paper19
end NumericalSemigroup

/-! ## Axiom audit -/

#print axioms NumericalSemigroup.Paper19.Sec6.prop_residuebound
#print axioms NumericalSemigroup.Paper19.Sec6.thm_hightype
#print axioms NumericalSemigroup.Paper19.Sec6.thm_hightype_ceil
#print axioms NumericalSemigroup.Paper19.Sec6.W_nonneg_of_beta_le
#print axioms NumericalSemigroup.Paper19.Sec6.thm_eliahou1
#print axioms NumericalSemigroup.Paper19.Sec6.prop_kliem_mult_le_19
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K5all
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K6
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K7
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K7_38_41_of_scan
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K7all
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K8
#print axioms NumericalSemigroup.Paper19.Sec6.thm_K8_of_census

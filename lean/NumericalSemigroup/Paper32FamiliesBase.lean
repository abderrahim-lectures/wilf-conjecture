import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper31Core
import NumericalSemigroup.AperyCertificate

/-!
# Paper 32 families: shared definitions and Kunz/Apéry bridge

Self-contained base layer for the family theorems of
`papers/wilf-etame-matching.tex` (Section `sec:families`).

All definitions are stated for the project's `NumericalSemigroup.NS`
(`NumericalSemigroup.Basic`).  The lemmas here prove:

* `m = e + |X ∩ D|` (Eliahou's Proposition 10 identity in the form used by
  the family theorems);
* the Kunz-coordinate criterion for edges and targets of the Eliahou graph;
* equality of the matching number of the Eliahou graph with that of its
  residue presentation, and equality of `|X ∩ D|` with the number of targets;
* a generic edge-count bound for finite loopy graphs;
* an abstract valid-special-Kunz-vector layer used for `lem:scalar-lift`.
-/


namespace NumericalSemigroup
namespace Paper32Families

open Classical
open scoped BigOperators

/-! ## `X = Ap(S,m) \ {0}`, `D = S* + S*`, `X ∩ D` and `margin` -/

/-- The nonzero Apéry elements `X = Ap(S,m) \ {0}`. -/
noncomputable def X (S : NS) : Finset ℕ := S.apery.erase 0

lemma mem_X {S : NS} {x : ℕ} : x ∈ X S ↔ x ∈ S.apery ∧ x ≠ 0 := by
  simp [X, and_comm]

/-- `x` is a sum of two nonzero elements of `S`. -/
def IsDecomposable (S : NS) (x : ℕ) : Prop :=
  ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z

/-- `X ∩ D`, where `D = S* + S*`. -/
noncomputable def XcapD (S : NS) : Finset ℕ := by
  classical
  exact (X S).filter (IsDecomposable S)

lemma mem_XcapD {S : NS} {x : ℕ} :
    x ∈ XcapD S ↔ x ∈ X S ∧ IsDecomposable S x := by
  classical
  unfold XcapD
  exact Finset.mem_filter

/-- A special numerical semigroup is one with `ρ = q m - c = 0`. -/
def IsSpecial (S : NS) : Prop := S.rho = 0

/-- Endpoints of an oriented pair. -/
def ep (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2}

/-- The edge set of the Eliahou graph `G(S)` on `X`: oriented pairs
`x ≤ y` with `x, y ∈ X` and `x + y ∈ X`. -/
noncomputable def GEdges (S : NS) : Finset (ℕ × ℕ) :=
  ((X S) ×ˢ (X S)).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 ∈ S.apery)

lemma mem_GEdges {S : NS} {p : ℕ × ℕ} :
    p ∈ GEdges S ↔ p.1 ∈ X S ∧ p.2 ∈ X S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ∈ S.apery := by
  simp [GEdges, and_assoc]

/-- The vertex set `V(G(S))`: endpoints of edges of `G(S)`. -/
noncomputable def GV (S : NS) : Finset ℕ :=
  (X S).filter (fun x => ∃ y ∈ X S, x + y ∈ S.apery)

lemma mem_GV {S : NS} {x : ℕ} :
    x ∈ GV S ↔ x ∈ X S ∧ ∃ y ∈ X S, x + y ∈ S.apery := by
  simp [GV]

/-- A matching of the oriented loopy graph with edge set `E`. -/
def IsMatch (E : Finset (ℕ × ℕ)) (M : Finset (ℕ × ℕ)) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (ep e₁) (ep e₂)

/-- Number of vertices covered by a set of pairs. -/
noncomputable def covIdx (M : Finset (ℕ × ℕ)) : ℕ := (M.biUnion ep).card

/-- Vertex-maximal matching number (max number of covered vertices). -/
noncomputable def matchNum (E : Finset (ℕ × ℕ)) : ℕ := by
  classical
  exact E.powerset.sup (fun M => if IsMatch E M then covIdx M else 0)

/-- Matching predicate of the Eliahou graph of `S`. -/
def IsGMatching (S : NS) (M : Finset (ℕ × ℕ)) : Prop := IsMatch (GEdges S) M

/-- The vertex-maximal matching number `vm(G(S))`. -/
noncomputable def vm (S : NS) : ℕ := matchNum (GEdges S)

lemma le_matchNum {E : Finset (ℕ × ℕ)} {M : Finset (ℕ × ℕ)}
    (hM : IsMatch E M) : covIdx M ≤ matchNum E := by
  classical
  unfold matchNum
  have hmem : M ∈ E.powerset := Finset.mem_powerset.mpr hM.1
  have h := Finset.le_sup (s := E.powerset)
    (f := fun M : Finset (ℕ × ℕ) => if IsMatch E M then covIdx M else 0) hmem
  simpa [hM] using h

lemma matchNum_le {E : Finset (ℕ × ℕ)} {k : ℕ}
    (h : ∀ M, IsMatch E M → covIdx M ≤ k) : matchNum E ≤ k := by
  classical
  unfold matchNum
  refine Finset.sup_le ?_
  intro M _
  by_cases hM : IsMatch E M
  · rw [if_pos hM]; exact h M hM
  · rw [if_neg hM]; exact Nat.zero_le _

lemma le_vm {S : NS} {M : Finset (ℕ × ℕ)} (hM : IsGMatching S M) :
    covIdx M ≤ vm S := le_matchNum hM

lemma vm_le {S : NS} {k : ℕ} (h : ∀ M, IsGMatching S M → covIdx M ≤ k) :
    vm S ≤ k := matchNum_le h

/-- The `e`-tame margin `e(S) · vm(G(S)) - 2 |X ∩ D|`, as an integer. -/
noncomputable def margin (S : NS) : ℤ :=
  (S.embeddingDim : ℤ) * (vm S : ℤ) - 2 * ((XcapD S).card : ℤ)


/-! ## The counting identity `m = e + |X ∩ D|` -/

lemma isDecomposable_iff_not_isPrimitive {S : NS} {x : ℕ} (hx : x ∈ X S) :
    IsDecomposable S x ↔ ¬ S.IsPrimitive x := by
  obtain ⟨hxap, hx0⟩ := (mem_X).1 hx
  have hxS : x ∈ S := (S.mem_apery).1 hxap |>.1
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
  constructor
  · rintro ⟨y, z, hy, hz, hy0, hz0, heq⟩ hp
    exact hp.2.2 y z hy hz hy0 hz0 heq
  · intro hnp
    by_contra hcon
    apply hnp
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hy0 hz0 heq
    exact hcon ⟨y, z, hy, hz, hy0, hz0, heq⟩

lemma X_filter_isPrimitive_eq (S : NS) :
    (X S).filter (fun x => S.IsPrimitive x) = S.primitives.erase S.mult := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxX, hxprim⟩ := hx
    obtain ⟨hxap, _⟩ := (mem_X).1 hxX
    have hxmemprim : x ∈ S.primitives := (S.mem_primitives).2 hxprim
    rw [Finset.mem_erase]
    refine ⟨?_, hxmemprim⟩
    intro hxm
    rw [hxm] at hxap
    have hnot : ¬ S.IsApery S.mult := by
      intro h
      rcases h.2 with hlt | hnot
      · exact Nat.lt_irrefl _ hlt
      · have h0 : S.mult - S.mult ∈ S := by
          rw [Nat.sub_self]
          exact S.zero_mem
        exact hnot h0
    exact hnot ((S.mem_apery).1 hxap)
  · intro hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hxne, hxprim⟩ := hx
    have hprim' := (S.mem_primitives).1 hxprim
    rw [Finset.mem_filter]
    constructor
    · rw [mem_X]
      refine ⟨(S.mem_apery).2 ?_, Nat.ne_of_gt hprim'.2.1⟩
      refine ⟨hprim'.1, ?_⟩
      have hxm : S.mult ≤ x := S.mult_le hprim'.1 hprim'.2.1
      have hnotlt : ¬ x < S.mult := Nat.not_lt.mpr hxm
      refine Or.inr ?_
      intro hsub
      have hpos : 0 < x - S.mult := by
        have hne : x ≠ S.mult := fun h => hxne h
        omega
      have heq : x = S.mult + (x - S.mult) := by omega
      exact hprim'.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos heq
    · exact hprim'

lemma card_X_eq_card_XcapD_add_embeddingDim_sub_one (S : NS) :
    (X S).card = (XcapD S).card + (S.embeddingDim - 1) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := X S) (p := IsDecomposable S)
  have hnot : (X S).filter (fun x => ¬ IsDecomposable S x) =
      (X S).filter (fun x => S.IsPrimitive x) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hnd⟩
      refine ⟨hx, ?_⟩
      by_contra hp
      exact hnd ((isDecomposable_iff_not_isPrimitive hx).2 hp)
    · rintro ⟨hx, hp⟩
      exact ⟨hx, fun hd => absurd hp ((isDecomposable_iff_not_isPrimitive hx).1 hd)⟩
  have hXcap : XcapD S = (X S).filter (IsDecomposable S) := rfl
  rw [hnot, X_filter_isPrimitive_eq] at hsplit
  have hcard_erase : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    rw [Finset.card_erase_of_mem S.mult_mem_primitives]
    unfold NS.embeddingDim
    have hpos : 0 < S.primitives.card :=
      Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
    omega
  rw [hcard_erase] at hsplit
  rw [hXcap]
  omega

lemma card_X (S : NS) : (X S).card = S.mult - 1 := by
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  unfold X
  rw [Finset.card_erase_of_mem h0, S.apery_card]

/-- Eliahou's counting identity in the form used in the paper:
`m = e + |X ∩ D|`. -/
theorem mult_eq_embeddingDim_add_card_XcapD (S : NS) :
    S.mult = S.embeddingDim + (XcapD S).card := by
  have hX := card_X_eq_card_XcapD_add_embeddingDim_sub_one S
  have hcard := card_X S
  have he2 : 2 ≤ S.embeddingDim := Paper31.two_le_embeddingDim S
  omega

lemma embeddingDim_eq_mult_sub_card_XcapD (S : NS) :
    S.embeddingDim = S.mult - (XcapD S).card := by
  have h := mult_eq_embeddingDim_add_card_XcapD S
  have hle : (XcapD S).card ≤ S.mult := by omega
  omega

/-! ## Kunz coordinates and Apéry representatives as total functions -/

/-- Total Kunz-coordinate function: `kw S i = k_i` for `i < m`, else `0`. -/
noncomputable def kw (S : NS) (i : ℕ) : ℕ :=
  if h : i < S.mult then S.kunzCoord ⟨i, h⟩ else 0

/-- Total Apéry representative function: `ape S i = w_i` for `i < m`, else `0`. -/
noncomputable def ape (S : NS) (i : ℕ) : ℕ :=
  if h : i < S.mult then S.aperyRep ⟨i, h⟩ else 0

lemma kw_eq {S : NS} {i : ℕ} (hi : i < S.mult) :
    kw S i = S.kunzCoord ⟨i, hi⟩ := by
  simp [kw, hi]

lemma ape_eq {S : NS} {i : ℕ} (hi : i < S.mult) :
    ape S i = S.aperyRep ⟨i, hi⟩ := by
  simp [ape, hi]

lemma kw_zero (S : NS) : kw S 0 = 0 := by
  have h0 : 0 < S.mult := S.mult_pos
  rw [kw_eq h0]
  exact S.kunzCoord_zero

lemma kw_pos {S : NS} {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult) :
    1 ≤ kw S i := by
  rw [kw_eq him]
  have hpos : 0 < i := by omega
  exact S.kunzCoord_pos_of_pos_residue ⟨i, him⟩ hpos

lemma kw_le_q {S : NS} {i : ℕ} (him : i < S.mult) : kw S i ≤ S.q := by
  let r : Fin S.mult := ⟨i, him⟩
  let w := S.aperyRep r
  have hw_ap : w ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
  have hw_le : w ≤ S.conductor + S.mult - 1 := by
    have h := S.apery_le_frob_add_mult hw_ap
    unfold NS.conductor
    omega
  have hbound : S.conductor + S.mult - 1 < (S.q + 1) * S.mult := by
    have hc := S.conductor_le_q_mul
    rw [Nat.succ_mul]
    omega
  have hw_eq : w = i + S.mult * kw S i := by
    unfold w r
    rw [kw_eq him]
    exact S.aperyRep_eq_residue_add_mul_kunz ⟨i, him⟩
  have hmk_le : S.mult * kw S i ≤ w := by omega
  have hlt : S.mult * kw S i < (S.q + 1) * S.mult := Nat.lt_of_le_of_lt (Nat.le_trans hmk_le hw_le) hbound
  have hlt' : kw S i * S.mult < (S.q + 1) * S.mult := by
    rwa [Nat.mul_comm (kw S i) S.mult]
  have hklt : kw S i < S.q + 1 := (Nat.mul_lt_mul_right S.mult_pos).mp hlt'
  omega

lemma kw_last_eq_q_of_special (S : NS) (hρ : S.rho = 0) :
    kw S (S.mult - 1) = S.q := by
  have hm2 := S.mult_ge_two
  have hlt : S.mult - 1 < S.mult := by omega
  let r : Fin S.mult := ⟨S.mult - 1, hlt⟩
  have hqm : S.frob + S.mult = (S.mult - 1) + S.q * S.mult := by
    have hc : S.conductor = S.q * S.mult := by
      have h := S.conductor_eq_q_mul_sub_rho
      rw [hρ] at h
      omega
    have hq := S.q_pos
    have hF1 : S.frob + 1 = S.q * S.mult := by
      simpa [NS.conductor] using hc
    have hmul : S.frob + S.mult = S.q * S.mult + (S.mult - 1) := by omega
    rw [hmul, Nat.mul_comm S.q S.mult, Nat.add_comm]
  have hmod : (S.frob + S.mult) % S.mult = S.mult - 1 := by
    rw [hqm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hrep_cong : S.aperyRep r = S.frob + S.mult := by
    have h1 : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
    have h2 : S.aperyRep r ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
    exact (S.apery_eq_of_modEq h1 h2 (by rw [S.aperyRep_mod r]; exact hmod)).symm
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  change S.aperyRep r = (S.mult - 1) + S.mult * S.kunzCoord r at hrep
  rw [hrep_cong, hqm, Nat.mul_comm S.q S.mult] at hrep
  have hmul_eq : S.mult * S.kunzCoord r = S.mult * S.q := by
    exact (Nat.add_left_cancel hrep).symm
  have hkeq : S.kunzCoord r = S.q := Nat.eq_of_mul_eq_mul_left S.mult_pos hmul_eq
  rw [kw_eq hlt]
  exact hkeq

lemma ape_zero (S : NS) : ape S 0 = 0 := by
  have h0 : 0 < S.mult := S.mult_pos
  rw [ape_eq h0]
  exact S.aperyRep_zero

lemma ape_mem_apery {S : NS} {i : ℕ} (hi : i < S.mult) :
    ape S i ∈ S.apery := by
  rw [ape_eq hi]
  exact (S.mem_apery).2 (S.aperyRep_apery ⟨i, hi⟩)

lemma ape_mod {S : NS} {i : ℕ} (hi : i < S.mult) :
    ape S i % S.mult = i := by
  rw [ape_eq hi]
  exact S.aperyRep_mod ⟨i, hi⟩

lemma ape_eq_residue_add_mul_kw {S : NS} {i : ℕ} (hi : i < S.mult) :
    ape S i = i + S.mult * kw S i := by
  rw [ape_eq hi, kw_eq hi]
  exact S.aperyRep_eq_residue_add_mul_kunz ⟨i, hi⟩

lemma ape_pos {S : NS} {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult) :
    0 < ape S i := by
  rw [ape_eq_residue_add_mul_kw him]
  have hpos := kw_pos hi1 him
  nlinarith [S.mult_pos]

lemma ape_injOn (S : NS) :
    Set.InjOn (ape S) (Set.Iio S.mult) := by
  intro a ha b hb hab
  have ham : a < S.mult := ha
  have hbm : b < S.mult := hb
  calc a = ape S a % S.mult := (ape_mod ham).symm
    _ = ape S b % S.mult := by rw [hab]
    _ = b := ape_mod hbm

lemma mem_apery_iff_exists_ape {S : NS} {x : ℕ} :
    x ∈ S.apery ↔ ∃ i, i < S.mult ∧ x = ape S i := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := (S.mem_apery_iff_exists_aperyRep).1 hx
    refine ⟨r.1, r.2, ?_⟩
    rw [ape_eq r.2]
    exact hr
  · rintro ⟨i, hi, rfl⟩
    exact ape_mem_apery hi

lemma ape_mod_injective (S : NS) {i j : ℕ} (hi : i < S.mult) (hj : j < S.mult)
    (h : ape S i = ape S j) : i = j := by
  have hmod := congrArg (fun n => n % S.mult) h
  rwa [ape_mod hi, ape_mod hj] at hmod

/-! ## Kunz inequalities and the edge criterion -/

lemma kw_kunz_le {S : NS} {i j : ℕ} (hi : i < S.mult) (hj : j < S.mult)
    (hr : (i + j) % S.mult ≠ 0) :
    kw S ((i + j) % S.mult) ≤
      kw S i + kw S j + (if S.mult ≤ i + j then 1 else 0) := by
  by_cases hlt : i + j < S.mult
  · have hmod_eq : (i + j) % S.mult = i + j := Nat.mod_eq_of_lt hlt
    rw [kw_eq (Nat.mod_lt _ S.mult_pos)]
    have hfin : (⟨(i + j) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
        ⟨i + j, hlt⟩ := Fin.ext hmod_eq
    rw [hfin, kw_eq hi, kw_eq hj]
    have h := S.kunz_ineq_add_lt hi hj hlt
    have hif : ¬ S.mult ≤ i + j := by omega
    rw [if_neg hif]
    exact h
  · have hle : S.mult ≤ i + j := by omega
    have hm : S.mult < i + j := by
      by_contra hnot
      have heq : i + j = S.mult := by omega
      exact hr (by rw [heq, Nat.mod_self])
    have hk : i + j - S.mult < S.mult := by
      have h2 : i + j < 2 * S.mult := by omega
      omega
    have hmod_eq : (i + j) % S.mult = i + j - S.mult := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hk]
    rw [kw_eq (Nat.mod_lt _ S.mult_pos)]
    have hfin : (⟨(i + j) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
        ⟨i + j - S.mult, hk⟩ := Fin.ext hmod_eq
    rw [hfin, kw_eq hi, kw_eq hj]
    have h := S.kunz_ineq_add_gt hi hj hm
    dsimp only at h
    rw [if_pos hle]
    exact h

/-- Edge criterion in Kunz coordinates: for `1 ≤ i, j < m`, the sum of the
Apéry representatives in residues `i,j` is again Apéry iff `i+j` is not `0 mod m`
and the Kunz equality for the pair `(i,j)` holds. -/
lemma mem_apery_sum_iff_kunz {S : NS} {i j : ℕ}
    (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (him : i < S.mult) (hjm : j < S.mult) :
    ape S i + ape S j ∈ S.apery ↔
      (i + j) % S.mult ≠ 0 ∧
      kw S ((i + j) % S.mult) =
        kw S i + kw S j + (if S.mult ≤ i + j then 1 else 0) := by
  let m := S.mult
  let r := (i + j) % m
  let eps := if m ≤ i + j then 1 else 0
  let K := kw S i + kw S j + eps
  have hrm : r < m := Nat.mod_lt _ S.mult_pos
  have hsum_mod : i + j = r + m * eps := by
    dsimp [r, eps, m]
    by_cases h : S.mult ≤ i + j
    · rw [if_pos h]
      have hk : i + j - S.mult < S.mult := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hk]
      omega
    · rw [if_neg h]
      have hlt : i + j < S.mult := by omega
      rw [Nat.mod_eq_of_lt hlt]
      simp
  have hsum : ape S i + ape S j = r + m * K := by
    rw [ape_eq_residue_add_mul_kw him, ape_eq_residue_add_mul_kw hjm]
    have h1 : i + S.mult * kw S i + (j + S.mult * kw S j) =
        (i + j) + S.mult * (kw S i + kw S j) := by ring
    rw [h1, hsum_mod]
    dsimp [K, eps, m]
    ring
  have hK_pos : 2 ≤ K := by
    have h1 := kw_pos hi1 him
    have h2 := kw_pos hj1 hjm
    have heps : 0 ≤ eps := Nat.zero_le _
    dsimp [K]
    omega
  have hsum_mod_r : (ape S i + ape S j) % m = r := by
    rw [hsum, Nat.mul_comm m K, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
  constructor
  · intro hmem
    have hS : ape S i + ape S j ∈ S := ((S.mem_apery).1 hmem).1
    have hrne : r ≠ 0 := by
      intro hr0
      have hK1 : 1 ≤ K := by omega
      have hmeq : ape S i + ape S j = K * m := by
        rw [hsum, hr0, Nat.zero_add, Nat.mul_comm]
      have hsub_eq : ape S i + ape S j - m = (K - 1) * m := by
        have hKsplit : K = (K - 1) + 1 := by omega
        have hKm : K * m = (K - 1) * m + m := by
          conv_lhs => rw [hKsplit]
          rw [Nat.add_mul, one_mul]
        rw [hmeq, hKm, Nat.add_sub_cancel]
      have hsub : ape S i + ape S j - m ∈ S := by
        rw [hsub_eq]
        exact S.mul_mult_mem (K - 1)
      have hge_m : m ≤ ape S i + ape S j := by
        have hmK : m ≤ m * K := by
          have h := Nat.mul_le_mul_left m hK1
          simpa using h
        omega
      rcases ((S.mem_apery).1 hmem).2 with hlt | hnot
      · omega
      · exact hnot hsub
    refine ⟨?_, ?_⟩
    · simpa [r] using hrne
    · have hle_K : kw S r ≤ K := by
        have hrep_le : S.aperyRep ⟨r, hrm⟩ ≤ ape S i + ape S j :=
          S.aperyRep_le ⟨r, hrm⟩ hS hsum_mod_r
        have h1 : ape S r ≤ ape S i + ape S j := by
          rw [ape_eq hrm]
          exact hrep_le
        rw [ape_eq_residue_add_mul_kw hrm, hsum] at h1
        have h2 : m * kw S r ≤ m * K := (Nat.add_le_add_iff_left).1 h1
        exact Nat.le_of_mul_le_mul_left h2 S.mult_pos
      by_contra hne
      have hltK : kw S r < K := lt_of_le_of_ne hle_K hne
      have hK1 : 1 ≤ K := by omega
      have hsub_eq : ape S i + ape S j - m = r + m * (K - 1) := by
        have hKsplit : K = (K - 1) + 1 := by omega
        have hKm : m * K = m * (K - 1) + m := by
          conv_lhs => rw [hKsplit]
          rw [Nat.mul_add, Nat.mul_one]
        have hstep : r + m * K - m = r + m * (K - 1) := by
          rw [hKm]
          omega
        rw [hsum, hstep]
      have hrep_ge : ape S r ≤ ape S i + ape S j - m := by
        rw [ape_eq_residue_add_mul_kw hrm, hsub_eq]
        have hle_sub : m * kw S r ≤ m * (K - 1) :=
          Nat.mul_le_mul_left m (by omega)
        exact Nat.add_le_add_left hle_sub r
      have hmod_sub : (ape S i + ape S j - m) % m = r := by
        rw [hsub_eq, Nat.mul_comm m (K - 1), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hrm]
      have hmem_sub : ape S i + ape S j - m ∈ S := by
        rw [S.aperyRep_le_iff_mem ⟨r, hrm⟩ hmod_sub, ← ape_eq hrm]
        exact hrep_ge
      have hge_m : m ≤ ape S i + ape S j := by
        have hmK : m ≤ m * K := by
          have h := Nat.mul_le_mul_left m hK1
          simpa using h
        omega
      rcases ((S.mem_apery).1 hmem).2 with hlt | hnot
      · omega
      · exact hnot hmem_sub
  · rintro ⟨hrne, hkeq⟩
    have hsum_eq : ape S i + ape S j = ape S r := by
      rw [ape_eq_residue_add_mul_kw hrm]
      dsimp [r] at hkeq ⊢
      rw [hsum]
      dsimp [K]
      rw [hkeq]
    rw [hsum_eq]
    exact ape_mem_apery hrm

/-! ## Residue graph `K(S)` (the Kunz presentation of `G(S)`) -/

/-- Residue level edge set attached to `(m, k)`:
pairs `1 ≤ i ≤ j < m` with `i + j ≠ 0 mod m` and the tight Kunz equality. -/
def kEdgeSet (m : ℕ) (k : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p =>
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.1 + p.2) % m ≠ 0 ∧
    k ((p.1 + p.2) % m) =
      k p.1 + k p.2 + (if m ≤ p.1 + p.2 then 1 else 0))

lemma mem_kEdgeSet {m : ℕ} {k : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ kEdgeSet m k ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < m ∧ (p.1 + p.2) % m ≠ 0 ∧
      k ((p.1 + p.2) % m) =
        k p.1 + k p.2 + (if m ≤ p.1 + p.2 then 1 else 0) := by
  simp only [kEdgeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpos, hle, hr, heq⟩
    exact ⟨hpos, hle, h2, hr, heq⟩
  · rintro ⟨hpos, hle, h2, hr, heq⟩
    have h1 : p.1 < m := by omega
    exact ⟨⟨h1, h2⟩, hpos, hle, hr, heq⟩

/-- Target residue set of a Kunz graph. -/
def kTargets (m : ℕ) (k : ℕ → ℕ) : Finset ℕ :=
  (kEdgeSet m k).image (fun p => (p.1 + p.2) % m)

/-- The residue graph of `S`. -/
noncomputable def KEdges (S : NS) : Finset (ℕ × ℕ) :=
  kEdgeSet S.mult (kw S)

/-- The target residues of `S` (bijective with `X ∩ D`). -/
noncomputable def KTargets (S : NS) : Finset ℕ :=
  kTargets S.mult (kw S)

/-- The matching number computed on the residue graph. -/
noncomputable def Kvm (S : NS) : ℕ := matchNum (KEdges S)

lemma mem_KEdges {S : NS} {p : ℕ × ℕ} :
    p ∈ KEdges S ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < S.mult ∧ (p.1 + p.2) % S.mult ≠ 0 ∧
      kw S ((p.1 + p.2) % S.mult) =
        kw S p.1 + kw S p.2 + (if S.mult ≤ p.1 + p.2 then 1 else 0) := by
  unfold KEdges
  exact mem_kEdgeSet

lemma mem_KTargets {S : NS} {r : ℕ} :
    r ∈ KTargets S ↔ ∃ p ∈ KEdges S, (p.1 + p.2) % S.mult = r := by
  unfold KTargets kTargets
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, hpr⟩; exact ⟨p, hp, hpr⟩

lemma KTargets_subset {S : NS} {r : ℕ} (hr : r ∈ KTargets S) :
    1 ≤ r ∧ r < S.mult := by
  rw [mem_KTargets] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  rw [mem_KEdges] at hp
  obtain ⟨hpos, hle, hlt, hrne, _⟩ := hp
  refine ⟨?_, Nat.mod_lt _ S.mult_pos⟩
  omega

lemma ape_add_eq_ape_mod {S : NS} {i j : ℕ}
    (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (him : i < S.mult) (hjm : j < S.mult)
    (hr : (i + j) % S.mult ≠ 0)
    (heq : kw S ((i + j) % S.mult) =
      kw S i + kw S j + (if S.mult ≤ i + j then 1 else 0)) :
    ape S i + ape S j = ape S ((i + j) % S.mult) := by
  let m := S.mult
  let r := (i + j) % m
  let eps := if m ≤ i + j then 1 else 0
  have hrm : r < m := Nat.mod_lt _ S.mult_pos
  have hsum_mod : i + j = r + m * eps := by
    dsimp [r, eps, m]
    by_cases h : S.mult ≤ i + j
    · rw [if_pos h]
      have hk : i + j - S.mult < S.mult := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hk]
      omega
    · rw [if_neg h]
      have hlt : i + j < S.mult := by omega
      rw [Nat.mod_eq_of_lt hlt]
      simp
  rw [ape_eq_residue_add_mul_kw him, ape_eq_residue_add_mul_kw hjm,
    ape_eq_residue_add_mul_kw hrm]
  have heq' : kw S r = kw S i + kw S j + eps := heq
  have h1 : i + S.mult * kw S i + (j + S.mult * kw S j) =
      (i + j) + S.mult * (kw S i + kw S j) := by ring
  rw [heq', h1, hsum_mod]
  dsimp [eps, m]
  ring

lemma XcapD_decomp_ape {S : NS} {x : ℕ} (hx : x ∈ XcapD S) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i < S.mult ∧ j < S.mult ∧
      x = ape S i + ape S j := by
  rw [mem_XcapD] at hx
  obtain ⟨hxX, y, z, hy, hz, hy0, hz0, hxyz⟩ := hx
  obtain ⟨hxap, hx0⟩ := (mem_X).1 hxX
  obtain ⟨ay, ky, hayap, hyeq⟩ := Paper28Section2.exists_apery_decomp (S := S) hy
  obtain ⟨az, kz, hazap, hzeq⟩ := Paper28Section2.exists_apery_decomp (S := S) hz
  obtain ⟨i, hi, hay⟩ := (mem_apery_iff_exists_ape (S := S)).1 hayap
  obtain ⟨j, hj, haz⟩ := (mem_apery_iff_exists_ape (S := S)).1 hazap
  have hy' : y = ape S i + ky * S.mult := by rw [hyeq, hay]
  have hz' : z = ape S j + kz * S.mult := by rw [hzeq, haz]
  have hxsum : x = ape S i + ape S j + (ky + kz) * S.mult := by
    rw [hxyz, hy', hz']
    rw [Nat.add_mul]
    ring
  have hK0 : ky + kz = 0 := by
    by_contra hne
    have hKpos : 1 ≤ ky + kz := by omega
    have hsplit : ky + kz = (ky + kz - 1) + 1 := by omega
    have hxm : x - S.mult = ape S i + ape S j + (ky + kz - 1) * S.mult := by
      have h2 : x = (ape S i + ape S j + (ky + kz - 1) * S.mult) + S.mult := by
        have hstep : (ky + kz) * S.mult = (ky + kz - 1) * S.mult + S.mult := by
          conv_lhs => rw [hsplit]
          rw [Nat.add_mul, one_mul]
        rw [hxsum, hstep]
        ring
      rw [h2, Nat.add_sub_cancel]
    have hmemS : x - S.mult ∈ S := by
      rw [hxm]
      exact S.add_mem (S.add_mem ((S.mem_apery).1 (ape_mem_apery hi)).1
        ((S.mem_apery).1 (ape_mem_apery hj)).1) (S.mul_mult_mem (ky + kz - 1))
    have hge : S.mult ≤ x := by
      rw [hxsum]
      have hmul : S.mult ≤ (ky + kz) * S.mult := by
        have h := Nat.mul_le_mul_left S.mult hKpos
        rw [Nat.mul_one] at h
        rwa [Nat.mul_comm S.mult (ky + kz)] at h
      omega
    rcases ((S.mem_apery).1 hxap).2 with hlt | hnot
    · omega
    · exact hnot hmemS
  have hky : ky = 0 := by omega
  have hkz : kz = 0 := by omega
  have hxapeq : x = ape S i + ape S j := by
    rw [hxsum, hky, hkz]
    simp
  have hi1 : 1 ≤ i := by
    by_contra h0
    have hiz : i = 0 := by omega
    have : y = 0 := by
      rw [hy', hky, hiz, ape_zero]
      simp
    omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hjz : j = 0 := by omega
    have : z = 0 := by
      rw [hz', hkz, hjz, ape_zero]
      simp
    omega
  exact ⟨i, j, hi1, hj1, hi, hj, hxapeq⟩

lemma XcapD_eq_image_ape_KTargets (S : NS) :
    XcapD S = (KTargets S).image (ape S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, j, hi1, hj1, hi, hj, hxij⟩ := XcapD_decomp_ape hx
    have hmem : ape S i + ape S j ∈ S.apery := by
      rw [← hxij]
      exact (mem_X.1 (mem_XcapD.1 hx).1).1
    obtain ⟨hr, heq⟩ := (mem_apery_sum_iff_kunz hi1 hj1 hi hj).1 hmem
    let r := (i + j) % S.mult
    have hsum_eq : x = ape S r := by
      rw [hxij]
      exact ape_add_eq_ape_mod hi1 hj1 hi hj hr heq
    have hKmem : r ∈ KTargets S := by
      have hp : (i, j) ∈ KEdges S ∨ (j, i) ∈ KEdges S := by
        by_cases hij : i ≤ j
        · left
          rw [mem_KEdges]
          exact ⟨hi1, hij, hj, hr, heq⟩
        · right
          rw [mem_KEdges]
          have hji : j ≤ i := by omega
          refine ⟨hj1, hji, hi, ?_, ?_⟩
          · simpa [Nat.add_comm] using hr
          · dsimp only
            rw [Nat.add_comm j i, Nat.add_comm (kw S j) (kw S i)]
            exact heq
      rcases hp with hp | hp
      · exact (mem_KTargets (S := S)).2 ⟨(i, j), hp, rfl⟩
      · refine (mem_KTargets (S := S)).2 ⟨(j, i), hp, ?_⟩
        simp [r, Nat.add_comm]
    rw [Finset.mem_image]
    exact ⟨r, hKmem, hsum_eq.symm⟩
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [mem_KTargets] at hr
    obtain ⟨p, hp, hpr⟩ := hr
    rw [mem_KEdges] at hp
    obtain ⟨hpos, hle, hlt, hrne, heq⟩ := hp
    have hp2pos : 1 ≤ p.2 := by omega
    have hmem : ape S p.1 + ape S p.2 ∈ S.apery :=
      (mem_apery_sum_iff_kunz (by omega) hp2pos (by omega) hlt).2 ⟨hrne, heq⟩
    have hsum_eq : ape S p.1 + ape S p.2 = ape S r := by
      rw [← hpr]
      exact ape_add_eq_ape_mod (by omega) hp2pos (by omega) hlt hrne heq
    have hpK : p ∈ KEdges S := by
      rw [mem_KEdges]
      exact ⟨hpos, hle, hlt, hrne, heq⟩
    have hKt : r ∈ KTargets S := by
      rw [mem_KTargets]
      exact ⟨p, hpK, hpr⟩
    have hrpos : 1 ≤ r := (KTargets_subset hKt).1
    have hrm : r < S.mult := (KTargets_subset hKt).2
    have hape_pos : 0 < ape S r := ape_pos hrpos hrm
    have hape_mem : ape S r ∈ S := ((S.mem_apery).1 (ape_mem_apery hrm)).1
    have hai_mem : ape S p.1 ∈ S :=
      ((S.mem_apery).1 (ape_mem_apery (by omega))).1
    have haj_mem : ape S p.2 ∈ S :=
      ((S.mem_apery).1 (ape_mem_apery hlt)).1
    have hX : ape S r ∈ X S := (mem_X).2 ⟨ape_mem_apery hrm, Nat.ne_of_gt hape_pos⟩
    rw [mem_XcapD]
    refine ⟨hX, ?_⟩
    refine ⟨ape S p.1, ape S p.2, hai_mem, haj_mem,
      ape_pos (by omega) (by omega), ape_pos hp2pos hlt, ?_⟩
    exact hsum_eq.symm

lemma card_XcapD_eq_card_KTargets (S : NS) :
    (XcapD S).card = (KTargets S).card := by
  rw [XcapD_eq_image_ape_KTargets]
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  have ha' : a < S.mult := (KTargets_subset (S := S) (Finset.mem_coe.1 ha)).2
  have hb' : b < S.mult := (KTargets_subset (S := S) (Finset.mem_coe.1 hb)).2
  exact ape_mod_injective S ha' hb' hab


/-! ## Isomorphism between the residue graph and the Eliahou graph -/

/-- Sort the two Apéry representatives of residues `p.1, p.2` into a pair. -/
noncomputable def toGE (S : NS) (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := ape S p.1
  let b := ape S p.2
  if a ≤ b then (a, b) else (b, a)

lemma ep_toGE (S : NS) (p : ℕ × ℕ) :
    ep (toGE S p) = (ep p).image (ape S) := by
  unfold ep toGE
  by_cases h : ape S p.1 ≤ ape S p.2
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    ext x; simp [or_comm]

lemma toGE_mem_GEdges {S : NS} {p : ℕ × ℕ} (hp : p ∈ KEdges S) :
    toGE S p ∈ GEdges S := by
  rw [mem_KEdges] at hp
  obtain ⟨hpos, hle, hlt, hr, heq⟩ := hp
  have h1m : p.1 < S.mult := by omega
  have h2pos : 1 ≤ p.2 := by omega
  have hmem : ape S p.1 + ape S p.2 ∈ S.apery :=
    (mem_apery_sum_iff_kunz (by omega) h2pos h1m hlt).2 ⟨hr, heq⟩
  have hap1 : ape S p.1 ∈ X S :=
    (mem_X).2 ⟨ape_mem_apery h1m, Nat.ne_of_gt (ape_pos (by omega) h1m)⟩
  have hap2 : ape S p.2 ∈ X S :=
    (mem_X).2 ⟨ape_mem_apery hlt, Nat.ne_of_gt (ape_pos h2pos hlt)⟩
  rw [mem_GEdges]
  unfold toGE
  by_cases h : ape S p.1 ≤ ape S p.2
  · rw [if_pos h]
    refine ⟨hap1, hap2, h, ?_⟩
    simpa [Nat.add_comm] using hmem
  · rw [if_neg h]
    have hge : ape S p.2 ≤ ape S p.1 := Nat.le_of_not_le h
    refine ⟨hap2, hap1, hge, ?_⟩
    simpa [Nat.add_comm] using hmem

lemma toGE_inj_on_KEdges {S : NS} {p q : ℕ × ℕ}
    (hp : p ∈ KEdges S) (hq : q ∈ KEdges S)
    (h : toGE S p = toGE S q) : p = q := by
  rw [mem_KEdges] at hp hq
  obtain ⟨hp1, hp_le, hp2, _, _⟩ := hp
  obtain ⟨hq1, hq_le, hq2, _, _⟩ := hq
  have hp1m : p.1 < S.mult := by omega
  have hp2m : p.2 < S.mult := by omega
  have hq1m : q.1 < S.mult := by omega
  have hq2m : q.2 < S.mult := by omega
  unfold toGE at h
  by_cases hab : ape S p.1 ≤ ape S p.2 <;>
  by_cases hcd : ape S q.1 ≤ ape S q.2
  · rw [if_pos hab, if_pos hcd] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (ape_mod_injective S hp1m hq1m h1)
      (ape_mod_injective S hp2m hq2m h2)
  · rw [if_pos hab, if_neg hcd] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have e1 : p.1 = q.2 := ape_mod_injective S hp1m hq2m h1
    have e2 : p.2 = q.1 := ape_mod_injective S hp2m hq1m h2
    have hp1q1 : p.1 = q.1 := by omega
    have hp2q2 : p.2 = q.2 := by omega
    exact Prod.ext hp1q1 hp2q2
  · rw [if_neg hab, if_pos hcd] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have e1 : p.2 = q.1 := ape_mod_injective S hp2m hq1m h1
    have e2 : p.1 = q.2 := ape_mod_injective S hp1m hq2m h2
    have hp1q1 : p.1 = q.1 := by omega
    have hp2q2 : p.2 = q.2 := by omega
    exact Prod.ext hp1q1 hp2q2
  · rw [if_neg hab, if_neg hcd] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (ape_mod_injective (S := S) (i := p.1) (j := q.1) hp1m hq1m h2)
      (ape_mod_injective (S := S) (i := p.2) (j := q.2) hp2m hq2m h1)

lemma toGE_surj {S : NS} {e : ℕ × ℕ} (he : e ∈ GEdges S) :
    ∃ p ∈ KEdges S, toGE S p = e := by
  rw [mem_GEdges] at he
  obtain ⟨hxX, hyX, hxy, hsumap⟩ := he
  obtain ⟨hxap, hx0⟩ := (mem_X).1 hxX
  obtain ⟨hyap, hy0⟩ := (mem_X).1 hyX
  obtain ⟨i, him, hxi⟩ := (mem_apery_iff_exists_ape (S := S)).1 hxap
  obtain ⟨j, hjm, hyj⟩ := (mem_apery_iff_exists_ape (S := S)).1 hyap
  have hi1 : 1 ≤ i := by
    by_contra h0
    have hiz : i = 0 := by omega
    rw [hiz, ape_zero] at hxi
    exact hx0 hxi
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hjz : j = 0 := by omega
    rw [hjz, ape_zero] at hyj
    exact hy0 hyj
  have hsum_mem : ape S i + ape S j ∈ S.apery := by
    rw [← hxi, ← hyj]
    exact hsumap
  obtain ⟨hr, heq⟩ := (mem_apery_sum_iff_kunz hi1 hj1 him hjm).1 hsum_mem
  by_cases hij : i ≤ j
  · let p : ℕ × ℕ := (i, j)
    have hpK : p ∈ KEdges S := by
      rw [mem_KEdges]
      exact ⟨hi1, hij, hjm, hr, heq⟩
    refine ⟨p, hpK, ?_⟩
    have hp1m : p.1 < S.mult := him
    have hp2m : p.2 < S.mult := hjm
    have h1 : ape S p.1 = e.1 := hxi.symm
    have h2 : ape S p.2 = e.2 := hyj.symm
    have hle' : ape S p.1 ≤ ape S p.2 := by rw [h1, h2]; exact hxy
    unfold toGE
    rw [if_pos hle', h1, h2]
  · have hji : j ≤ i := by omega
    let p : ℕ × ℕ := (j, i)
    have hpK : p ∈ KEdges S := by
      rw [mem_KEdges]
      refine ⟨hj1, hji, him, ?_, ?_⟩
      · dsimp only [p]
        rw [Nat.add_comm j i]
        exact hr
      · dsimp only [p]
        rw [Nat.add_comm j i, Nat.add_comm (kw S j) (kw S i)]
        exact heq
    refine ⟨p, hpK, ?_⟩
    have h1 : ape S p.1 = e.2 := hyj.symm
    have h2 : ape S p.2 = e.1 := hxi.symm
    have h1m : p.1 < S.mult := hjm
    have h2m : p.2 < S.mult := him
    unfold toGE
    by_cases hle' : ape S p.1 ≤ ape S p.2
    · rw [if_pos hle', h1, h2]
      have hle'' : e.2 ≤ e.1 := by rw [h1, h2] at hle'; exact hle'
      have heq12 : e.1 = e.2 := le_antisymm hxy hle''
      exact Prod.ext heq12.symm heq12
    · rw [if_neg hle', h2, h1]

/-- Inverse map on the Eliahou graph, chosen from surjectivity of `toGE`. -/
noncomputable def toK (S : NS) (e : ℕ × ℕ) : ℕ × ℕ :=
  if h : e ∈ GEdges S then Classical.choose (toGE_surj h) else 0

lemma toK_spec {S : NS} {e : ℕ × ℕ} (he : e ∈ GEdges S) :
    toK S e ∈ KEdges S ∧ toGE S (toK S e) = e := by
  unfold toK
  rw [dif_pos he]
  exact Classical.choose_spec (toGE_surj he)

lemma isMatch_image_toGE {S : NS} {M : Finset (ℕ × ℕ)}
    (hM : IsMatch (KEdges S) M) :
    IsMatch (GEdges S) (M.image (toGE S)) := by
  constructor
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact toGE_mem_GEdges (hM.1 hp)
  · intro e1 he1 e2 he2 hne
    rw [Finset.mem_image] at he1 he2
    obtain ⟨p1, hp1, rfl⟩ := he1
    obtain ⟨p2, hp2, rfl⟩ := he2
    have hp1K := hM.1 hp1
    have hp2K := hM.1 hp2
    have hpne : p1 ≠ p2 := by
      intro h; apply hne; rw [h]
    have hdisj := hM.2 p1 hp1 p2 hp2 hpne
    rw [ep_toGE S p1, ep_toGE S p2]
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := hx1
    obtain ⟨v2, hv2, hv12⟩ := hx2
    have hp1coords := (mem_KEdges (S := S)).1 hp1K
    have hp2coords := (mem_KEdges (S := S)).1 hp2K
    have v1m : v1 < S.mult := by
      rw [ep] at hv1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl <;> omega
    have v2m : v2 < S.mult := by
      rw [ep] at hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with rfl | rfl <;> omega
    have hv : v1 = v2 := (ape_mod_injective (S := S) (i := v2) (j := v1) v2m v1m hv12).symm
    exact hdisj hv1 (by rw [hv]; exact hv2)

lemma isMatch_image_toK {S : NS} {N : Finset (ℕ × ℕ)}
    (hN : IsMatch (GEdges S) N) :
    IsMatch (KEdges S) (N.image (toK S)) := by
  constructor
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact (toK_spec (hN.1 he)).1
  · intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_image] at hp1 hp2
    obtain ⟨e1, he1, rfl⟩ := hp1
    obtain ⟨e2, he2, rfl⟩ := hp2
    have hne' : e1 ≠ e2 := by
      intro h; apply hne; rw [h]
    have hdisj := hN.2 e1 he1 e2 he2 hne'
    have hspec1 := toK_spec (hN.1 he1)
    have hspec2 := toK_spec (hN.1 he2)
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx1 hx2
    have hx1' : ape S x ∈ ep e1 := by
      rw [← hspec1.2, ep_toGE S (toK S e1)]
      exact Finset.mem_image.mpr ⟨x, hx1, rfl⟩
    have hx2' : ape S x ∈ ep e2 := by
      rw [← hspec2.2, ep_toGE S (toK S e2)]
      exact Finset.mem_image.mpr ⟨x, hx2, rfl⟩
    exact hdisj hx1' hx2'

lemma covIdx_image_toGE {S : NS} {M : Finset (ℕ × ℕ)}
    (hM : ∀ p ∈ M, p.1 < S.mult ∧ p.2 < S.mult) :
    covIdx (M.image (toGE S)) = covIdx M := by
  classical
  unfold covIdx
  have hunion : (M.image (toGE S)).biUnion ep =
      (M.biUnion ep).image (ape S) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨e, he, hxe⟩ := hx
      rw [Finset.mem_image] at he
      obtain ⟨p, hp, rfl⟩ := he
      have hxe' : x ∈ (ep p).image (ape S) := by
        rw [← ep_toGE S p]
        exact hxe
      rw [Finset.mem_image] at hxe'
      obtain ⟨v, hv, rfl⟩ := hxe'
      exact Finset.mem_image.mpr
        ⟨v, Finset.mem_biUnion.mpr ⟨p, hp, hv⟩, rfl⟩
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [Finset.mem_biUnion] at hv
      obtain ⟨p, hp, hvp⟩ := hv
      refine Finset.mem_biUnion.mpr
        ⟨toGE S p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [ep_toGE S p]
      exact Finset.mem_image.mpr ⟨v, hvp, rfl⟩
  have hlt : ∀ v ∈ M.biUnion ep, v < S.mult := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨p, hp, hvp⟩ := hv
    rw [ep] at hvp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
    rcases hvp with rfl | rfl
    · exact (hM p hp).1
    · exact (hM p hp).2
  have hinj' : Set.InjOn (ape S) ↑(M.biUnion ep) := by
    intro a ha b hb hab
    exact ape_injOn S (hlt a ha) (hlt b hb) hab
  rw [hunion, Finset.card_image_of_injOn hinj']

lemma covIdx_image_toK {S : NS} {N : Finset (ℕ × ℕ)}
    (hN : ∀ e ∈ N, e ∈ GEdges S) :
    covIdx (N.image (toK S)) = covIdx N := by
  classical
  unfold covIdx
  have hmap : (((N.image (toK S)).biUnion ep).image (ape S)) = N.biUnion ep := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [Finset.mem_biUnion] at hv
      obtain ⟨p, hp, hvp⟩ := hv
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have hspec := toK_spec (hN e he)
      have hve : ape S v ∈ ep e := by
        rw [← hspec.2, ep_toGE S (toK S e)]
        exact Finset.mem_image.mpr ⟨v, hvp, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, hve⟩
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨e, he, hxe⟩ := hx
      have hspec := toK_spec (hN e he)
      have hx' : x ∈ (ep (toK S e)).image (ape S) := by
        rw [← ep_toGE S (toK S e), hspec.2]
        exact hxe
      rw [Finset.mem_image] at hx'
      obtain ⟨v, hv, rfl⟩ := hx'
      refine Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ?_, rfl⟩
      exact ⟨toK S e, Finset.mem_image.mpr ⟨e, he, rfl⟩, hv⟩
  have hinj : Set.InjOn (ape S)
      ↑(((N.image (toK S)).biUnion ep : Finset ℕ)) := by
    intro a ha b hb hab
    have ha' : a ∈ (N.image (toK S)).biUnion ep := ha
    have hb' : b ∈ (N.image (toK S)).biUnion ep := hb
    rw [Finset.mem_biUnion] at ha' hb'
    obtain ⟨p1, hp1, hap⟩ := ha'
    obtain ⟨p2, hp2, hbp⟩ := hb'
    rw [Finset.mem_image] at hp1 hp2
    obtain ⟨e1, he1, rfl⟩ := hp1
    obtain ⟨e2, he2, rfl⟩ := hp2
    have hspec1 := toK_spec (hN e1 he1)
    have hspec2 := toK_spec (hN e2 he2)
    have ham : a < S.mult := by
      rw [mem_KEdges] at hspec1
      rw [ep] at hap
      simp only [Finset.mem_insert, Finset.mem_singleton] at hap
      rcases hap with rfl | rfl <;> omega
    have hbm : b < S.mult := by
      rw [mem_KEdges] at hspec2
      rw [ep] at hbp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbp
      rcases hbp with rfl | rfl <;> omega
    exact ape_mod_injective S ham hbm hab
  rw [← hmap, Finset.card_image_of_injOn hinj]

lemma Kvm_eq_vm (S : NS) : Kvm S = vm S := by
  unfold Kvm vm
  apply le_antisymm
  · apply matchNum_le
    intro M hM
    have hN : IsMatch (GEdges S) (M.image (toGE S)) := isMatch_image_toGE hM
    have hle := le_matchNum hN
    have hcoords : ∀ p ∈ M, p.1 < S.mult ∧ p.2 < S.mult := by
      intro p hp
      have hpK := hM.1 hp
      rw [mem_KEdges] at hpK
      omega
    rw [covIdx_image_toGE hcoords] at hle
    exact hle
  · apply matchNum_le
    intro N hN
    have hM : IsMatch (KEdges S) (N.image (toK S)) := isMatch_image_toK hN
    have hle := le_matchNum hM
    have hNG : ∀ e ∈ N, e ∈ GEdges S := fun e he => hN.1 he
    rw [covIdx_image_toK hNG] at hle
    exact hle

/-! ## Abstract special Kunz vectors and the scalar lifting lemma -/

/-- A valid special Kunz vector of multiplicity `m` and depth `q`. -/
structure IsValidSpecialKunz (m q : ℕ) (k : ℕ → ℕ) : Prop where
  two_le : 2 ≤ m
  zero : k 0 = 0
  last : k (m - 1) = q
  pos : ∀ i, 1 ≤ i → i < m → 1 ≤ k i
  ub : ∀ i, 1 ≤ i → i < m → k i ≤ q
  kunz : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m →
    (i + j) % m ≠ 0 →
    k ((i + j) % m) ≤ k i + k j + (if m ≤ i + j then 1 else 0)

/-- No carry-tight pair: `k_{i+j-m} ≠ k_i + k_j + 1` whenever `i + j > m`. -/
def NoCarryTight (m : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m → m < i + j →
    k (i + j - m) ≠ k i + k j + 1

/-- Abstract embedding dimension `m - |T|` of a Kunz vector. -/
def kE (m : ℕ) (k : ℕ → ℕ) : ℕ := m - (kTargets m k).card

/-- Abstract matching number of a Kunz vector. -/
noncomputable def kMatchingNum (m : ℕ) (k : ℕ → ℕ) : ℕ := matchNum (kEdgeSet m k)

/-- Abstract margin of a Kunz vector. -/
noncomputable def kMargin (m : ℕ) (k : ℕ → ℕ) : ℤ :=
  (kE m k : ℤ) * (kMatchingNum m k : ℤ) - 2 * ((kTargets m k).card : ℤ)

/-- For a valid Kunz vector with `r ≠ 0`, a carry pair `m ≤ i+j` admits only
the trivial strict inequality `k_r ≤ k_i + k_j` once carry-tight pairs are absent. -/
lemma kunz_carry_strict {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsValidSpecialKunz m q k) (hno : NoCarryTight m k)
    {i j : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m)
    (hr : (i + j) % m ≠ 0) (hge : m ≤ i + j) :
    k ((i + j) % m) ≤ k i + k j := by
  have hm : m < i + j := by
    by_contra hnot
    have heq : i + j = m := by omega
    exact hr (by rw [heq, Nat.mod_self])
  have hle := hk.kunz i j hi1 him hj1 hjm hr
  rw [if_pos hge] at hle
  have hne := hno i j hi1 him hj1 hjm hm
  have hmod : (i + j) % m = i + j - m := by
    rw [Nat.mod_eq_sub_mod (le_of_lt hm)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hle ⊢
  omega

/-- `lem:scalar-lift` (vector form): scalar multiplication of a valid special
Kunz vector with no carry-tight pair preserves validity, the Kunz graph, the
target set, `e`, the matching number and the margin. -/
theorem scalar_lift (m q c : ℕ) (k : ℕ → ℕ)
    (hk : IsValidSpecialKunz m q k) (hno : NoCarryTight m k) (hc : 1 ≤ c) :
    IsValidSpecialKunz m (c * q) (fun i => c * k i) ∧
    kEdgeSet m (fun i => c * k i) = kEdgeSet m k ∧
    kTargets m (fun i => c * k i) = kTargets m k ∧
    kE m (fun i => c * k i) = kE m k ∧
    kMatchingNum m (fun i => c * k i) = kMatchingNum m k ∧
    kMargin m (fun i => c * k i) = kMargin m k := by
  have hcpos : 0 < c := by omega
  have hval : IsValidSpecialKunz m (c * q) (fun i => c * k i) := by
    refine ⟨hk.two_le, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hk.zero]
    · simp [hk.last]
    · intro i hi1 him
      have h := hk.pos i hi1 him
      exact Nat.mul_pos hcpos (by omega)
    · intro i hi1 him
      have h := hk.ub i hi1 him
      exact Nat.mul_le_mul_left c h
    · intro i j hi1 him hj1 hjm hr
      have hle := hk.kunz i j hi1 him hj1 hjm hr
      by_cases hge : m ≤ i + j
      · have hstrict := kunz_carry_strict hk hno hi1 him hj1 hjm hr hge
        have hmul : c * k ((i + j) % m) ≤ c * (k i + k j) :=
          Nat.mul_le_mul_left c hstrict
        rw [Nat.mul_add] at hmul
        rw [if_pos hge] at *
        omega
      · have hstrict : k ((i + j) % m) ≤ k i + k j := by
          rw [if_neg hge] at hle
          exact hle
        have hmul : c * k ((i + j) % m) ≤ c * k i + c * k j := by
          have h := Nat.mul_le_mul_left c hstrict
          rwa [Nat.mul_add] at h
        rw [if_neg hge]
        exact Nat.le_trans hmul (by omega)
  have hEdge : kEdgeSet m (fun i => c * k i) = kEdgeSet m k := by
    ext p
    rw [mem_kEdgeSet, mem_kEdgeSet]
    constructor
    · rintro ⟨h1, h2, h3, hr, heq⟩
      refine ⟨h1, h2, h3, hr, ?_⟩
      by_cases hge : m ≤ p.1 + p.2
      · exfalso
        have hstrict := kunz_carry_strict hk hno h1 (by omega) (by omega) h3 hr hge
        have hmul : c * k ((p.1 + p.2) % m) ≤ c * k p.1 + c * k p.2 := by
          have h := Nat.mul_le_mul_left c hstrict
          rwa [Nat.mul_add] at h
        rw [if_pos hge] at heq
        omega
      · rw [if_neg hge] at heq ⊢
        have h1' : c * k ((p.1 + p.2) % m) = c * (k p.1 + k p.2) := by
          rw [heq, Nat.mul_add, Nat.add_zero]
        have h2' : k ((p.1 + p.2) % m) = k p.1 + k p.2 :=
          Nat.eq_of_mul_eq_mul_left hcpos h1'
        rw [h2']
        simp
    · rintro ⟨h1, h2, h3, hr, heq⟩
      refine ⟨h1, h2, h3, hr, ?_⟩
      by_cases hge : m ≤ p.1 + p.2
      · exfalso
        have hstrict := kunz_carry_strict hk hno h1 (by omega) (by omega) h3 hr hge
        rw [if_pos hge] at heq
        omega
      · rw [if_neg hge] at heq ⊢
        rw [heq]
        ring
  have hTargets : kTargets m (fun i => c * k i) = kTargets m k := by
    unfold kTargets
    rw [hEdge]
  have hE : kE m (fun i => c * k i) = kE m k := by
    unfold kE
    rw [hTargets]
  have hMatch : kMatchingNum m (fun i => c * k i) = kMatchingNum m k := by
    unfold kMatchingNum
    rw [hEdge]
  refine ⟨hval, hEdge, hTargets, hE, hMatch, ?_⟩
  unfold kMargin
  rw [hE, hMatch, hTargets]

/-! ## Small matching-number computations -/

lemma matchNum_mono {E₁ E₂ : Finset (ℕ × ℕ)} (h : E₁ ⊆ E₂) :
    matchNum E₁ ≤ matchNum E₂ := by
  apply matchNum_le
  intro M hM
  have hM2 : IsMatch E₂ M := ⟨Finset.Subset.trans hM.1 h, hM.2⟩
  exact le_matchNum hM2

lemma matchNum_congr {E₁ E₂ : Finset (ℕ × ℕ)} (h : E₁ = E₂) :
    matchNum E₁ = matchNum E₂ := by rw [h]

lemma matchNum_eq_zero_of_subset_empty {E : Finset (ℕ × ℕ)} (h : E ⊆ ∅) :
    matchNum E = 0 := by
  have hE : E = ∅ := Finset.subset_empty.mp h
  rw [hE]
  unfold matchNum
  have hm : IsMatch (∅ : Finset (ℕ × ℕ)) ∅ := by
    constructor
    · simp
    · intro e1 he1; simp at he1
  have hpow : (∅ : Finset (ℕ × ℕ)).powerset = {∅} := by simp
  rw [hpow]
  simp [hm, covIdx]

lemma matchNum_singleton (e : ℕ × ℕ) : matchNum {e} = covIdx {e} := by
  apply le_antisymm
  · apply matchNum_le
    intro M hM
    have hsub : M ⊆ {e} := hM.1
    by_cases hmem : e ∈ M
    · have hMeq : M = {e} := by
        ext x
        constructor
        · intro hx
          have hx' : x ∈ ({e} : Finset (ℕ × ℕ)) := hsub hx
          exact hx'
        · intro hx
          rw [Finset.mem_singleton] at hx
          rwa [hx]
      rw [hMeq]
    · have hMeq : M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hx' : x ∈ ({e} : Finset (ℕ × ℕ)) := hsub hx
        rw [Finset.mem_singleton] at hx'
        rw [hx'] at hx
        exact hmem hx
      rw [hMeq]
      simp [covIdx]
  · apply le_matchNum
    constructor
    · simp
    · intro e1 he1 e2 he2 hne
      simp only [Finset.mem_singleton] at he1 he2
      subst he1
      subst he2
      exact absurd rfl hne

lemma matchNum_singleton_loop (a : ℕ) :
    matchNum ({(a, a)} : Finset (ℕ × ℕ)) = 1 := by
  rw [matchNum_singleton]
  simp [covIdx, ep]

lemma matchNum_singleton_edge {a b : ℕ} (hab : a ≠ b) :
    matchNum ({(a, b)} : Finset (ℕ × ℕ)) = 2 := by
  rw [matchNum_singleton]
  unfold covIdx
  have hbi : ({(a, b)} : Finset (ℕ × ℕ)).biUnion ep = {a, b} := by
    ext x
    simp [ep]
  rw [hbi, Finset.card_insert_of_notMem]
  · simp
  · simp [hab]

lemma matchNum_pair_11_12 : matchNum ({(1, 1), (1, 2)} : Finset (ℕ × ℕ)) = 2 := by
  apply le_antisymm
  · apply matchNum_le
    intro M hM
    have hsingle : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 = e2 := by
      intro e1 he1 e2 he2
      by_contra hne
      have hdisj := hM.2 e1 he1 e2 he2 hne
      have hsub1 := hM.1 he1
      have hsub2 := hM.1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub1 hsub2
      rcases hsub1 with rfl | rfl <;> rcases hsub2 with rfl | rfl
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdisj
          (show (1 : ℕ) ∈ ep (1, 1) by simp [ep])
          (show (1 : ℕ) ∈ ep (1, 2) by simp [ep])
      · exact Finset.disjoint_left.mp hdisj
          (show (1 : ℕ) ∈ ep (1, 2) by simp [ep])
          (show (1 : ℕ) ∈ ep (1, 1) by simp [ep])
      · exact hne rfl
    have hcovle : covIdx M ≤ 2 := by
      by_cases hMempty : M = ∅
      · rw [hMempty]; simp [covIdx]
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hMempty
        have hMeq : M = {e} := by
          ext x
          constructor
          · intro hx; exact Finset.mem_singleton.mpr (hsingle x hx e he)
          · intro hx; rw [Finset.mem_singleton] at hx; rwa [hx]
        rw [hMeq]
        have hesub := hM.1 he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hesub
        rcases hesub with rfl | rfl
        · simp [covIdx, ep]
        · simp [covIdx, ep]
    exact hcovle
  · have hM : IsMatch ({(1, 1), (1, 2)} : Finset (ℕ × ℕ)) {(1, 2)} := by
      constructor
      · intro e he
        simp only [Finset.mem_singleton] at he
        rw [he]; simp
      · intro e1 he1 e2 he2 hne
        simp only [Finset.mem_singleton] at he1 he2
        rw [he1, he2] at hne
        exact absurd rfl hne
    have hle := le_matchNum hM
    have hcov : covIdx ({(1, 2)} : Finset (ℕ × ℕ)) = 2 := by
      simp [covIdx, ep]
    rw [hcov] at hle
    exact hle

lemma margin_eq_kMargin (S : NS) :
    margin S =
      ((S.mult - (KTargets S).card : ℕ) : ℤ) * (Kvm S : ℤ)
      - 2 * ((KTargets S).card : ℤ) := by
  unfold margin
  rw [← Kvm_eq_vm S, embeddingDim_eq_mult_sub_card_XcapD S,
    card_XcapD_eq_card_KTargets S]

lemma embeddingDim_eq_mult_sub_card_KTargets (S : NS) :
    S.embeddingDim = S.mult - (KTargets S).card := by
  rw [embeddingDim_eq_mult_sub_card_XcapD S, card_XcapD_eq_card_KTargets S]

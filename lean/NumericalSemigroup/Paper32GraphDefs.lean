import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper28MatchingBound
import NumericalSemigroup.Paper28LoopyIdentity

/-!
# Paper 32 graph section — definitions and basic lemmas

This module sets up the Eliahou graph `G(S)` of Paper 32
(`papers/wilf-etame-matching.tex`) on top of the existing
`NumericalSemigroup.NS` base and proves the elementary facts used by
`lem:loopy-classification`, `thm:vm-le2`, `prop:vm-le2-equality` and
`cor:vm-le2-wilf`:

* `X = Ap(S,m) \ {0}`, `D = S* + S*`, `X∩D = XD`;
* vertices `V(G(S))`, edges, loops, vertex degree `degS`, loopy matching
  number `vm`;
* the downset property of `X` (Eliahou's recalled Lemma 13, proved here);
* the edge-weight facts (surjectivity and distinctness on adjacent edges /
  loops, Eliahou's recalled Proposition 24 and Lemma 27, proved here);
* the degree law (Eliahou's recalled Proposition 44, proved here);
* the basic identity `m = e + |X∩D|` (Eliahou's recalled Proposition 10);
* the vertex/embedding-dimension cardinal inequality.
-/

namespace NumericalSemigroup
namespace Paper32

open Classical
open Paper28Section2 Paper28MatchingBound

noncomputable section

/-! ## Definitions -/

/-- `X = Ap(S,m) \ {0}`: the nonzero Apéry elements. -/
def X (S : NS) : Finset ℕ := S.apery.erase 0

/-- `x` is a sum of two nonzero elements of `S` (`x ∈ D = S* + S*`). -/
def IsDec (S : NS) (x : ℕ) : Prop :=
  ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z

/-- `X ∩ D`, the set of decomposable nonzero Apéry elements. -/
def XD (S : NS) : Finset ℕ := (X S).filter (IsDec S)

/-- A loop at `x` of `G(S)`: `x ∈ X` and `2x ∈ X`. -/
def loopAt (S : NS) (x : ℕ) : Prop := x ∈ X S ∧ 2 * x ∈ X S

/-- A true edge `{x,y}` of `G(S)` (with `x ≠ y`). -/
def IsEdge (S : NS) (x y : ℕ) : Prop :=
  x ∈ X S ∧ y ∈ X S ∧ x ≠ y ∧ x + y ∈ X S

/-- The vertex set `V(G(S))`: endpoints of pairs in `X` whose sum lies in `X`. -/
def V (S : NS) : Finset ℕ :=
  (X S).filter (fun x => 2 * x ∈ X S ∨ ∃ y ∈ X S, y ≠ x ∧ x + y ∈ X S)

/-- The degree of a vertex `x` in the loopy graph `G(S)` (a loop counts once). -/
def degS (S : NS) (x : ℕ) : ℕ :=
  ((X S).filter (fun y => x + y ∈ X S)).card

/-! ## Membership and elementary facts -/

lemma mem_X (S : NS) {x : ℕ} : x ∈ X S ↔ x ∈ S.apery ∧ x ≠ 0 := by
  unfold X
  simp [Finset.mem_erase, and_comm]

lemma mem_XD (S : NS) {x : ℕ} : x ∈ XD S ↔ x ∈ X S ∧ IsDec S x := by
  unfold XD
  exact Finset.mem_filter

lemma mem_V (S : NS) {x : ℕ} :
    x ∈ V S ↔
      x ∈ X S ∧ (2 * x ∈ X S ∨ ∃ y ∈ X S, y ≠ x ∧ x + y ∈ X S) := by
  unfold V
  exact Finset.mem_filter

lemma X_mem_apery (S : NS) {x : ℕ} (hx : x ∈ X S) : x ∈ S.apery :=
  ((mem_X S).mp hx).1

lemma X_mem_S (S : NS) {x : ℕ} (hx : x ∈ X S) : x ∈ S :=
  ((S.mem_apery).mp (X_mem_apery S hx)).1

lemma X_pos (S : NS) {x : ℕ} (hx : x ∈ X S) : 0 < x :=
  Nat.pos_of_ne_zero ((mem_X S).mp hx).2

lemma X_card_graph (S : NS) : (X S).card = S.mult - 1 := by
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).mpr S.isApery_zero
  unfold X
  rw [Finset.card_erase_of_mem h0, S.apery_card]

lemma mult_not_mem_X (S : NS) : S.mult ∉ X S := by
  intro h
  have hap : S.mult ∈ S.apery := X_mem_apery S h
  rw [S.mem_apery] at hap
  obtain ⟨_, hcond⟩ := hap
  rcases hcond with hlt | hnot
  · exact lt_irrefl _ hlt
  · have h0 : S.mult - S.mult = 0 := Nat.sub_self _
    rw [h0] at hnot
    exact hnot S.zero_mem

lemma V_subset_X (S : NS) : V S ⊆ X S := by
  intro x hx
  exact ((mem_V S).mp hx).1

lemma XD_subset_X (S : NS) : XD S ⊆ X S := by
  intro x hx
  exact ((mem_XD S).mp hx).1

lemma mem_V_of_loop (S : NS) {x : ℕ} (hx : x ∈ X S) (hl : 2 * x ∈ X S) :
    x ∈ V S := by
  rw [mem_V]
  exact ⟨hx, Or.inl hl⟩

lemma mem_V_of_edge (S : NS) {x y : ℕ} (hx : x ∈ X S) (hy : y ∈ X S)
    (hne : x ≠ y) (hsum : x + y ∈ X S) : x ∈ V S ∧ y ∈ V S := by
  constructor
  · rw [mem_V]
    exact ⟨hx, Or.inr ⟨y, hy, hne.symm, hsum⟩⟩
  · rw [mem_V]
    exact ⟨hy, Or.inr ⟨x, hx, hne, by rwa [add_comm]⟩⟩

/-! ## The downset property (Eliahou, Lemma 13) -/

lemma mem_X_of_add_left (S : NS) {x y z : ℕ} (hx : x ∈ X S)
    (hy : y ∈ S) (hz : z ∈ S) (hypos : 0 < y) (hzpos : 0 < z)
    (heq : x = y + z) : y ∈ X S := by
  have hxap : x ∈ S.apery := X_mem_apery S hx
  have hxap' := (S.mem_apery).mp hxap
  refine (mem_X S).mpr ⟨(S.mem_apery).mpr ⟨hy, ?_⟩, ne_of_gt hypos⟩
  by_cases hlt : y < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    have hyge : S.mult ≤ y := Nat.le_of_not_gt hlt
    have hxge : S.mult ≤ x := by omega
    have hxsub : x - S.mult ∈ S := by
      have hxeq : x - S.mult = (y - S.mult) + z := by omega
      rw [hxeq]
      exact S.add_mem hsub hz
    rcases hxap'.2 with hxlt | hxnot
    · omega
    · exact hxnot hxsub

/-- Eliahou's downset property: if `x ∈ X` and `x = y + z` with `y,z ∈ S*`,
then `y,z ∈ X`. -/
lemma downset_X (S : NS) {x y z : ℕ} (hx : x ∈ X S)
    (hy : y ∈ S) (hz : z ∈ S) (hypos : 0 < y) (hzpos : 0 < z)
    (heq : x = y + z) : y ∈ X S ∧ z ∈ X S := by
  constructor
  · exact mem_X_of_add_left S hx hy hz hypos hzpos heq
  · exact mem_X_of_add_left S hx hz hy hzpos hypos (by omega)

/-! ## Edge weights (Eliahou, Proposition 24 and Lemma 27) -/

/-- Every edge weight `x + y` is decomposable and in `X`, hence in `X ∩ D`. -/
lemma weight_mem_XD (S : NS) {x y : ℕ} (hx : x ∈ X S) (hy : y ∈ X S)
    (hsum : x + y ∈ X S) : x + y ∈ XD S := by
  rw [mem_XD]
  refine ⟨hsum, x, y, X_mem_S S hx, X_mem_S S hy, X_pos S hx, X_pos S hy, rfl⟩

/-- Surjectivity of the edge-weight map onto `X ∩ D`, with endpoints in `V`. -/
lemma exists_vertex_edge_of_mem_XD (S : NS) {w : ℕ} (hw : w ∈ XD S) :
    ∃ x ∈ V S, ∃ y ∈ V S, x ≤ y ∧ x + y = w ∧ (x = y ∨ IsEdge S x y) := by
  have hw' := (mem_XD S).mp hw
  obtain ⟨hXw, hdec⟩ := hw'
  obtain ⟨a, b, haS, hbS, hapos, hbpos, hab⟩ := hdec
  have hdist := downset_X S hXw haS hbS hapos hbpos hab
  obtain ⟨haX, hbX⟩ := hdist
  have habX : a + b ∈ X S := by rw [← hab]; exact hXw
  have hmemV : a ∈ V S ∧ b ∈ V S := by
    by_cases hEq : a = b
    · have h2eq : 2 * a = a + b := by omega
      have h2a : 2 * a ∈ X S := by rw [h2eq]; exact habX
      have h2b : 2 * b ∈ X S := by rw [← hEq]; exact h2a
      exact ⟨mem_V_of_loop S haX h2a, mem_V_of_loop S hbX h2b⟩
    · exact mem_V_of_edge S haX hbX hEq habX
  rcases le_total a b with hle | hle
  · refine ⟨a, hmemV.1, b, hmemV.2, hle, hab.symm, ?_⟩
    by_cases hEq : a = b
    · exact Or.inl hEq
    · exact Or.inr ⟨haX, hbX, hEq, habX⟩
  · refine ⟨b, hmemV.2, a, hmemV.1, hle, by omega, ?_⟩
    by_cases hEq' : a = b
    · exact Or.inl hEq'.symm
    · exact Or.inr ⟨hbX, haX, fun h => hEq' h.symm, by rw [add_comm]; exact habX⟩

/-- Distinct unordered edges sharing an endpoint have distinct weights
(cancellation of addition; oriented formulation). -/
lemma weight_ne_of_shared_left (S : NS) {c y y' : ℕ} (hy : y ≠ y') :
    c + y ≠ c + y' := by
  omega

/-- Two distinct loops have distinct weights. -/
lemma loop_weight_ne (S : NS) {x y : ℕ} (hxy : x ≠ y) :
    2 * x ≠ 2 * y := by
  omega

/-! ## The degree law (Eliahou, Proposition 44) -/

/-- If `u,v` are vertices, `u ≠ v` and `v = u + w` with `w ∈ S*`, then
`deg(u) > deg(v)`. -/
lemma degS_lt_of_add (S : NS) {u v w : ℕ}
    (hu : u ∈ V S) (hv : v ∈ V S) (hne : u ≠ v)
    (hwS : w ∈ S) (hwpos : 0 < w) (heq : v = u + w) :
    degS S v < degS S u := by
  have huX : u ∈ X S := ((mem_V S).mp hu).1
  have hvX : v ∈ X S := ((mem_V S).mp hv).1
  have huS : u ∈ S := X_mem_S S huX
  have hu_pos : 0 < u := X_pos S huX
  -- `w ∈ X` by downset applied to `v = u + w`
  have hwX : w ∈ X S :=
    (downset_X S hvX huS hwS hu_pos hwpos heq).2
  let A : Finset ℕ := (X S).filter (fun y => v + y ∈ X S)
  let B : Finset ℕ := (X S).filter (fun y => u + y ∈ X S)
  have hsub : A.image (fun y => w + y) ⊆ B := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hyA, rfl⟩ := hz
    rw [Finset.mem_filter] at hyA
    obtain ⟨hyX, hvy⟩ := hyA
    have hyS : y ∈ S := X_mem_S S hyX
    have hypos : 0 < y := X_pos S hyX
    have hwyS : w + y ∈ S := S.add_mem hwS hyS
    have hwypos : 0 < w + y := by omega
    have heq2 : v + y = u + (w + y) := by omega
    have hwyX : w + y ∈ X S :=
      (downset_X S hvy huS hwyS hu_pos hwypos heq2).2
    rw [Finset.mem_filter]
    refine ⟨hwyX, ?_⟩
    have : u + (w + y) = v + y := by omega
    rw [this]
    exact hvy
  have hwB : w ∈ B := by
    rw [Finset.mem_filter]
    refine ⟨hwX, ?_⟩
    have : u + w = v := by omega
    rw [this]
    exact hvX
  have hw_not : w ∉ A.image (fun y => w + y) := by
    intro hwim
    rw [Finset.mem_image] at hwim
    obtain ⟨y, hyA, hyeq⟩ := hwim
    have hyX : y ∈ X S := (Finset.mem_filter.mp hyA).1
    have hypos : 0 < y := X_pos S hyX
    omega
  have hcard_img : (A.image (fun y => w + y)).card = A.card := by
    apply Finset.card_image_of_injective
    intro y1 y2 h
    simp only at h
    omega
  have hsubset : insert w (A.image (fun y => w + y)) ⊆ B := by
    intro z hz
    rw [Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact hwB
    · exact hsub hz
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hw_not, hcard_img] at hc
  show A.card < B.card
  omega

/-! ## Eliahou's identity `m = e + |X ∩ D|` (Proposition 10, counted part) -/

lemma mem_primitives_of_X_not_XD (S : NS) {x : ℕ} (hx : x ∈ X S)
    (hxd : x ∉ XD S) : x ∈ S.primitives := by
  have hx' := (mem_X S).mp hx
  obtain ⟨hxap, hxne⟩ := hx'
  have hxS : x ∈ S := (S.mem_apery).mp hxap |>.1
  have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
  rw [S.mem_primitives]
  refine ⟨hxS, hxpos, ?_⟩
  intro y z hy hz hypos hzpos heq
  exact hxd ((mem_XD S).mpr ⟨hx, ⟨y, z, hy, hz, hypos, hzpos, heq⟩⟩)

lemma mem_X_of_primitive (S : NS) {p : ℕ} (hp : p ∈ S.primitives)
    (hpm : p ≠ S.mult) : p ∈ X S := by
  have hp' := (S.mem_primitives).mp hp
  obtain ⟨hpS, hppos, hprim⟩ := hp'
  have hpap : p ∈ S.apery := by
    rw [S.mem_apery]
    refine ⟨hpS, ?_⟩
    by_cases hlt : p < S.mult
    · exact Or.inl hlt
    · right
      intro hsub
      have hge : S.mult ≤ p := Nat.le_of_not_gt hlt
      have hpos : 0 < p - S.mult := by omega
      have heq : p = S.mult + (p - S.mult) := by omega
      exact hprim S.mult (p - S.mult) S.mult_mem hsub S.mult_pos hpos heq
  rw [mem_X]
  exact ⟨hpap, ne_of_gt hppos⟩

lemma X_diff_XD_eq (S : NS) : X S \ XD S = S.primitives.erase S.mult := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxX, hxnot⟩ := hx
    have hprim := mem_primitives_of_X_not_XD S hxX hxnot
    rw [Finset.mem_erase]
    refine ⟨?_, hprim⟩
    intro hxm
    rw [hxm] at hxX
    exact mult_not_mem_X S hxX
  · intro hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hxm, hprim⟩ := hx
    have hxX := mem_X_of_primitive S hprim hxm
    rw [Finset.mem_sdiff]
    refine ⟨hxX, ?_⟩
    intro hxd
    obtain ⟨y, z, hy, hz, hypos, hzpos, heq⟩ := (mem_XD S).mp hxd |>.2
    exact ((S.mem_primitives).mp hprim).2.2 y z hy hz hypos hzpos heq

/-- Eliahou's identity `m = e + |X ∩ D|` (the counted part of Proposition 10). -/
theorem mult_eq_embeddingDim_add_XD (S : NS) :
    S.mult = S.embeddingDim + (XD S).card := by
  have hcardX : (X S).card = S.mult - 1 := X_card_graph S
  have hdisj : Disjoint (XD S) (X S \ XD S) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  have hunion : XD S ∪ (X S \ XD S) = X S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact XD_subset_X S h
      · exact h.1
    · intro hx
      by_cases h : x ∈ XD S
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  have hsplit : (X S).card = (XD S).card + (X S \ XD S).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [X_diff_XD_eq, Finset.card_erase_of_mem S.mult_mem_primitives] at hsplit
  have he1 : 1 ≤ S.primitives.card :=
    Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
  have hm1 : 1 ≤ S.mult := Nat.succ_le_iff.mpr S.mult_pos
  unfold NS.embeddingDim
  omega

/-! ## The cardinal vertex bound -/

/-- For any subset `Vt ⊆ X`, `|Vt| + 1 ≤ e + |Vt ∩ (X∩D)|`. -/
lemma card_add_one_le_embeddingDim_add_inter (S : NS) {Vt : Finset ℕ}
    (hVt : Vt ⊆ X S) :
    Vt.card + 1 ≤ S.embeddingDim + (Vt ∩ XD S).card := by
  have hDsub : XD S ⊆ X S := XD_subset_X S
  have hunion_sub : Vt ∪ XD S ⊆ X S := Finset.union_subset hVt hDsub
  have hcard_le : (Vt ∪ XD S).card ≤ (X S).card := Finset.card_le_card hunion_sub
  have hcardX : (X S).card = S.mult - 1 := X_card_graph S
  have h_int := Finset.card_union_add_card_inter Vt (XD S)
  have hm := mult_eq_embeddingDim_add_XD S
  have hmpos : 0 < S.mult := S.mult_pos
  omega

lemma card_V_add_one_le_embeddingDim_add_inter_V (S : NS) :
    (V S).card + 1 ≤ S.embeddingDim + ((V S) ∩ XD S).card :=
  card_add_one_le_embeddingDim_add_inter S (V_subset_X S)

end

end Paper32
end NumericalSemigroup

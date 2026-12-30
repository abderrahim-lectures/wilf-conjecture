import NumericalSemigroup.Paper16TwoGen
import NumericalSemigroup.Paper17D8
import NumericalSemigroup.Paper28LoopyIdentity

/-!
# Paper 19: structure of Eliahou's loopy graph

This draft proves the weight-fibre bounds and the two-generator half-graph
formula. Edges use the existing canonical representation `(x,y)` with
`x ≤ y`; in particular a loop is a diagonal pair.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper19

open _root_.NumericalSemigroup.Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The fibre of the weight map above `z`. -/
def weightFibre (S : NS) (z : ℕ) : Finset (ℕ × ℕ) :=
  S.eliahouEdges.filter (fun p => p.1 + p.2 = z)

lemma mem_weightFibre {S : NS} {z : ℕ} {p : ℕ × ℕ} :
    p ∈ weightFibre S z ↔ p ∈ S.eliahouEdges ∧ p.1 + p.2 = z := by
  simp only [weightFibre, Finset.mem_filter]

lemma left_mem_vertices_of_mem_edges {S : NS} {p : ℕ × ℕ}
    (hp : p ∈ S.eliahouEdges) : p.1 ∈ S.eliahouVertices := by
  have h := NS.mem_schurPairs.mp hp
  apply Finset.mem_filter.mpr
  exact ⟨h.1, h.2.1, p.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

lemma right_mem_vertices_of_mem_edges {S : NS} {p : ℕ × ℕ}
    (hp : p ∈ S.eliahouEdges) : p.2 ∈ S.eliahouVertices := by
  have h := NS.mem_schurPairs.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨h.2.2.1, h.2.2.2.1, p.1, h.1, h.2.1, ?_⟩
  rw [Nat.add_comm]
  exact h.2.2.2.2.2

/-- The left endpoint and the weight determine a canonical edge. -/
lemma eq_of_mem_weightFibre_left {S : NS} {z : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ weightFibre S z) (hq : q ∈ weightFibre S z)
    (hfst : p.1 = q.1) : p = q := by
  have hp' := (mem_weightFibre.mp hp).2
  have hq' := (mem_weightFibre.mp hq).2
  apply Prod.ext hfst
  omega

/-- The right endpoint and the weight determine a canonical edge. -/
lemma eq_of_mem_weightFibre_right {S : NS} {z : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ weightFibre S z) (hq : q ∈ weightFibre S z)
    (hsnd : p.2 = q.2) : p = q := by
  have hp' := (mem_weightFibre.mp hp).2
  have hq' := (mem_weightFibre.mp hq).2
  apply Prod.ext
  · omega
  · exact hsnd

/-- Two edges of a fibre sharing an endpoint are equal. -/
lemma eq_of_mem_weightFibre_of_shared_endpoint {S : NS} {z x : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ weightFibre S z) (hq : q ∈ weightFibre S z)
    (hpx : p.1 = x ∨ p.2 = x) (hqx : q.1 = x ∨ q.2 = x) : p = q := by
  have hpw := (mem_weightFibre.mp hp).2
  have hqw := (mem_weightFibre.mp hq).2
  have hple := (NS.mem_schurPairs.mp (mem_weightFibre.mp hp).1).2.2.2.2.1
  have hqle := (NS.mem_schurPairs.mp (mem_weightFibre.mp hq).1).2.2.2.2.1
  rcases hpx with hpx | hpx <;> rcases hqx with hqx | hqx
  · exact eq_of_mem_weightFibre_left hp hq (hpx.trans hqx.symm)
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega
  · exact eq_of_mem_weightFibre_right hp hq (hpx.trans hqx.symm)

/-- At most one loop has a given weight. -/
lemma loop_unique_in_weightFibre {S : NS} {z : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ weightFibre S z) (hq : q ∈ weightFibre S z)
    (hploop : p.1 = p.2) (hqloop : q.1 = q.2) : p = q := by
  have hpw := (mem_weightFibre.mp hp).2
  have hqw := (mem_weightFibre.mp hq).2
  have heq : p.1 = q.1 := by omega
  exact eq_of_mem_weightFibre_left hp hq heq

/-- A weight fibre has at most `ceil(|V|/2)` edges. -/
theorem card_weightFibre_le (S : NS) (z : ℕ) :
    (weightFibre S z).card ≤ (S.eliahouVertices.card + 1) / 2 := by
  classical
  let R := weightFibre S z
  let L := R.image Prod.fst
  let T := R.image Prod.snd
  have hLcard : L.card = R.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    exact eq_of_mem_weightFibre_left hp hq heq
  have hTcard : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    exact eq_of_mem_weightFibre_right hp hq heq
  have hinter : (L ∩ T).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have key : ∀ x : ℕ, x ∈ L ∩ T → 2 * x = z := by
      intro x hx
      have hx' := Finset.mem_inter.mp hx
      rcases Finset.mem_image.mp hx'.1 with ⟨p, hp, hpx⟩
      rcases Finset.mem_image.mp hx'.2 with ⟨q, hq, hqx⟩
      have hpw := (mem_weightFibre.mp hp).2
      have hqw := (mem_weightFibre.mp hq).2
      have hple := (NS.mem_schurPairs.mp (mem_weightFibre.mp hp).1).2.2.2.2.1
      have hqle := (NS.mem_schurPairs.mp (mem_weightFibre.mp hq).1).2.2.2.2.1
      omega
    have ha2 := key a ha
    have hb2 := key b hb
    omega
  have hsubset : L ∪ T ⊆ S.eliahouVertices := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxT
    · rcases Finset.mem_image.mp hxL with ⟨p, hp, rfl⟩
      exact left_mem_vertices_of_mem_edges (mem_weightFibre.mp hp).1
    · rcases Finset.mem_image.mp hxT with ⟨p, hp, rfl⟩
      exact right_mem_vertices_of_mem_edges (mem_weightFibre.mp hp).1
  have hcardU := Finset.card_le_card hsubset
  have hunion := Finset.card_union_add_card_inter L T
  rw [hLcard, hTcard] at hunion
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
  change R.card * 2 ≤ S.eliahouVertices.card + 1
  omega

/-- The edge set is the disjoint union of its weight fibres. -/
theorem card_edges_eq_sum_weightFibres (S : NS) :
    S.eliahouEdges.card =
      ∑ z ∈ S.decomposableApery, (weightFibre S z).card := by
  classical
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp
  have himg := NS.image_weight_eliahouEdges S
  have hmem : p.1 + p.2 ∈ S.eliahouEdges.image (fun p => p.1 + p.2) :=
    Finset.mem_image_of_mem _ hp
  rwa [himg] at hmem

/-- **Paper 19, `thm:weightfibres`, edge-count bound.** -/
theorem card_edges_le_decomposable_mul_ceil (S : NS) :
    S.eliahouEdges.card ≤
      S.decomposableApery.card * ((S.eliahouVertices.card + 1) / 2) := by
  rw [card_edges_eq_sum_weightFibres]
  calc
    (∑ z ∈ S.decomposableApery, (weightFibre S z).card) ≤
        ∑ _z ∈ S.decomposableApery, (S.eliahouVertices.card + 1) / 2 := by
      exact Finset.sum_le_sum (fun z _hz => card_weightFibre_le S z)
    _ = S.decomposableApery.card * ((S.eliahouVertices.card + 1) / 2) := by
      simp

/-- Edges incident with a fixed Apéry element, including a possible loop. -/
def incidentEdges (S : NS) (x : ℕ) : Finset (ℕ × ℕ) :=
  S.eliahouEdges.filter (fun p => p.1 = x ∨ p.2 = x)

lemma mem_incidentEdges {S : NS} {x : ℕ} {p : ℕ × ℕ} :
    p ∈ incidentEdges S x ↔ p ∈ S.eliahouEdges ∧ (p.1 = x ∨ p.2 = x) := by
  simp only [incidentEdges, Finset.mem_filter]

/-- The weight map is injective on the star of a vertex. -/
theorem card_incidentEdges_le (S : NS) (x : ℕ) :
    (incidentEdges S x).card ≤ S.decomposableApery.card := by
  classical
  let I := incidentEdges S x
  let wt := fun p : ℕ × ℕ => p.1 + p.2
  have himgcard : (I.image wt).card = I.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    have hpE := (mem_incidentEdges.mp hp).1
    have hqE := (mem_incidentEdges.mp hq).1
    have hpz : p ∈ weightFibre S (wt p) := mem_weightFibre.mpr ⟨hpE, rfl⟩
    have hqz : q ∈ weightFibre S (wt p) := by
      apply mem_weightFibre.mpr
      exact ⟨hqE, heq.symm⟩
    exact eq_of_mem_weightFibre_of_shared_endpoint hpz hqz
      (mem_incidentEdges.mp hp).2 (mem_incidentEdges.mp hq).2
  have hsub : I.image wt ⊆ S.decomposableApery := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have himg := NS.image_weight_eliahouEdges S
    have hmem : wt p ∈ S.eliahouEdges.image wt :=
      Finset.mem_image_of_mem _ (mem_incidentEdges.mp hp).1
    rwa [himg] at hmem
  calc
    I.card = (I.image wt).card := himgcard.symm
    _ ≤ S.decomposableApery.card := Finset.card_le_card hsub

/-- Distinct loops have distinct weights, so there are at most `d` loops. -/
theorem eliahouLambda_le_decomposable (S : NS) :
    S.eliahouLambda ≤ S.decomposableApery.card := by
  classical
  let wt := fun p : ℕ × ℕ => p.1 + p.2
  have himgcard : (S.eliahouLoops.image wt).card = S.eliahouLoops.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    have hpE := (Finset.mem_filter.mp hp).1
    have hqE := (Finset.mem_filter.mp hq).1
    have hpz : p ∈ weightFibre S (wt p) := mem_weightFibre.mpr ⟨hpE, rfl⟩
    have hqz : q ∈ weightFibre S (wt p) := mem_weightFibre.mpr ⟨hqE, heq.symm⟩
    exact loop_unique_in_weightFibre hpz hqz
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hsub : S.eliahouLoops.image wt ⊆ S.decomposableApery := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have himg := NS.image_weight_eliahouEdges S
    have hmem : wt p ∈ S.eliahouEdges.image wt :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
    rwa [himg] at hmem
  unfold NS.eliahouLambda
  calc
    S.eliahouLoops.card = (S.eliahouLoops.image wt).card := himgcard.symm
    _ ≤ S.decomposableApery.card := Finset.card_le_card hsub

/-- The lower edge bound and its exact equality criterion. -/
theorem card_edges_ge_and_eq_iff_weight_injective (S : NS) :
    S.decomposableApery.card ≤ S.eliahouEdges.card ∧
    (S.eliahouEdges.card = S.decomposableApery.card ↔
      Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) S.eliahouEdges) := by
  classical
  refine ⟨NS.card_decomposableApery_le_card_edges S, ?_⟩
  let wt := fun p : ℕ × ℕ => p.1 + p.2
  have himg : S.eliahouEdges.image wt = S.decomposableApery :=
    NS.image_weight_eliahouEdges S
  constructor
  · intro hcard
    apply Finset.card_image_iff.mp
    rw [himg, ← hcard]
  · intro hinj
    have hcard : (S.eliahouEdges.image wt).card = S.eliahouEdges.card :=
      Finset.card_image_iff.mpr hinj
    rw [himg] at hcard
    exact hcard.symm

/-- **Paper 19, `thm:weightfibres`, collected statement.** -/
theorem thm_weightfibres (S : NS) :
    S.eliahouEdges.card ≤
        S.decomposableApery.card * ((S.eliahouVertices.card + 1) / 2) ∧
    S.eliahouLambda ≤ S.decomposableApery.card ∧
    (∀ x : ℕ, (incidentEdges S x).card ≤ S.decomposableApery.card) ∧
    S.decomposableApery.card ≤ S.eliahouEdges.card ∧
    (S.eliahouEdges.card = S.decomposableApery.card ↔
      Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) S.eliahouEdges) := by
  exact ⟨card_edges_le_decomposable_mul_ceil S,
    eliahouLambda_le_decomposable S,
    card_incidentEdges_le S,
    card_edges_ge_and_eq_iff_weight_injective S⟩

/-! ## Loopy graphs and the two-generator half-graph -/

/-- Adjacency of Eliahou's loopy graph on its actual vertex type. -/
def EliahouAdj (S : NS) : ↥S.eliahouVertices → ↥S.eliahouVertices → Prop :=
  fun x y => x.1 + y.1 ∈ S.apery

/-- The half-graph `H_n`, with vertices `1,…,n` encoded by `Fin n`.
Loops are included by allowing the two arguments to coincide. -/
def HalfGraphAdj (n : ℕ) : Fin n → Fin n → Prop :=
  fun i j => (i.1 + 1) + (j.1 + 1) ≤ n + 1

/-- Sums of Apéry multiples of `b` lie in the Apéry set exactly when the
sum of their coefficients is below the multiplicity. -/
lemma twoGen_add_mem_apery_iff (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i j : ℕ) :
    i * b + j * b ∈ (twoGenNS a b ha hab hcop).apery ↔ i + j < a := by
  constructor
  · intro h
    rcases (mem_twoGenNS_apery_iff a b ha hab hcop).mp h with ⟨k, hka, hk⟩
    have hb0 : 0 < b := by omega
    have heq : k = i + j := by
      apply Nat.mul_right_cancel hb0
      rw [Nat.add_mul]
      exact hk
    omega
  · intro h
    apply (mem_twoGenNS_apery_iff a b ha hab hcop).mpr
    exact ⟨i + j, h, by rw [Nat.add_mul]⟩

/-- The vertices are precisely `b,2b,…,(a-2)b`. -/
lemma twoGen_mul_mem_vertices_iff (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i : ℕ) :
    i * b ∈ (twoGenNS a b ha hab hcop).eliahouVertices ↔ 1 ≤ i ∧ i + 1 < a := by
  let S := twoGenNS a b ha hab hcop
  have hb0 : 0 < b := by omega
  constructor
  · intro hx
    have hx' := Finset.mem_filter.mp hx
    rcases hx'.2.2 with ⟨y, hyap, hy0, hxyap⟩
    rcases (mem_twoGenNS_apery_iff a b ha hab hcop).mp hx'.1 with ⟨i', hi'a, hi'eq⟩
    rcases (mem_twoGenNS_apery_iff a b ha hab hcop).mp hyap with ⟨j, hja, hjeq⟩
    have hii : i' = i := Nat.mul_right_cancel hb0 hi'eq
    subst i'
    have hjy : j * b = y := hjeq
    have hjpos : 0 < j := by
      by_contra hzero
      have : j = 0 := by omega
      subst j
      simp at hjy
      exact hy0 hjy.symm
    have hsum : i + j < a := by
      apply (twoGen_add_mem_apery_iff a b ha hab hcop i j).mp
      rwa [hjy]
    have hipos : 0 < i := by
      by_contra hzero
      have : i = 0 := by omega
      subst i
      exact hx'.2.1 (by simp)
    omega
  · rintro ⟨hi1, hia⟩
    have hiap : i * b ∈ S.apery :=
      (mem_twoGenNS_apery_iff a b ha hab hcop).mpr ⟨i, by omega, rfl⟩
    have hbap : b ∈ S.apery := by
      have h := (mem_twoGenNS_apery_iff a b ha hab hcop (x := 1 * b)).mpr
        ⟨1, by omega, rfl⟩
      simpa using h
    apply Finset.mem_filter.mpr
    refine ⟨hiap, by positivity, b, hbap, by positivity, ?_⟩
    have hsum := (twoGen_add_mem_apery_iff a b ha hab hcop i 1).mpr (by simpa using hia)
    simpa only [Nat.one_mul] using hsum

/-- The graph map `i ↦ (i+1)b` on `Fin (a-2)`. -/
def twoGenVertexMap (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : Fin (a - 2) →
      ↥(twoGenNS a b ha hab hcop).eliahouVertices :=
  fun i => ⟨(i.1 + 1) * b,
    (twoGen_mul_mem_vertices_iff a b ha hab hcop (i.1 + 1)).mpr (by omega)⟩

/-- The graph map is a bijection onto the Eliahou vertices. -/
def twoGenVertexEquiv (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : Fin (a - 2) ≃
      ↥(twoGenNS a b ha hab hcop).eliahouVertices :=
  Equiv.ofBijective (twoGenVertexMap a b ha hab hcop) (by
    constructor
    · intro i j hij
      apply Fin.ext
      have hval := congrArg Subtype.val hij
      change (i.1 + 1) * b = (j.1 + 1) * b at hval
      have hb0 : 0 < b := by omega
      have := Nat.mul_right_cancel hb0 hval
      omega
    · intro x
      have hxap := (Finset.mem_filter.mp x.2).1
      rcases (mem_twoGenNS_apery_iff a b ha hab hcop).mp hxap with ⟨k, hka, hk⟩
      have hv := (twoGen_mul_mem_vertices_iff a b ha hab hcop k).mp (by
        rw [hk]
        exact x.2)
      let i : Fin (a - 2) := ⟨k - 1, by omega⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      change (k - 1 + 1) * b = x.1
      rw [show k - 1 + 1 = k by omega]
      exact hk)

@[simp] lemma twoGenVertexEquiv_apply (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i : Fin (a - 2)) :
    twoGenVertexEquiv a b ha hab hcop i = twoGenVertexMap a b ha hab hcop i := rfl

/-- **Paper 19, `prop:twogen`.**  Two-generated semigroups have exactly the
half-graph `H_{a-2}`, loops included. -/
theorem prop_twogen (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    ∃ e : Fin (a - 2) ≃ ↥(twoGenNS a b ha hab hcop).eliahouVertices,
      ∀ i j, HalfGraphAdj (a - 2) i j ↔
        EliahouAdj (twoGenNS a b ha hab hcop) (e i) (e j) := by
  refine ⟨twoGenVertexEquiv a b ha hab hcop, ?_⟩
  intro i j
  change (i.1 + 1 + (j.1 + 1) ≤ a - 2 + 1) ↔
    (i.1 + 1) * b + (j.1 + 1) * b ∈ (twoGenNS a b ha hab hcop).apery
  rw [twoGen_add_mem_apery_iff]
  omega

/-- Every half-graph occurs, using consecutive coprime generators. -/
theorem every_halfGraph_occurs (n : ℕ) :
    ∃ S : NS, ∃ e : Fin n ≃ ↥S.eliahouVertices,
      ∀ i j, HalfGraphAdj n i j ↔ EliahouAdj S (e i) (e j) := by
  have hcop : Nat.Coprime (n + 2) (n + 3) := by
    rw [show n + 3 = 1 + (n + 2) by omega, Nat.coprime_add_self_right]
    exact Nat.coprime_one_right _
  let S := twoGenNS (n + 2) (n + 3) (by omega) (by omega) hcop
  have h := prop_twogen (n + 2) (n + 3) (by omega) (by omega) hcop
  have hsub : n + 2 - 2 = n := by omega
  rw [hsub] at h
  exact ⟨S, h⟩

/-! ## The almost-symmetric reflection -/

/-- The reflection `x ↦ F+m-x` on natural numbers. -/
def asReflection (S : NS) (x : ℕ) : ℕ := S.frob + S.mult - x

/-- Almost symmetry in the standard genus/type form. -/
abbrev IsAlmostSymmetric (S : NS) : Prop := Paper17D8.D8IsAlmostSymmetric S

/-- The reflection of every graph vertex is again a graph vertex. -/
theorem as_reflection_mem_vertices (S : NS) (ha : IsAlmostSymmetric S)
    {x : ℕ} (hx : x ∈ S.eliahouVertices) :
    asReflection S x ∈ S.eliahouVertices := by
  rw [NS.eliahouVertices_eq_nonMaximalQ] at hx ⊢
  have hx' : x ∈ S.nonMaximalQ := hx
  have hxQ := (Finset.mem_filter.mp hx').1
  have hxap := (NS.mem_Q.mp hxQ).1
  have hx0 := (NS.mem_Q.mp hxQ).2
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
  have hxS : x ∈ S := ((S.mem_apery).1 hxap).1
  have hxnotmax : x ∉ S.maximalQ := by
    intro hmax
    exact (Finset.mem_filter.mp hmax).2 (Finset.mem_filter.mp hx').2
  have hmpos := S.mult_pos
  have hxm : S.mult < x := by
    have hge := S.mult_le hxS hxpos
    by_contra hnot
    have heq : x = S.mult := by omega
    subst x
    rcases ((S.mem_apery).1 hxap).2 with hlt | hsub
    · omega
    · have hz : S.mult - S.mult = 0 := Nat.sub_self _
      exact hsub (by simpa [hz] using S.zero_mem)
  have hyS : x - S.mult ∉ S := by
    rcases ((S.mem_apery).1 hxap).2 with hlt | hsub
    · omega
    · exact hsub
  have hypos : 0 < x - S.mult := by omega
  have hyPF : x - S.mult ∉ PF S := by
    intro hy
    apply hxnotmax
    apply (maximalQ_iff_PF_add_mult S x).mpr
    exact ⟨x - S.mult, hy, by omega⟩
  have hxFrobMax : x ≠ S.frob + S.mult := by
    intro heq
    apply hxnotmax
    apply (maximalQ_iff_PF_add_mult S x).mpr
    exact ⟨S.frob, Paper17D8.D8frob_mem_PF S, heq⟩
  have hyF : x - S.mult < S.frob := by
    have hle := S.apery_le_frob_add_mult hxap
    omega
  have hrefS : S.frob - (x - S.mult) ∈ S := by
    by_contra hgap
    have hsecond : x - S.mult ∈ Paper17D8.D8SecondTypeGaps S :=
      (Paper17D8.D8mem_secondTypeGaps).mpr ⟨hyS, hgap⟩
    apply hyPF
    rw [Paper17D8.D8almost_PF_eq_insert_frob_secondType S ha]
    exact Finset.mem_insert_of_mem hsecond
  have hzpos : 0 < asReflection S x := by
    unfold asReflection
    omega
  have hzap : asReflection S x ∈ S.apery := by
    apply (S.mem_apery).mpr
    have hzS : asReflection S x ∈ S := by
      unfold asReflection
      convert hrefS using 1 <;> omega
    refine ⟨hzS, ?_⟩
    by_cases hxF : x ≤ S.frob
    · apply Or.inr
      have hgap : S.frob - x ∉ S := by
        intro hmem
        apply S.frob_not_mem
        have hsum : x + (S.frob - x) = S.frob := by omega
        rw [← hsum]
        exact S.add_mem hxS hmem
      have heq : asReflection S x - S.mult = S.frob - x := by
        unfold asReflection
        omega
      rw [heq]
      exact hgap
    · apply Or.inl
      unfold asReflection
      omega
  have hznotmax : asReflection S x ∉ S.maximalQ := by
    intro hzmax
    rcases (maximalQ_iff_PF_add_mult S (asReflection S x)).mp hzmax with
      ⟨f, hf, hfeq⟩
    have hfS : f ∉ S := ((mem_PF).mp hf).1
    have hfF : f ≤ S.frob := S.le_frob hfS
    have hxeq : x = S.frob - f := by
      unfold asReflection at hfeq
      omega
    have hfinsert : f ∈ insert S.frob (Paper17D8.D8SecondTypeGaps S) := by
      rw [← Paper17D8.D8almost_PF_eq_insert_frob_secondType S ha]
      exact hf
    rcases Finset.mem_insert.mp hfinsert with hfrob | hfsecond
    · subst f
      have : x = 0 := by omega
      exact hx0 this
    · have hgap := (Paper17D8.D8mem_secondTypeGaps.mp hfsecond).2
      rw [← hxeq] at hgap
      exact hgap hxS
  apply Finset.mem_filter.mpr
  refine ⟨NS.mem_Q.mpr ⟨hzap, Nat.ne_of_gt hzpos⟩, ?_⟩
  by_contra hnon
  exact hznotmax (Finset.mem_filter.mpr
    ⟨NS.mem_Q.mpr ⟨hzap, Nat.ne_of_gt hzpos⟩, hnon⟩)

/-- Reflection is involutive on graph vertices. -/
theorem as_reflection_involutive (S : NS) (ha : IsAlmostSymmetric S)
    {x : ℕ} (hx : x ∈ S.eliahouVertices) :
    asReflection S (asReflection S x) = x := by
  have hz := as_reflection_mem_vertices S ha hx
  have hxap := (Finset.mem_filter.mp hx).1
  have hzap := (Finset.mem_filter.mp hz).1
  have hxle := S.apery_le_frob_add_mult hxap
  have hzle := S.apery_le_frob_add_mult hzap
  unfold asReflection
  omega

/-- A vertex and its reflection sum to the greatest Apéry element. -/
theorem as_reflection_sum_mem_apery (S : NS) {x : ℕ}
    (hx : x ∈ S.eliahouVertices) :
    x + asReflection S x ∈ S.apery := by
  have hxap := (Finset.mem_filter.mp hx).1
  have hxle := S.apery_le_frob_add_mult hxap
  have hsum : x + asReflection S x = S.frob + S.mult := by
    unfold asReflection
    omega
  rw [hsum]
  exact S.frob_add_mult_apery

/-- The canonically ordered pair formed by a vertex and its reflection is an
edge (a loop precisely at a fixed point). -/
theorem as_reflection_edge (S : NS) (ha : IsAlmostSymmetric S)
    {x : ℕ} (hx : x ∈ S.eliahouVertices) :
    (if x ≤ asReflection S x then (x, asReflection S x)
      else (asReflection S x, x)) ∈ S.eliahouEdges := by
  have hz := as_reflection_mem_vertices S ha hx
  have hxap := (Finset.mem_filter.mp hx).1
  have hx0 := (Finset.mem_filter.mp hx).2.1
  have hzap := (Finset.mem_filter.mp hz).1
  have hz0 := (Finset.mem_filter.mp hz).2.1
  have hsum := as_reflection_sum_mem_apery S hx
  by_cases hle : x ≤ asReflection S x
  · rw [if_pos hle]
    exact NS.mem_schurPairs.mpr ⟨hxap, hx0, hzap, hz0, hle, hsum⟩
  · rw [if_neg hle]
    apply NS.mem_schurPairs.mpr
    refine ⟨hzap, hz0, hxap, hx0, by omega, ?_⟩
    rwa [Nat.add_comm]

end

end Paper19
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper19.thm_weightfibres
#print axioms NumericalSemigroup.Paper19.prop_twogen
#print axioms NumericalSemigroup.Paper19.every_halfGraph_occurs
#print axioms NumericalSemigroup.Paper19.as_reflection_mem_vertices
#print axioms NumericalSemigroup.Paper19.as_reflection_involutive
#print axioms NumericalSemigroup.Paper19.as_reflection_edge

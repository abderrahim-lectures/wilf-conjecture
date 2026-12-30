import NumericalSemigroup.Paper19Core
import NumericalSemigroup.Paper19Ordered
import NumericalSemigroup.Paper19Sumset

/-!
# Paper 19 Section 2: graph–type identity, matching bound and high type

The graph–type identity, weight-map surjectivity, Eliahou Lemma 13, the
min/max description of `Q(S)`, the recalled results `thm:eliahou1`,
`prop:matching`, `prop:kliem`, and the derived high-type criterion are proved
here.  The recalled source statements are explicit `Prop` hypotheses.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup.NS

namespace NumericalSemigroup
namespace Paper19

noncomputable section

/-- Minimal elements of `Q(S) = Ap(S,m) \ {0}`. -/
def minApery (S : NS) : Finset ℕ := by
  classical
  exact S.apery.filter (fun x => x ≠ 0 ∧ S.IsAperyMin x)

/-! ## Extreme elements of the Apéry poset -/

/-- **Paper 19 `prop:minmax`** (Marashdeh 2026, Lemma 4.1):
`Min Q(S) = P \ {m}` and `Max Q(S) = PF(S) + m`. -/
theorem prop_minmax (S : NS) :
    minApery S = S.primitives.erase S.mult ∧
    S.MaxApery = S.PF.image (fun f => f + S.mult) := by
  classical
  constructor
  · ext x
    constructor
    · intro hx
      rw [minApery, Finset.mem_filter] at hx
      rcases hx with ⟨_, hx0, hxmin⟩
      have hprim := (S.isAperyMin_iff_primitive).1 hxmin
      rw [Finset.mem_erase, S.mem_primitives]
      exact ⟨hprim.2, hprim.1⟩
    · intro hx
      rw [Finset.mem_erase, S.mem_primitives] at hx
      rw [minApery, Finset.mem_filter]
      have hmin := (S.isAperyMin_iff_primitive).2 ⟨hx.2, hx.1⟩
      exact ⟨hmin.1, hmin.2.1, hmin⟩
  · exact (S.image_add_mult_PF_eq_maxApery).symm

/-- **Paper 19 `prop:sammartano`** (Sammartano 2012, Proposition 2):
the maximal elements of `Q(S)` are the `w ∈ Ap(S,m) \ {0}` with `w - m ∈ PF(S)`. -/
theorem prop_sammartano (S : NS) :
    S.MaxApery = S.PF.image (fun f => f + S.mult) ∧
    ∀ w : ℕ, w ∈ S.MaxApery ↔
      w ∈ S.apery ∧ w ≠ 0 ∧ w - S.mult ∈ S.PF := by
  constructor
  · exact (S.image_add_mult_PF_eq_maxApery).symm
  · intro w
    constructor
    · intro hw
      have hx := (S.mem_MaxApery).1 hw
      refine ⟨hx.1, hx.2.1, ?_⟩
      rw [S.mem_PF]
      exact S.isPF_sub_mult_of_isAperyMax hx
    · rintro ⟨_, _, hwPF⟩
      have hm_le : S.mult ≤ w := by
        by_contra hlt
        have hlt' : w < S.mult := Nat.lt_of_not_ge hlt
        have hsub0 : w - S.mult = 0 := by omega
        have h0PF : (0 : ℕ) ∈ S.PF := by simpa [hsub0] using hwPF
        exact ((S.mem_PF).1 h0PF).1 S.zero_mem
      have heq : w = (w - S.mult) + S.mult := by omega
      rw [heq]
      exact (S.mem_MaxApery).2 (S.isAperyMax_add_mult ((S.mem_PF).1 hwPF))

/-! ## Weight-map surjectivity and Eliahou's Lemma 13 -/

/-- **Paper 19 `prop:weightmap`** (Eliahou 2020, Proposition 24):
the weight map `{x,y} ↦ x+y` from `E(G(S))` onto `X ∩ D` is surjective. -/
theorem prop_weightmap (S : NS) :
    S.edgePairs.image (fun p => p.1 + p.2) = S.decomposableApery19 := by
  classical
  have hsurj := Paper32.edge_weight_surj (S := S)
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hp' : p ∈ Paper28MatchingBound.EdgeFinset S := by
      rwa [← S.edgePairs_eq_EdgeFinset]
    have hxd : p.1 + p.2 ∈ Paper32.XcapD S :=
      Paper32.edge_weight_mem_XcapD (S := S) hp'
    rwa [S.decomposableApery1919_eq_XcapD]
  · intro hx
    have hxd : x ∈ Paper32.XcapD S := by
      simpa [S.decomposableApery1919_eq_XcapD] using hx
    rcases hsurj x hxd with ⟨p, hp, hpw⟩
    have hp' : p ∈ S.edgePairs := by
      rwa [S.edgePairs_eq_EdgeFinset]
    exact Finset.mem_image.mpr ⟨p, hp', hpw⟩

/-- **Paper 19 `lem:eliahou13`** (Eliahou 2020, Lemma 13):
a summand of a decomposable Apéry element is Apéry. -/
theorem lem_eliahou13 (S : NS) {x a b : ℕ}
    (hx : x ∈ S.apery) (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : 0 < a) (hb0 : 0 < b) (hsum : x = a + b) :
    a ∈ S.apery ∧ b ∈ S.apery := by
  constructor
  · exact S.mem_apery_of_add_eq hx ha hb hb0 hsum
  · apply S.mem_apery_of_add_eq hx hb ha ha0
    omega

/-! ## Recalled results and graph–type identity -/

/-- **Paper 19 `thm:eliahou1`** (Eliahou 2020, Theorem 1), conditional on the
explicit recalled-source proposition `RecEliahou1`. -/
theorem thm_eliahou1 (hel : RecEliahou1) (S : NS)
    (hm : S.mult ≤ 3 * S.embeddingDim) : 0 ≤ S.W :=
  hel S hm

/-- **Paper 19 `prop:matching`** (Eliahou 2020, Theorem 37), in doubled form,
conditional on the explicit recalled-source proposition `RecEliahouMatching`. -/
theorem prop_matching (S : NS) (h : RecEliahouMatching S) :
    RecEliahouMatching S := h

/-- **Paper 19 `prop:kliem`** (Delgado–Eliahou–Fromentin 2025, Theorem 1.1),
conditional on the explicit recalled-source proposition `RecKliem`. -/
theorem prop_kliem (hk : RecKliem) (S : NS) (hc : KliemCondition S) :
    0 ≤ S.W :=
  hk S hc

/-- **Paper 19 `thm:graphid`**: the vertex set of `G(S)` is `X \ {0} \ Max Q(S)`
and its cardinality is `m - 1 - t(S)`.
(The printed `X \ Max Q(S)` omits the removal of `0`, which is not a vertex;
we state the corrected set equality.) -/
theorem thm_graphid (S : NS) :
    (∀ x : ℕ, x ∈ S.graphVertexSet ↔
      x ∈ S.apery ∧ x ≠ 0 ∧ ¬ S.IsAperyMax x) ∧
    S.graphVertexSet.card = S.mult - 1 - S.type := by
  constructor
  · intro x
    constructor
    · intro hx
      unfold graphVertexSet at hx
      have h := (S.isGraphVertex_iff_not_isAperyMax).1 ((S.mem_graphVerts).1 hx)
      exact h
    · rintro ⟨hxap, hx0, hxnotmax⟩
      unfold graphVertexSet
      rw [S.mem_graphVerts]
      exact (S.isGraphVertex_iff_not_isAperyMax).2 ⟨hxap, hx0, hxnotmax⟩
  · rw [graphVertexSet]
    exact S.card_graphVerts

/-- **Paper 19 `cor:vempty`**: `V(G(S)) = ∅ ↔ t(S) = m - 1 ↔ e(S) = m`. -/
theorem cor_vempty (S : NS) :
    (S.graphVertexSet = ∅ ↔ S.type = S.mult - 1) ∧
    (S.type = S.mult - 1 ↔ S.embeddingDim = S.mult) := by
  constructor
  · have h := S.graphVerts_eq_empty_iff
    simpa [graphVertexSet] using h
  · exact S.type_eq_mult_sub_one_iff

/-! ## Type form of Eliahou's matching bound -/

/-- **Paper 19 `thm:typebound`**: type form of Eliahou's matching bound,
proved from `RecEliahouMatching` and `thm:graphid`. -/
theorem thm_typebound (S : NS) (h : RecEliahouMatching S) :
    (2 : ℤ) * ((S.type : ℤ) + (S.L.card : ℤ) - (S.mult : ℤ) - (S.q : ℤ) + 1) ≥
      (S.vm : ℤ) * ((S.q : ℤ) - 3) + (S.nu : ℤ) := by
  have hKnat : S.graphK = S.mult - 1 - S.type := by
    rw [graphK_card_eq]
    exact S.card_graphVerts
  have hle : S.type ≤ S.mult - 1 := S.type_le
  have hmpos : 1 ≤ S.mult := S.mult_pos
  have hKZ : (S.graphK : ℤ) = (S.mult : ℤ) - 1 - (S.type : ℤ) := by
    rw [hKnat]
    rw [Nat.cast_sub hle, Nat.cast_sub hmpos]
    norm_num
  unfold RecEliahouMatching at h
  linarith

/-! ## High-type Wilf criterion -/

/-- The edge count of `G(S)` is at most `choose (K+1) 2 = K(K+1)/2`. -/
lemma graphEdgeCount_le_choose (S : NS) :
    2 * S.graphEdgeCount ≤ S.graphK * (S.graphK + 1) := by
  classical
  let G := Paper32.eliahouGraph S
  let U := Paper28MatchingBound.Vfinset S
  have hG_E : G.E = S.edgePairs := by
    change Paper28MatchingBound.EdgeFinset S = S.edgePairs
    exact (S.edgePairs_eq_EdgeFinset).symm
  have hG_V : G.V = U := rfl
  have hfilter : G.E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U) = G.E := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact Paper28MatchingBound.edge_endpts_subset_V S hp
  have h := Paper32.FinLoopyGraph.card_internal_le_sym2 G U
  rw [hfilter, hG_E] at h
  have hU : U.card = S.graphK := by
    rw [graphK_eq_Vfinset_card]
  rw [hU] at h
  -- `h : S.edgePairs.card ≤ Nat.choose (S.graphK + 1) 2`
  have hchoose : Nat.choose (S.graphK + 1) 2 = S.graphK * (S.graphK + 1) / 2 := by
    rw [Nat.choose_two_right]
    have hsub : S.graphK + 1 - 1 = S.graphK := by omega
    rw [hsub, Nat.mul_comm]
  have h2 : 2 * S.edgePairs.card ≤ S.graphK * (S.graphK + 1) := by
    rw [hchoose] at h
    have hmul : 2 * (S.graphK * (S.graphK + 1) / 2) ≤ S.graphK * (S.graphK + 1) :=
      Nat.mul_div_le (S.graphK * (S.graphK + 1)) 2
    omega
  exact h2

/-- **Paper 19 `thm:hightype`**: if `m ≥ ceil(3K(K+1)/4)` then `W(S) ≥ 0`,
conditional on the recalled Eliahou embedding criterion `RecEliahou1`. -/
theorem thm_hightype (hel : RecEliahou1) (S : NS)
    (hm : 3 * (S.graphK * (S.graphK + 1)) ≤ 4 * S.mult) :
    0 ≤ S.W := by
  apply hel S
  -- `d = |X ∩ D| = m - e`
  have hd_eq : S.decomposableApery19.card = S.mult - S.embeddingDim := by
    rw [S.decomposableApery1919_eq_XcapD]
    exact Paper32.XcapD_card S
  have he_le : S.embeddingDim ≤ S.mult := Paper32.embeddingDim_le_mult S
  -- `d ≤ |E(G)|`
  have hd_le : S.decomposableApery19.card ≤ S.graphEdgeCount := by
    rw [decomposableApery1919_eq_XcapD]
    rw [graphEdgeCount, edgePairs_eq_EdgeFinset]
    exact Paper32.card_XcapD_le_card_edges S
  have h2d : 2 * S.decomposableApery19.card ≤ S.graphK * (S.graphK + 1) := by
    have h := graphEdgeCount_le_choose S
    omega
  have h6d : 6 * S.decomposableApery19.card ≤ 4 * S.mult := by
    have h3 := Nat.mul_le_mul_left 3 h2d
    have hm' : 3 * (S.graphK * (S.graphK + 1)) ≤ 4 * S.mult := hm
    omega
  -- `3 * e ≥ m`
  have hd_eq' : S.decomposableApery19.card = S.mult - S.embeddingDim := hd_eq
  omega

/-- **Paper 19 `cor:K4`**: `K ≤ 4` (equivalently `t ≥ m - 5`) implies
`W(S) ≥ 0`, using the recalled small-multiplicity result `RecKliem` and the
high-type criterion. -/
theorem cor_K4 (hel : RecEliahou1) (hk : RecKliem) (S : NS)
    (hK : S.graphK ≤ 4) : 0 ≤ S.W := by
  by_cases hm19 : S.mult ≤ 19
  · apply hk S
    exact Or.inr (Or.inr (Or.inr (Or.inr hm19)))
  · apply thm_hightype hel S
    have hm15 : 15 ≤ S.mult := by omega
    have hprod : S.graphK * (S.graphK + 1) ≤ 4 * 5 := by
      have : S.graphK + 1 ≤ 5 := by omega
      exact Nat.mul_le_mul hK this
    omega

end

end Paper19
end NumericalSemigroup

import NumericalSemigroup.Paper16M3EliahouGraph
import NumericalSemigroup.Paper16M3SchurPair
import NumericalSemigroup.Paper16M3TypeOne
import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.Paper16Marashdeh
import NumericalSemigroup.Paper32Core

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- **Paper 16, `thm:vertices`**: the vertices of `G(S)` are the non-maximal
elements of `Q(S)`, and `|V(G(S))|=m-1-t(S)`. -/
theorem thm_vertices (S : NS) :
    S.eliahouVertices = S.nonMaximalQ ∧
    S.eliahouVertices.card = S.mult - 1 - type S := by
  refine ⟨NS.eliahouVertices_eq_nonMaximalQ S, ?_⟩
  have h := NS.card_eliahouVertices S
  rw [card_maximalQ_eq_type] at h
  exact h

lemma decomposableApery_eq_XcapD (S : NS) :
    S.decomposableApery = Paper32.XcapD S := by
  ext x
  constructor
  · intro hx
    have hx' := Finset.mem_filter.mp hx
    change x ∈ S.apery.filter (fun x => S.IsDecomposable x) at hx
    rcases Finset.mem_filter.mp hx with ⟨hxap, hdec⟩
    apply (Paper32.mem_XcapD S).mpr
    refine ⟨(Paper32.mem_Xap S).mpr ⟨hxap, ?_⟩, ?_⟩
    · intro h0
      subst x
      rcases hdec with ⟨y, hy, hyp, z, hz, hzp, hsum⟩
      have := S.mult_le hy hyp
      have := S.mult_le hz hzp
      omega
    · rcases hdec with ⟨y, hy, hyp, z, hz, hzp, hsum⟩
      exact ⟨y, z, hy, hz, hyp, hzp, hsum⟩
  · intro hx
    have hx' := (Paper32.mem_XcapD S).mp hx
    rcases hx' with ⟨hxX, hdec⟩
    have hxap := (Paper32.mem_Xap S).mp hxX |>.1
    change x ∈ S.decomposableApery
    rcases hdec with ⟨y, z, hy, hz, hyp, hzp, hsum⟩
    exact Finset.mem_filter.mpr ⟨hxap, ⟨y, hy, hyp, z, hz, hzp, hsum⟩⟩

/-- **Paper 16, `prop:edges`**: the weight map is a surjection onto `X∩D`, and
`|E(G(S))| = |E_true| + λ ≥ |X∩D| = m-e`. -/
theorem prop_edges (S : NS) :
    S.eliahouEdges.image (fun p => p.1 + p.2) = Paper32.XcapD S ∧
    S.eliahouEdges.card = S.eliahouTrueEdges.card + S.eliahouLambda ∧
    (Paper32.XcapD S).card = S.mult - S.embeddingDim ∧
    (Paper32.XcapD S).card ≤ S.eliahouEdges.card := by
  have himg : S.eliahouEdges.image (fun p => p.1 + p.2) = S.decomposableApery :=
    NS.image_weight_eliahouEdges S
  have hX : S.decomposableApery = Paper32.XcapD S := decomposableApery_eq_XcapD S
  have hcardE : S.eliahouEdges.card = S.eliahouTrueEdges.card + S.eliahouLambda :=
    (NS.card_trueEdges_add_lambda S).symm
  have hXcard := Paper32.XcapD_card S
  have hle : (Paper32.XcapD S).card ≤ S.eliahouEdges.card := by
    rw [← hX, ← himg]
    exact Finset.card_image_le
  exact ⟨by rw [himg, hX], hcardE, hXcard, hle⟩

/-- **Paper 16, `lem:schurpair`**. -/
theorem lem_schurpair (A : Finset ℕ) (h0 : 0 ∈ A) :
    (NS.schurPairs A).card ≤ (A.card - 1) ^ 2 / 4 :=
  NS.card_schurPairs_le A h0

/-- General statement that a poset with a greatest element has vanishing
reduced Möbius value. -/
theorem muHat_eq_zero_of_orderTop (P : Type*) [PartialOrder P] [Fintype P]
    [OrderTop P] : muHat (P := P) = 0 := by
  classical
  let M : Adjoined P := Adjoined.mid (⊤ : P)
  have hMltTop : M < (⊤ : Adjoined P) :=
    lt_of_le_of_ne (Adjoined.any_le_top (x := M)) (by dsimp [M]; intro h; cases h)
  have hIco : Finset.Ico (⊥ : Adjoined P) (⊤ : Adjoined P) =
      Finset.Icc (⊥ : Adjoined P) M := by
    ext z
    rw [Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hztop⟩
      refine ⟨Adjoined.bot_le_any, ?_⟩
      cases z with
      | bot => exact Adjoined.bot_le_any
      | top => exact False.elim (lt_irrefl _ hztop)
      | mid x => exact Adjoined.mid_le_mid.mpr le_top
    · rintro ⟨_, hzM⟩
      exact ⟨Adjoined.bot_le_any, lt_of_le_of_lt hzM hMltTop⟩
  have hne : (⊥ : Adjoined P) ≠ M := by dsimp [M]; intro h; cases h
  have hsum : (∑ z ∈ Finset.Icc (⊥ : Adjoined P) M,
      muP (P := Adjoined P) (⊥ : Adjoined P) z) = 0 := by
    rw [muP_sum_Icc_right, if_neg hne]
  unfold muHat
  rw [muP_eq_neg_sum_Ico (by intro h; cases h), hIco, hsum, neg_zero]

/-- If a finite poset has a unique maximal element, then every element is below
it. -/
lemma exists_orderTop_of_card_maxType_eq_one (P : Type*) [Fintype P] [PartialOrder P]
    (h : Fintype.card (MaxType P) = 1) : Nonempty (OrderTop P) := by
  classical
  have h' : Fintype.card {x : P // ∀ y : P, x ≤ y → y = x} = 1 := h
  rw [Fintype.card_subtype] at h'
  rcases Finset.card_eq_one.mp h' with ⟨M, hM⟩
  have hMmax : ∀ y : P, M ≤ y → y = M := by
    have hmem : M ∈ Finset.univ.filter (fun x : P => ∀ y : P, x ≤ y → y = x) := by
      rw [hM]; exact Finset.mem_singleton_self M
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨{ top := M, le_top := ?_ }⟩
  intro x
  letI : Preorder P := (inferInstance : PartialOrder P).toPreorder
  obtain ⟨b, hxb, hbmax⟩ := Finite.exists_le_maximal (p := fun _ : P => True) (a := x) trivial
  have hbMaxPred : ∀ y : P, b ≤ y → y = b := by
    intro y hby
    exact le_antisymm (hbmax.2 trivial hby) hby
  have hbMem : b ∈ Finset.univ.filter (fun x : P => ∀ y : P, x ≤ y → y = x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbMaxPred⟩
  have hbM : b = M := by
    have : b ∈ ({M} : Finset P) := hM ▸ hbMem
    simpa using this
  rw [← hbM]
  exact hxb

/-- **Paper 16, `thm:typeone`**: when `t(S)=1`, `Q(S)` has a maximum,
`muhat(Q(S))=0`, and `Z_{Q(S)}(0)=1`. -/
theorem thm_typeone (S : NS) (h : type S = 1) :
    (∃ M : QType S, ∀ x : QType S, x ≤ M) ∧
    muHat (P := QType S) = 0 ∧
    zetaPolyZero (P := QType S) = 1 := by
  classical
  have hcardMax : Fintype.card (MaxType (QType S)) = 1 := by
    rw [card_maxType_QType, card_maximalQ_eq_type, h]
  obtain ⟨htop⟩ := exists_orderTop_of_card_maxType_eq_one (QType S) hcardMax
  letI : OrderTop (QType S) := htop
  have hmu : muHat (P := QType S) = 0 :=
    muHat_eq_zero_of_orderTop (QType S)
  have hzeta : zetaPolyZero (P := QType S) = 1 := by
    have hz := (MobiusCore.lem_zeta0 (P := QType S)).2
    rw [hmu] at hz
    linarith
  exact ⟨⟨⊤, fun _ => le_top⟩, hmu, hzeta⟩

end

end Paper16
end NumericalSemigroup

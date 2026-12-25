import NumericalSemigroup.Paper32Core
import NumericalSemigroup.Paper31Core

/-!
# Paper 32 easy core: edge bound and the two easy regions

This module continues `NumericalSemigroup.Paper32Core` with the four labels
`prop:star-bridge`, `lem:edge-bound`, `cor:easy-vertex`, `cor:easy-D` of
`papers/wilf-etame-matching.tex`, together with the supporting finite graph
lemma and the recalled edge-weight facts used in the proofs.
-/

namespace NumericalSemigroup
namespace Paper32

open Paper28MatchingBound Paper28Section2
attribute [local instance] Classical.propDecidable

noncomputable section

/-! ## Downward closure and edge weights -/

/-- Eliahou Lemma 13: if `x ∈ X = Ap(S,m) \ {0}` decomposes as `y + z` with
`y, z ∈ S*`, then both `y` and `z` lie in `X`. -/
lemma easy_downset_X {S : NS} {x y z : ℕ} (hx : x ∈ Xap S) (hy : y ∈ S)
    (hz : z ∈ S) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hxyz : x = y + z) :
    y ∈ Xap S ∧ z ∈ Xap S := by
  have hxX := (mem_Xap S).mp hx
  have hxap := (S.mem_apery).mp hxX.1
  have hypos : 0 < y := Nat.pos_of_ne_zero hy0
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  have hx_not_lt_m : ¬ x < S.mult := by omega
  have hxsub_not : x - S.mult ∉ S := hxap.2.resolve_left hx_not_lt_m
  have hysub_not : y - S.mult ∉ S := by
    intro hysub
    have hsum : (y - S.mult) + z ∈ S := S.add_mem hysub hz
    have hEq : (y - S.mult) + z = x - S.mult := by omega
    exact hxsub_not (hEq ▸ hsum)
  have hzsub_not : z - S.mult ∉ S := by
    intro hzsub
    have hsum : y + (z - S.mult) ∈ S := S.add_mem hy hzsub
    have hEq : y + (z - S.mult) = x - S.mult := by omega
    exact hxsub_not (hEq ▸ hsum)
  have hyap : y ∈ S.apery := (S.mem_apery).mpr ⟨hy, Or.inr hysub_not⟩
  have hzap : z ∈ S.apery := (S.mem_apery).mpr ⟨hz, Or.inr hzsub_not⟩
  exact ⟨(mem_Xap S).mpr ⟨hyap, hy0⟩, (mem_Xap S).mpr ⟨hzap, hz0⟩⟩

/-- Every element of `X ∩ D` is the weight `x + y` of an edge of `G(S)`
(Eliahou Proposition 24, surjectivity of the weight map). -/
lemma edge_weight_surj {S : NS} (z : ℕ) (hz : z ∈ XcapD S) :
    ∃ p ∈ EdgeFinset S, p.1 + p.2 = z := by
  obtain ⟨hzX, hdec⟩ := (mem_XcapD S).mp hz
  obtain ⟨a, b, ha, hb, ha0, hb0, hzab⟩ := hdec
  have hdown := easy_downset_X (S := S) hzX ha hb (ne_of_gt ha0) (ne_of_gt hb0) hzab
  obtain ⟨haX, hbX⟩ := hdown
  have hap_sum : a + b ∈ S.apery := by
    rw [← hzab]
    exact ((mem_Xap S).mp hzX).1
  rcases le_total a b with hle | hle
  · refine ⟨(a, b), ?_, by omega⟩
    rw [Paper28MatchingBound.mem_EdgeFinset]
    exact ⟨haX, hbX, hle, hap_sum⟩
  · refine ⟨(b, a), ?_, by omega⟩
    rw [Paper28MatchingBound.mem_EdgeFinset]
    refine ⟨hbX, haX, hle, ?_⟩
    rwa [Nat.add_comm]

/-- The weight of an edge lies in `X ∩ D`. -/
lemma edge_weight_mem_XcapD {S : NS} {p : ℕ × ℕ}
    (hp : p ∈ EdgeFinset S) : p.1 + p.2 ∈ XcapD S := by
  rw [Paper28MatchingBound.mem_EdgeFinset] at hp
  obtain ⟨h1, h2, hle, hsum⟩ := hp
  have h1' := (mem_Xap S).mp h1
  have h2' := (mem_Xap S).mp h2
  have hpos1 : 0 < p.1 := Nat.pos_of_ne_zero h1'.2
  have hpos2 : 0 < p.2 := Nat.pos_of_ne_zero h2'.2
  have hS1 : p.1 ∈ S := ((S.mem_apery).mp h1'.1).1
  have hS2 : p.2 ∈ S := ((S.mem_apery).mp h2'.1).1
  have hsumpos : p.1 + p.2 ≠ 0 := by omega
  refine (mem_XcapD S).mpr ⟨(mem_Xap S).mpr ⟨hsum, hsumpos⟩, ?_⟩
  exact ⟨p.1, p.2, hS1, hS2, hpos1, hpos2, rfl⟩

/-- `|X ∩ D| ≤ |E(G(S))|`: the weight map is surjective. -/
lemma card_XcapD_le_card_edges (S : NS) :
    (XcapD S).card ≤ (EdgeFinset S).card := by
  classical
  have hsurj := edge_weight_surj (S := S)
  let f : ℕ → ℕ × ℕ := fun z =>
    if hz : z ∈ XcapD S then Classical.choose (hsurj z hz) else (0, 0)
  have hf_mem : ∀ z ∈ XcapD S, f z ∈ EdgeFinset S := by
    intro z hz
    simp only [f, dif_pos hz]
    exact (Classical.choose_spec (hsurj z hz)).1
  have hf_weight : ∀ z ∈ XcapD S, (f z).1 + (f z).2 = z := by
    intro z hz
    simp only [f, dif_pos hz]
    exact (Classical.choose_spec (hsurj z hz)).2
  have hinj : Set.InjOn f (↑(XcapD S) : Set ℕ) := by
    intro z1 hz1 z2 hz2 heq
    have h1 := hf_weight z1 hz1
    have h2 := hf_weight z2 hz2
    rw [heq] at h1
    omega
  have hsub : (XcapD S).image f ⊆ EdgeFinset S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
    exact hf_mem z hz
  have hcard_img : ((XcapD S).image f).card = (XcapD S).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard_img]
  exact Finset.card_le_card hsub

/-! ## Finite loopy graphs and the vertex matching number -/

/-- A finite loopy graph on a finite vertex set `V ⊆ ℕ`, encoded by its edge
set `E` of oriented pairs `(x,y)` with `x ≤ y` (a loop is `(x,x)` and counts
as one edge). -/
structure FinLoopyGraph where
  V : Finset ℕ
  E : Finset (ℕ × ℕ)
  edge_oriented : ∀ p ∈ E, p.1 ≤ p.2
  edge_left_mem : ∀ p ∈ E, p.1 ∈ V
  edge_right_mem : ∀ p ∈ E, p.2 ∈ V

namespace FinLoopyGraph

/-- A matching of `G`: a subset of the edge set whose distinct edges have
pairwise disjoint endpoint sets (a loop covers its single vertex). -/
def IsMatching (G : FinLoopyGraph) (M : Finset (ℕ × ℕ)) : Prop :=
  M ⊆ G.E ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      Disjoint (Paper28MatchingBound.endpts e₁) (Paper28MatchingBound.endpts e₂)

/-- Number of vertices covered by an edge set: the union of endpoint sets. -/
noncomputable def covered (G : FinLoopyGraph) (M : Finset (ℕ × ℕ)) : ℕ :=
  (M.biUnion Paper28MatchingBound.endpts).card

/-- Vertex-maximal matching number: the maximum number of vertices covered by
a matching (a loop covers one vertex, a true edge covers two). -/
noncomputable def vm (G : FinLoopyGraph) : ℕ :=
  G.E.powerset.sup
    (fun M => if G.IsMatching M then G.covered M else 0)

/-- No isolated vertices: every vertex is an endpoint of an edge. -/
def NoIsolated (G : FinLoopyGraph) : Prop :=
  ∀ v ∈ G.V, ∃ p ∈ G.E, v = p.1 ∨ v = p.2

lemma endpts_subset_V (G : FinLoopyGraph) {p : ℕ × ℕ} (hp : p ∈ G.E) :
    Paper28MatchingBound.endpts p ⊆ G.V := by
  intro x hx
  rw [Paper28MatchingBound.mem_endpts] at hx
  rcases hx with rfl | rfl
  · exact G.edge_left_mem p hp
  · exact G.edge_right_mem p hp

lemma pairs_of_mem (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {p : ℕ × ℕ} (hp : p ∈ M) :
    p.1 ∈ G.V ∧ p.2 ∈ G.V := by
  have hpE := hM.1 hp
  exact ⟨G.edge_left_mem p hpE, G.edge_right_mem p hpE⟩

lemma endpts_subset_biUnion {M : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ M) :
    Paper28MatchingBound.endpts p ⊆ M.biUnion Paper28MatchingBound.endpts := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩

lemma matching_empty (G : FinLoopyGraph) : G.IsMatching ∅ := by
  constructor
  · intro e he
    exact absurd he (Finset.notMem_empty e)
  · intro e₁ he₁
    exact absurd he₁ (Finset.notMem_empty e₁)

lemma matching_mono (G : FinLoopyGraph) {M N : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) (hNM : N ⊆ M) : G.IsMatching N := by
  constructor
  · exact fun e he => hM.1 (hNM he)
  · intro e₁ he₁ e₂ he₂ hne
    exact hM.2 e₁ (hNM he₁) e₂ (hNM he₂) hne

lemma covered_mono (G : FinLoopyGraph) {M N : Finset (ℕ × ℕ)}
    (hNM : N ⊆ M) : G.covered N ≤ G.covered M := by
  unfold covered
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_biUnion] at hx ⊢
  obtain ⟨e, he, hxe⟩ := hx
  exact ⟨e, hNM he, hxe⟩

lemma card_endpts_eq (p : ℕ × ℕ) :
    (Paper28MatchingBound.endpts p).card =
      if p.1 = p.2 then 1 else 2 := by
  unfold Paper28MatchingBound.endpts
  by_cases h : p.1 = p.2
  · simp [h]
  · simpa [h] using Finset.card_pair h

lemma covered_eq_sum_card_endpts (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) :
    G.covered M = ∑ e ∈ M, (Paper28MatchingBound.endpts e).card := by
  unfold covered
  rw [Finset.card_biUnion]
  intro e₁ he₁ e₂ he₂ hne
  exact hM.2 e₁ he₁ e₂ he₂ hne

lemma le_vm_of_matching (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) : G.covered M ≤ G.vm := by
  unfold vm
  have hmem : M ∈ G.E.powerset := Finset.mem_powerset.mpr hM.1
  have hle := Finset.le_sup
    (s := G.E.powerset)
    (f := fun N => if G.IsMatching N then G.covered N else 0) hmem
  simpa [hM] using hle

lemma exists_vm_matching (G : FinLoopyGraph) :
    ∃ M, G.IsMatching M ∧ G.covered M = G.vm := by
  classical
  let f : Finset (ℕ × ℕ) → ℕ := fun M =>
    if G.IsMatching M then G.covered M else 0
  have hne : G.E.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨M, _hMmem, hsup⟩ := Finset.exists_mem_eq_sup G.E.powerset hne f
  have hvm_eq : G.vm = f M := by
    unfold vm
    exact hsup
  by_cases hM : G.IsMatching M
  · refine ⟨M, hM, ?_⟩
    simpa [f, hM] using hvm_eq.symm
  · refine ⟨∅, G.matching_empty, ?_⟩
    have hzero : G.vm = 0 := by
      rw [hvm_eq]
      simp [f, hM]
    rw [hzero]
    simp [covered]

lemma vm_le_Vcard (G : FinLoopyGraph) : G.vm ≤ G.V.card := by
  obtain ⟨M, hM, hcov⟩ := G.exists_vm_matching
  rw [← hcov]
  unfold covered
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨e, heM, hxe⟩ := hx
  exact G.endpts_subset_V (hM.1 heM) hxe

end FinLoopyGraph

/-- The Eliahou graph `G(S)` as a finite loopy graph. -/
noncomputable def eliahouGraph (S : NS) : FinLoopyGraph where
  V := Vfinset S
  E := EdgeFinset S
  edge_oriented := fun p hp => ((Paper28MatchingBound.mem_EdgeFinset (S := S)).mp hp).2.2.1
  edge_left_mem := fun p hp => (Paper28MatchingBound.edge_endpts_subset_V S hp).1
  edge_right_mem := fun p hp => (Paper28MatchingBound.edge_endpts_subset_V S hp).2

lemma eliahouGraph_vm (S : NS) : (eliahouGraph S).vm = vm S := rfl

lemma eliahouGraph_noIsolated (S : NS) :
    (eliahouGraph S).NoIsolated := by
  intro v hv
  change v ∈ Vfinset S at hv
  rw [Paper28MatchingBound.mem_Vfinset] at hv
  obtain ⟨hvX, y, hyX, hsum⟩ := hv
  by_cases hle : v ≤ y
  · refine ⟨(v, y), ?_, Or.inl rfl⟩
    change (v, y) ∈ EdgeFinset S
    rw [Paper28MatchingBound.mem_EdgeFinset]
    exact ⟨hvX, hyX, hle, hsum⟩
  · have hle' : y ≤ v := Nat.le_of_not_le hle
    refine ⟨(y, v), ?_, Or.inr rfl⟩
    change (y, v) ∈ EdgeFinset S
    rw [Paper28MatchingBound.mem_EdgeFinset]
    exact ⟨hyX, hvX, hle', by rwa [Nat.add_comm]⟩

/-! ## Integral matchings are feasible fractional matchings -/

/-- Every integral matching gives a feasible fractional matching of the same
objective value, hence `vm(G(S)) ≤ vm_f(G(S))`. -/
lemma vm_le_vmf (S : NS) :
    (vm S : ℝ) ≤ Paper28MatchingBound.vmf S := by
  classical
  obtain ⟨N, hN, hcov⟩ := (eliahouGraph S).exists_vm_matching
  have hNsub : N ⊆ EdgeFinset S := hN.1
  have hNdisj : ∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ →
      Disjoint (Paper28MatchingBound.endpts e₁) (Paper28MatchingBound.endpts e₂) :=
    hN.2
  have hcov' : covered N = vm S := hcov
  rw [← hcov']
  let w : (ℕ × ℕ) → ℝ := fun e => if e ∈ N then 1 else 0
  have hw_feas : Paper28MatchingBound.Feasible S w := by
    constructor
    · intro e _he
      dsimp [w]
      split_ifs <;> norm_num
    · intro v _hv
      unfold Paper28MatchingBound.load
      have hsum_eq :
          (∑ e ∈ (EdgeFinset S).filter
              (fun e => v = e.1 ∨ v = e.2), w e)
            = ((((EdgeFinset S).filter
                (fun e => v = e.1 ∨ v = e.2)).filter (fun e => e ∈ N)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro e _he
        dsimp [w]
      rw [hsum_eq]
      have hcard_le_one :
          (((EdgeFinset S).filter
              (fun e => v = e.1 ∨ v = e.2)).filter (fun e => e ∈ N)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        have he1o := Finset.mem_filter.mp he₁
        have he2o := Finset.mem_filter.mp he₂
        have he1i := Finset.mem_filter.mp he1o.1
        have he2i := Finset.mem_filter.mp he2o.1
        have hinc1 : v = e₁.1 ∨ v = e₁.2 := he1i.2
        have hinc2 : v = e₂.1 ∨ v = e₂.2 := he2i.2
        by_contra hne
        have hdisj := hNdisj e₁ he1o.2 e₂ he2o.2 hne
        rw [Finset.disjoint_left] at hdisj
        apply hdisj
        · exact (Paper28MatchingBound.mem_endpts).mpr
            (by rcases hinc1 with h | h
                · exact Or.inl h
                · exact Or.inr h)
        · exact (Paper28MatchingBound.mem_endpts).mpr
            (by rcases hinc2 with h | h
                · exact Or.inl h
                · exact Or.inr h)
      exact_mod_cast hcard_le_one
  have hvmObj : Paper28MatchingBound.vmObj S w = (covered N : ℝ) := by
    have h1 : Paper28MatchingBound.vmObj S w =
        ∑ e ∈ N, (if e.1 = e.2 then (1 : ℝ) else 2) := by
      unfold Paper28MatchingBound.vmObj
      rw [← Finset.sum_subset hNsub]
      · apply Finset.sum_congr rfl
        intro e he
        dsimp [w]
        simp [he]
      · intro e _heE heNotN
        dsimp [w]
        simp [heNotN]
    have h2 : (∑ e ∈ N, (if e.1 = e.2 then (1 : ℝ) else 2)) =
        (covered N : ℝ) := by
      have hsum := (eliahouGraph S).covered_eq_sum_card_endpts hN
      have hcov_eq : (eliahouGraph S).covered N = covered N := rfl
      rw [← hcov_eq, hsum]
      push_cast
      apply Finset.sum_congr rfl
      intro e _he
      rw [FinLoopyGraph.card_endpts_eq e]
      by_cases hdiag : e.1 = e.2 <;> simp [hdiag]
    rw [h1, h2]
  have hle : Paper28MatchingBound.vmObj S w ≤ Paper28MatchingBound.vmf S :=
    le_csSup (Paper28MatchingBound.vmf_bddAbove S) ⟨w, hw_feas, rfl⟩
  rwa [hvmObj] at hle

lemma vm_le_Vcard (S : NS) : vm S ≤ (Vfinset S).card := by
  have h := (eliahouGraph S).vm_le_Vcard
  rwa [eliahouGraph_vm] at h

/-! ## The bridge `prop:star-bridge` -/

/-- Exact algebraic identity behind the star bridge:
`e (|V| + (q-2)/2 vm) - q|X∩D| = e(|V| - vm) + q/2 (e vm - 2|X∩D|)`. -/
lemma margin_identity_real (S : NS) :
    (S.embeddingDim : ℝ) * (((Vfinset S).card : ℝ) +
        ((S.q : ℝ) - 2) / 2 * (vm S : ℝ)) -
      (S.q : ℝ) * ((XcapD S).card : ℝ)
    = (S.embeddingDim : ℝ) * (((Vfinset S).card : ℝ) -
        (vm S : ℝ)) +
        (S.q : ℝ) / 2 * (margin S : ℝ) := by
  unfold margin
  push_cast
  ring

/-- **Proposition `prop:star-bridge`.** A special numerical semigroup satisfying
the e-tame matching hypothesis `e(S) vm(G(S)) ≥ 2|X ∩ D|` satisfies `W(S) ≥ 0`. -/
theorem prop_star_bridge (S : NS) (hρ : S.rho = 0)
    (hstar : 2 * (XcapD S).card ≤ S.embeddingDim * vm S) :
    0 ≤ S.W := by
  have hW := W_eq_tau_of_special S hρ
  have hcastW : (S.W : ℝ) = (S.embeddingDim : ℝ) * (tau S : ℝ) -
      (S.q : ℝ) * ((XcapD S).card : ℝ) := by
    rw [hW]
    push_cast
    ring
  have htau_cast : (tau S : ℝ) =
      ∑ x ∈ Paper28MatchingBound.Xstar S, (Paper28MatchingBound.depth S x : ℝ) := by
    simp [tau, Xap]
  have hτ_ge := Paper28MatchingBound.matchingzero_general S hρ
  have hvm_vmf : (vm S : ℝ) ≤ Paper28MatchingBound.vmf S := vm_le_vmf S
  have hτ_ge2 : (∑ x ∈ Paper28MatchingBound.Xstar S,
        (Paper28MatchingBound.depth S x : ℝ)) ≥
      ((Vfinset S).card : ℝ) +
        ((S.q : ℝ) - 2) / 2 * (vm S : ℝ) := by
    by_cases hq2 : 2 ≤ S.q
    · have hfac : (0 : ℝ) ≤ ((S.q : ℝ) - 2) / 2 := by
        have hq2R : (2 : ℝ) ≤ (S.q : ℝ) := by exact_mod_cast hq2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hvm_vmf hfac
      linarith
    · have hq1 : S.q = 1 := by
        have hqpos := S.q_pos
        omega
      have hvmf0 : Paper28MatchingBound.vmf S = 0 :=
        Paper28MatchingBound.vmf_eq_zero_of_q_eq_one S hq1
      have hvm0 : vm S = 0 := by
        have h := vm_le_vmf S
        rw [hvmf0] at h
        have hnonneg : (0 : ℝ) ≤ (vm S : ℝ) := Nat.cast_nonneg _
        have hzeroR : (vm S : ℝ) = 0 := le_antisymm h hnonneg
        exact_mod_cast hzeroR
      have hge' := hτ_ge
      rw [hq1, hvmf0] at hge'
      norm_num at hge'
      have hgoal : ((S.q : ℝ) - 2) / 2 * (vm S : ℝ) = 0 := by
        rw [hq1, hvm0]
        norm_num
      simpa [hgoal] using hge'
  have hτR : (tau S : ℝ) ≥ ((Vfinset S).card : ℝ) +
      ((S.q : ℝ) - 2) / 2 * (vm S : ℝ) := by
    rw [htau_cast]
    exact hτ_ge2
  have hVvm : (vm S : ℝ) ≤ ((Vfinset S).card : ℝ) := by
    exact_mod_cast vm_le_Vcard S
  have he_nonneg : (0 : ℝ) ≤ (S.embeddingDim : ℝ) := Nat.cast_nonneg _
  have hstep1 : (S.embeddingDim : ℝ) * (tau S : ℝ) ≥
      (S.embeddingDim : ℝ) * (((Vfinset S).card : ℝ) +
        ((S.q : ℝ) - 2) / 2 * (vm S : ℝ)) :=
    mul_le_mul_of_nonneg_left hτR he_nonneg
  have hstep2 : (S.embeddingDim : ℝ) * (tau S : ℝ) -
        (S.q : ℝ) * ((XcapD S).card : ℝ) ≥
      (S.embeddingDim : ℝ) * (((Vfinset S).card : ℝ) +
        ((S.q : ℝ) - 2) / 2 * (vm S : ℝ)) -
        (S.q : ℝ) * ((XcapD S).card : ℝ) := by
    linarith
  have hstarR : (2 * (XcapD S).card : ℝ) ≤
      (S.embeddingDim : ℝ) * (vm S : ℝ) := by
    exact_mod_cast hstar
  have hmargin_nonneg : (0 : ℝ) ≤ (margin S : ℝ) := by
    unfold margin
    push_cast
    linarith
  have hfirst : (0 : ℝ) ≤ (S.embeddingDim : ℝ) *
      (((Vfinset S).card : ℝ) - (vm S : ℝ)) := by
    apply mul_nonneg he_nonneg
    linarith
  have hsecond : (0 : ℝ) ≤ (S.q : ℝ) / 2 * (margin S : ℝ) := by
    apply mul_nonneg
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · exact hmargin_nonneg
  have hRHS_nonneg : (0 : ℝ) ≤ (S.embeddingDim : ℝ) *
        (((Vfinset S).card : ℝ) - (vm S : ℝ)) +
        (S.q : ℝ) / 2 * (margin S : ℝ) := add_nonneg hfirst hsecond
  have hW_real : (0 : ℝ) ≤ (S.W : ℝ) := by
    rw [hcastW]
    calc (S.embeddingDim : ℝ) * (tau S : ℝ) -
          (S.q : ℝ) * ((XcapD S).card : ℝ)
        ≥ (S.embeddingDim : ℝ) * (((Vfinset S).card : ℝ) +
            ((S.q : ℝ) - 2) / 2 * (vm S : ℝ)) -
            (S.q : ℝ) * ((XcapD S).card : ℝ) := hstep2
      _ = (S.embeddingDim : ℝ) *
            (((Vfinset S).card : ℝ) - (vm S : ℝ)) +
            (S.q : ℝ) / 2 * (margin S : ℝ) := margin_identity_real S
      _ ≥ 0 := hRHS_nonneg
  exact_mod_cast hW_real

/-! ## Matching-number lower bounds used in `cor:easy-D` -/

namespace FinLoopyGraph

lemma card_endpts_pos (p : ℕ × ℕ) :
    1 ≤ (Paper28MatchingBound.endpts p).card := by
  rw [card_endpts_eq]
  split_ifs <;> omega

lemma endpts_nonempty (p : ℕ × ℕ) :
    (Paper28MatchingBound.endpts p).Nonempty := by
  refine ⟨p.1, ?_⟩
  exact (Paper28MatchingBound.mem_endpts).mpr (Or.inl rfl)

lemma isMatching_singleton (G : FinLoopyGraph) {p : ℕ × ℕ} (hp : p ∈ G.E) :
    G.IsMatching {p} := by
  constructor
  · intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact hp
  · intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_singleton] at he₁ he₂
    subst he₁
    subst he₂
    exact absurd rfl hne

lemma covered_singleton (G : FinLoopyGraph) (p : ℕ × ℕ) :
    G.covered {p} = (Paper28MatchingBound.endpts p).card := by
  unfold covered
  simp

lemma one_le_vm_of_edge (G : FinLoopyGraph) {p : ℕ × ℕ} (hp : p ∈ G.E) :
    1 ≤ G.vm := by
  have hM := G.isMatching_singleton hp
  have hle := G.le_vm_of_matching hM
  rw [G.covered_singleton] at hle
  have := card_endpts_pos p
  omega

lemma two_le_vm_of_true_edge (G : FinLoopyGraph) {p : ℕ × ℕ} (hp : p ∈ G.E)
    (hne : p.1 ≠ p.2) : 2 ≤ G.vm := by
  have hM := G.isMatching_singleton hp
  have hle := G.le_vm_of_matching hM
  rw [G.covered_singleton, card_endpts_eq] at hle
  simp [hne] at hle
  exact hle

lemma two_le_vm_of_two_loops (G : FinLoopyGraph) {a b : ℕ}
    (ha : (a, a) ∈ G.E) (hb : (b, b) ∈ G.E) (hab : a ≠ b) :
    2 ≤ G.vm := by
  have hdisj : Disjoint (Paper28MatchingBound.endpts (a, a))
      (Paper28MatchingBound.endpts (b, b)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Paper28MatchingBound.mem_endpts] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hab (hx.symm.trans hy)
    · exact hab (hx.symm.trans hy)
    · exact hab (hx.symm.trans hy)
    · exact hab (hx.symm.trans hy)
  let M : Finset (ℕ × ℕ) := {(a, a), (b, b)}
  have hM : G.IsMatching M := by
    constructor
    · intro e he
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ha
      · exact hb
    · intro e₁ he₁ e₂ he₂ hne
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hne
  have hle := G.le_vm_of_matching hM
  have hcov : G.covered M = 2 := by
    have hsum := G.covered_eq_sum_card_endpts hM
    rw [hsum]
    have hne2 : ((a, a) : ℕ × ℕ) ≠ ((b, b) : ℕ × ℕ) := by
      intro h
      apply hab
      simpa using congrArg Prod.fst h
    simp only [M]
    rw [Finset.sum_pair hne2]
    have h1 : (Paper28MatchingBound.endpts (a, a)).card = 1 := by
      rw [card_endpts_eq]; simp
    have h2 : (Paper28MatchingBound.endpts (b, b)).card = 1 := by
      rw [card_endpts_eq]; simp
    rw [h1, h2]
  rw [hcov] at hle
  exact hle

lemma two_le_vm_of_two_le_card_edges (G : FinLoopyGraph)
    (hE : 2 ≤ G.E.card) : 2 ≤ G.vm := by
  classical
  by_cases htrue : ∃ p ∈ G.E, p.1 ≠ p.2
  · rcases htrue with ⟨p, hp, hne⟩
    exact G.two_le_vm_of_true_edge hp hne
  · push_neg at htrue
    have h2 : 1 < G.E.card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
    have hp_eq : p.1 = p.2 := htrue p hp
    have hq_eq : q.1 = q.2 := htrue q hq
    have hp_val : p = (p.1, p.1) := by
      cases p with
      | mk a b => simp at hp_eq ⊢; rw [hp_eq]
    have hq_val : q = (q.1, q.1) := by
      cases q with
      | mk a b => simp at hq_eq ⊢; rw [hq_eq]
    have hab : p.1 ≠ q.1 := by
      intro h
      apply hpq
      rw [hp_val, hq_val, h]
    have hp' : (p.1, p.1) ∈ G.E := by rwa [← hp_val]
    have hq' : (q.1, q.1) ∈ G.E := by rwa [← hq_val]
    exact G.two_le_vm_of_two_loops hp' hq' hab

end FinLoopyGraph

lemma one_le_vm_of_edge_S (S : NS) {p : ℕ × ℕ} (hp : p ∈ EdgeFinset S) :
    1 ≤ vm S := by
  have h := FinLoopyGraph.one_le_vm_of_edge (eliahouGraph S) (p := p) hp
  rwa [eliahouGraph_vm] at h

lemma two_le_vm_of_two_le_card_edges_S (S : NS)
    (hE : 2 ≤ (EdgeFinset S).card) : 2 ≤ vm S := by
  have h := FinLoopyGraph.two_le_vm_of_two_le_card_edges (eliahouGraph S) hE
  rwa [eliahouGraph_vm] at h

/-- **Corollary `cor:easy-D`.** If `e(S) ≥ |X ∩ D|`, then
`e(S) vm(G(S)) ≥ 2|X ∩ D|`. -/
theorem cor_easy_D (S : NS) (he : (XcapD S).card ≤ S.embeddingDim) :
    2 * (XcapD S).card ≤ S.embeddingDim * vm S := by
  by_cases hd0 : (XcapD S).card = 0
  · rw [hd0]
    simp
  · have hle_edges := card_XcapD_le_card_edges S
    by_cases hd1 : (XcapD S).card = 1
    · have hEpos : 0 < (EdgeFinset S).card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hEpos
      have hvm1 : 1 ≤ vm S := one_le_vm_of_edge_S S hp
      have he2 : 2 ≤ S.embeddingDim :=
        NumericalSemigroup.Paper31.two_le_embeddingDim S
      rw [hd1]
      calc 2 * 1 = 2 := by norm_num
        _ ≤ S.embeddingDim := he2
        _ = S.embeddingDim * 1 := by rw [Nat.mul_one]
        _ ≤ S.embeddingDim * vm S := Nat.mul_le_mul_left _ hvm1
    · have hd2 : 2 ≤ (XcapD S).card := by omega
      have hE2 : 2 ≤ (EdgeFinset S).card := by omega
      have hvm2 : 2 ≤ vm S := two_le_vm_of_two_le_card_edges_S S hE2
      calc 2 * (XcapD S).card ≤ 2 * S.embeddingDim := Nat.mul_le_mul_left 2 he
        _ = S.embeddingDim * 2 := by rw [Nat.mul_comm]
        _ ≤ S.embeddingDim * vm S := Nat.mul_le_mul_left _ hvm2

/-! ## Matching exchange lemmas -/

namespace FinLoopyGraph

/-- Endpoint sets determine an oriented pair uniquely. -/
lemma endpts_inj_on_oriented {p q : ℕ × ℕ}
    (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (h : Paper28MatchingBound.endpts p = Paper28MatchingBound.endpts q) : p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp only at hp hq h
  have ha : a = c ∨ a = d := by
    have : a ∈ ({c, d} : Finset ℕ) := by
      have hmem : a ∈ Paper28MatchingBound.endpts (c, d) := by
        rw [← h]
        exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
      simpa [Paper28MatchingBound.endpts] using hmem
    simpa using this
  have hb : b = c ∨ b = d := by
    have : b ∈ ({c, d} : Finset ℕ) := by
      have hmem : b ∈ Paper28MatchingBound.endpts (c, d) := by
        rw [← h]
        exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
      simpa [Paper28MatchingBound.endpts] using hmem
    simpa using this
  have hc : c = a ∨ c = b := by
    have : c ∈ ({a, b} : Finset ℕ) := by
      have hmem : c ∈ Paper28MatchingBound.endpts (a, b) := by
        rw [h]
        exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
      simpa [Paper28MatchingBound.endpts] using hmem
    simpa using this
  have hd : d = a ∨ d = b := by
    have : d ∈ ({a, b} : Finset ℕ) := by
      have hmem : d ∈ Paper28MatchingBound.endpts (a, b) := by
        rw [h]
        exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
      simpa [Paper28MatchingBound.endpts] using hmem
    simpa using this
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    exact Prod.ext (by omega) (by omega)

lemma isMatching_insert_of_disjoint (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {e : ℕ × ℕ} (heE : e ∈ G.E)
    (hdisj : ∀ m ∈ M, Disjoint (Paper28MatchingBound.endpts e)
      (Paper28MatchingBound.endpts m)) :
    G.IsMatching (insert e M) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact heE
    · exact hM.1 hx
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hdisj y hy'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hdisj x hx').symm
      · exact hM.2 x hx' y hy' hxy

lemma covered_insert_of_disjoint (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {e : ℕ × ℕ} (heE : e ∈ G.E) (heNotM : e ∉ M)
    (hdisj : ∀ m ∈ M, Disjoint (Paper28MatchingBound.endpts e)
      (Paper28MatchingBound.endpts m)) :
    G.covered (insert e M) = G.covered M + (Paper28MatchingBound.endpts e).card := by
  have hN := G.isMatching_insert_of_disjoint hM heE hdisj
  rw [G.covered_eq_sum_card_endpts hN, G.covered_eq_sum_card_endpts hM,
    Finset.sum_insert heNotM]
  omega

lemma isMatching_replace_one (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {e0 e1 : ℕ × ℕ} (he0 : e0 ∈ M) (he1E : e1 ∈ G.E)
    (hdisj : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts m)) :
    G.IsMatching (insert e1 (M.erase e0)) := by
  have herase : G.IsMatching (M.erase e0) :=
    G.matching_mono hM (Finset.erase_subset e0 M)
  exact G.isMatching_insert_of_disjoint herase he1E hdisj

lemma covered_replace_one (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {e0 e1 : ℕ × ℕ} (he0 : e0 ∈ M) (he1E : e1 ∈ G.E)
    (he1NotM : e1 ∉ M)
    (hdisj : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts m)) :
    G.covered (insert e1 (M.erase e0)) + (Paper28MatchingBound.endpts e0).card =
      G.covered M + (Paper28MatchingBound.endpts e1).card := by
  have hN := G.isMatching_replace_one hM he0 he1E hdisj
  have he1NotErase : e1 ∉ M.erase e0 := by
    intro h
    exact he1NotM (Finset.mem_erase.mp h).2
  rw [G.covered_eq_sum_card_endpts hN, G.covered_eq_sum_card_endpts hM,
    Finset.sum_insert he1NotErase]
  have herase := Finset.sum_erase_add M (fun e => (Paper28MatchingBound.endpts e).card) he0
  omega

lemma isMatching_replace_two (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {e0 e1 e2 : ℕ × ℕ} (he0 : e0 ∈ M)
    (he1E : e1 ∈ G.E) (he2E : e2 ∈ G.E)
    (hdisj1 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts m))
    (hdisj2 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e2)
      (Paper28MatchingBound.endpts m))
    (hdisj12 : Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts e2)) :
    G.IsMatching (insert e1 (insert e2 (M.erase e0))) := by
  have herase : G.IsMatching (M.erase e0) :=
    G.matching_mono hM (Finset.erase_subset e0 M)
  have hins2 : G.IsMatching (insert e2 (M.erase e0)) :=
    G.isMatching_insert_of_disjoint herase he2E hdisj2
  apply G.isMatching_insert_of_disjoint hins2 he1E
  intro m hm
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · exact hdisj12
  · exact hdisj1 m hm'

lemma covered_replace_two (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) {e0 e1 e2 : ℕ × ℕ} (he0 : e0 ∈ M)
    (he1E : e1 ∈ G.E) (he2E : e2 ∈ G.E)
    (he1NotM : e1 ∉ M) (he2NotM : e2 ∉ M) (h12 : e1 ≠ e2)
    (hdisj1 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts m))
    (hdisj2 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e2)
      (Paper28MatchingBound.endpts m))
    (hdisj12 : Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts e2)) :
    G.covered (insert e1 (insert e2 (M.erase e0))) +
        (Paper28MatchingBound.endpts e0).card =
      G.covered M + (Paper28MatchingBound.endpts e1).card +
        (Paper28MatchingBound.endpts e2).card := by
  have hN := G.isMatching_replace_two hM he0 he1E he2E hdisj1 hdisj2 hdisj12
  have he2NotErase : e2 ∉ M.erase e0 := by
    intro h
    exact he2NotM (Finset.mem_erase.mp h).2
  have he1NotIns : e1 ∉ insert e2 (M.erase e0) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact h12 h1
    · exact he1NotM (Finset.mem_erase.mp h1).2
  rw [G.covered_eq_sum_card_endpts hN, G.covered_eq_sum_card_endpts hM,
    Finset.sum_insert he1NotIns, Finset.sum_insert he2NotErase]
  have herase := Finset.sum_erase_add M (fun e => (Paper28MatchingBound.endpts e).card) he0
  omega

lemma covered_le_of_eq_vm (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) (hcov : G.covered M = G.vm) {N : Finset (ℕ × ℕ)}
    (hN : G.IsMatching N) : G.covered N ≤ G.covered M := by
  rw [hcov]
  exact G.le_vm_of_matching hN

lemma no_disjoint_edge_of_max (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) (hcov : G.covered M = G.vm) {e : ℕ × ℕ}
    (heE : e ∈ G.E) (heNotM : e ∉ M)
    (hdisj : ∀ m ∈ M, Disjoint (Paper28MatchingBound.endpts e)
      (Paper28MatchingBound.endpts m)) : False := by
  have hN := G.isMatching_insert_of_disjoint hM heE hdisj
  have hle := G.covered_le_of_eq_vm hM hcov hN
  have hcadd := G.covered_insert_of_disjoint hM heE heNotM hdisj
  have hpos := card_endpts_pos e
  omega

lemma no_replace_one_of_max (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) (hcov : G.covered M = G.vm) {e0 e1 : ℕ × ℕ}
    (he0 : e0 ∈ M) (he1E : e1 ∈ G.E) (he1NotM : e1 ∉ M)
    (hdisj : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts m))
    (hc : (Paper28MatchingBound.endpts e0).card <
      (Paper28MatchingBound.endpts e1).card) : False := by
  have hN := G.isMatching_replace_one hM he0 he1E hdisj
  have hle := G.covered_le_of_eq_vm hM hcov hN
  have heq := G.covered_replace_one hM he0 he1E he1NotM hdisj
  omega

lemma no_replace_two_of_max (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) (hcov : G.covered M = G.vm) {e0 e1 e2 : ℕ × ℕ}
    (he0 : e0 ∈ M) (he1E : e1 ∈ G.E) (he2E : e2 ∈ G.E)
    (he1NotM : e1 ∉ M) (he2NotM : e2 ∉ M) (h12 : e1 ≠ e2)
    (hdisj1 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts m))
    (hdisj2 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e2)
      (Paper28MatchingBound.endpts m))
    (hdisj12 : Disjoint (Paper28MatchingBound.endpts e1)
      (Paper28MatchingBound.endpts e2))
    (hc : (Paper28MatchingBound.endpts e0).card <
      (Paper28MatchingBound.endpts e1).card + (Paper28MatchingBound.endpts e2).card) :
    False := by
  have hN := G.isMatching_replace_two hM he0 he1E he2E hdisj1 hdisj2 hdisj12
  have hle := G.covered_le_of_eq_vm hM hcov hN
  have heq := G.covered_replace_two hM he0 he1E he2E he1NotM he2NotM h12
    hdisj1 hdisj2 hdisj12
  omega

/-- The map `(a,b) ↦ {a,b}` is injective on oriented pairs with `a ≤ b`. -/
lemma sym2_mk_inj_on_oriented {p q : ℕ × ℕ}
    (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (h : (s(p.1, p.2) : Sym2 ℕ) = s(q.1, q.2)) : p = q := by
  have h' := Sym2.mk_eq_mk_iff.mp h
  rcases h' with rfl | hswap
  · rfl
  · have h1 : p.1 = q.2 := by rw [hswap]; rfl
    have h2 : p.2 = q.1 := by rw [hswap]; rfl
    have hq21 : q.2 ≤ q.1 := by rw [← h1, ← h2]; exact hp
    have hqeq : q.1 = q.2 := le_antisymm hq hq21
    exact Prod.ext (by omega) (by omega)

/-- Number of internal edges of an oriented loop graph on a `k`-vertex set is at
most `choose (k+1) 2 = k(k+1)/2`. -/
lemma card_internal_le_sym2 (G : FinLoopyGraph) (U : Finset ℕ) :
    (G.E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)).card ≤
      Nat.choose (U.card + 1) 2 := by
  classical
  let EU := G.E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)
  let f : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1, p.2)
  have hinj : Set.InjOn f ↑EU := by
    intro p hp q hq hpq
    have hpE : p ∈ G.E := (Finset.mem_filter.mp hp).1
    have hqE : q ∈ G.E := (Finset.mem_filter.mp hq).1
    exact sym2_mk_inj_on_oriented (G.edge_oriented p hpE) (G.edge_oriented q hqE) hpq
  have hsub : EU.image f ⊆ U.sym2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hpEU, rfl⟩
    have hmem := Finset.mem_filter.mp hpEU
    exact Finset.mk_mem_sym2_iff.mpr ⟨hmem.2.1, hmem.2.2⟩
  have hcard : (EU.image f).card = EU.card := Finset.card_image_of_injOn hinj
  have hle : EU.card ≤ U.sym2.card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  rw [Finset.card_sym2] at hle
  exact hle

/-- Refined internal-edge bound: if no vertex of `U \ L` carries a loop, then
the internal edges together with the non-loopy vertices `U \ L` inject into
`U.sym2`. -/
lemma card_internal_add_nonloop_le_sym2 (G : FinLoopyGraph) (U L : Finset ℕ)
    (hnoLoop : ∀ v ∈ U, v ∉ L → (v, v) ∉ G.E) :
    (G.E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)).card + (U \ L).card ≤
      Nat.choose (U.card + 1) 2 := by
  classical
  let EU := G.E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)
  let f : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1, p.2)
  let I := EU.image f
  let D0 := (U \ L).image (fun v => Sym2.diag v)
  have hinj : Set.InjOn f ↑EU := by
    intro p hp q hq hpq
    have hpE : p ∈ G.E := (Finset.mem_filter.mp hp).1
    have hqE : q ∈ G.E := (Finset.mem_filter.mp hq).1
    exact sym2_mk_inj_on_oriented (G.edge_oriented p hpE) (G.edge_oriented q hqE) hpq
  have hIcard : I.card = EU.card := Finset.card_image_of_injOn hinj
  have hDinj : Set.InjOn (Sym2.diag : ℕ → Sym2 ℕ) ↑(U \ L) := by
    intro a _ b _ h
    exact Sym2.diag_injective h
  have hDcard : D0.card = (U \ L).card := Finset.card_image_of_injOn hDinj
  have hIsub : I ⊆ U.sym2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hpEU, rfl⟩
    have hmem := Finset.mem_filter.mp hpEU
    exact Finset.mk_mem_sym2_iff.mpr ⟨hmem.2.1, hmem.2.2⟩
  have hDsub : D0 ⊆ U.sym2 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hvD, rfl⟩
    exact Finset.diag_mem_sym2_iff.mpr (Finset.mem_sdiff.mp hvD).1
  have hdisj : Disjoint I D0 := by
    rw [Finset.disjoint_left]
    intro z hzI hzD
    rcases Finset.mem_image.mp hzI with ⟨p, hpEU, hfp⟩
    rcases Finset.mem_image.mp hzD with ⟨v, hvD, hdv⟩
    have hEq : (s(p.1, p.2) : Sym2 ℕ) = Sym2.diag v := by
      dsimp [f] at hfp
      exact hfp.trans hdv.symm
    have hpv : p.1 = v ∧ p.2 = v := by
      rcases Sym2.eq_iff.mp hEq with h | h
      · exact h
      · exact h
    have hpE : p ∈ G.E := (Finset.mem_filter.mp hpEU).1
    have hvU : v ∈ U := (Finset.mem_sdiff.mp hvD).1
    have hvnotL : v ∉ L := (Finset.mem_sdiff.mp hvD).2
    have hpveq : p = (v, v) := Prod.ext hpv.1 hpv.2
    have hloop : (v, v) ∈ G.E := by rwa [hpveq] at hpE
    exact hnoLoop v hvU hvnotL hloop
  have hunion_sub : I ∪ D0 ⊆ U.sym2 := Finset.union_subset hIsub hDsub
  have hcard_union : (I ∪ D0).card = I.card + D0.card :=
    Finset.card_union_of_disjoint hdisj
  have hineq : (I ∪ D0).card ≤ U.sym2.card := Finset.card_le_card hunion_sub
  rw [hcard_union, hIcard, hDcard, Finset.card_sym2] at hineq
  exact hineq

/-- If an edge contains two distinct vertices, its endpoint set is exactly their
two-element set. -/
lemma endpts_eq_pair_of_mem_distinct (G : FinLoopyGraph) {p : ℕ × ℕ}
    (hp : p ∈ G.E) {u w : ℕ} (huw : u ≠ w)
    (hu : u ∈ Paper28MatchingBound.endpts p)
    (hw : w ∈ Paper28MatchingBound.endpts p) :
    Paper28MatchingBound.endpts p = {u, w} := by
  have hsub : ({u, w} : Finset ℕ) ⊆ Paper28MatchingBound.endpts p := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcardend : (Paper28MatchingBound.endpts p).card ≤ 2 := by
    rw [card_endpts_eq]
    split_ifs <;> omega
  have hcardpair : ({u, w} : Finset ℕ).card = 2 := Finset.card_pair huw
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- An oriented edge is determined by two distinct endpoints. -/
lemma eq_of_mem_distinct_endpts (G : FinLoopyGraph) {p q : ℕ × ℕ}
    (hp : p ∈ G.E) (hq : q ∈ G.E) {u w : ℕ} (huw : u ≠ w)
    (hup : u ∈ Paper28MatchingBound.endpts p)
    (hwp : w ∈ Paper28MatchingBound.endpts p)
    (huq : u ∈ Paper28MatchingBound.endpts q)
    (hwq : w ∈ Paper28MatchingBound.endpts q) : p = q := by
  have hp_eq := G.endpts_eq_pair_of_mem_distinct hp huw hup hwp
  have hq_eq := G.endpts_eq_pair_of_mem_distinct hq huw huq hwq
  exact endpts_inj_on_oriented (G.edge_oriented p hp) (G.edge_oriented q hq)
    (hp_eq.trans hq_eq.symm)

/-- Edges joining a fixed vertex `u` to a finite set `S` (not containing `u`)
are at most `|S|`: the other endpoint is a well-defined injective image into `S`. -/
lemma card_edges_vertex_to_set_le (G : FinLoopyGraph) {u : ℕ} {S : Finset ℕ}
    (huS : u ∉ S) :
    (G.E.filter (fun p => u ∈ Paper28MatchingBound.endpts p ∧
      (p.1 ∈ S ∨ p.2 ∈ S))).card ≤ S.card := by
  classical
  let A := G.E.filter (fun p => u ∈ Paper28MatchingBound.endpts p ∧
    (p.1 ∈ S ∨ p.2 ∈ S))
  let φ : ℕ × ℕ → ℕ := fun p => if p.1 ∈ S then p.1 else p.2
  have hφ_mem : ∀ p ∈ A, φ p ∈ S := by
    intro p hpA
    have hp := Finset.mem_filter.mp hpA
    dsimp [φ]
    split_ifs with h1
    · exact h1
    · rcases hp.2.2 with h | h
      · exact absurd h h1
      · exact h
  have hφ_endpts : ∀ p ∈ A, φ p ∈ Paper28MatchingBound.endpts p := by
    intro p hpA
    dsimp [φ]
    split_ifs with h1
    · exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
    · exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
  have hinj : Set.InjOn φ ↑A := by
    intro p hpA q hqA hpq
    have hp := Finset.mem_filter.mp hpA
    have hq := Finset.mem_filter.mp hqA
    have hwS : φ p ∈ S := hφ_mem p hpA
    have huw : u ≠ φ p := fun h => huS (h ▸ hwS)
    exact G.eq_of_mem_distinct_endpts hp.1 hq.1 huw hp.2.1 (hφ_endpts p hpA)
      hq.2.1 (by rw [hpq]; exact hφ_endpts q hqA)
  have hsub : A.image φ ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hpA, rfl⟩
    exact hφ_mem p hpA
  have hcard : A.card = (A.image φ).card := (Finset.card_image_of_injOn hinj).symm
  calc A.card = (A.image φ).card := hcard
    _ ≤ S.card := Finset.card_le_card hsub

/-- The endpoint of `p` lying in `S`, when `p` has exactly one endpoint in `S`. -/
def projTo (S : Finset ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 ∈ S then p.1 else p.2

lemma projTo_mem (S : Finset ℕ) {p : ℕ × ℕ} (h : p.1 ∈ S ∨ p.2 ∈ S) :
    projTo S p ∈ S := by
  dsimp [projTo]
  split_ifs with h1
  · exact h1
  · rcases h with h | h
    · exact absurd h h1
    · exact h

lemma projTo_mem_endpts (S : Finset ℕ) (p : ℕ × ℕ) :
    projTo S p ∈ Paper28MatchingBound.endpts p := by
  dsimp [projTo]
  split_ifs
  · exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
  · exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)

/-- If `q` is an edge from `v` to a vertex of `S`, and some edges join `u`
(`u ∉ S`) to `S`, then all such `u`-blocks are forced to use the same vertex of
`S` (by the no-split hypothesis), so at most one remains. -/
lemma card_edges_vertex_block_le_one (G : FinLoopyGraph) {u v : ℕ} {S : Finset ℕ}
    (huS : u ∉ S) (hvS : v ∉ S)
    (hnoSplit : ∀ e1 ∈ G.E, ∀ e2 ∈ G.E, ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 →
      ¬ (u ∈ Paper28MatchingBound.endpts e1 ∧ w1 ∈ Paper28MatchingBound.endpts e1 ∧
        v ∈ Paper28MatchingBound.endpts e2 ∧ w2 ∈ Paper28MatchingBound.endpts e2))
    {q : ℕ × ℕ} (hqE : q ∈ G.E) (hqv : v ∈ Paper28MatchingBound.endpts q)
    (hqS : q.1 ∈ S ∨ q.2 ∈ S) :
    (G.E.filter (fun p => u ∈ Paper28MatchingBound.endpts p ∧
      (p.1 ∈ S ∨ p.2 ∈ S))).card ≤ 1 := by
  classical
  let Au := G.E.filter (fun p => u ∈ Paper28MatchingBound.endpts p ∧
    (p.1 ∈ S ∨ p.2 ∈ S))
  let w0 := projTo S q
  have hw0S : w0 ∈ S := projTo_mem S hqS
  have hw0q : w0 ∈ Paper28MatchingBound.endpts q := projTo_mem_endpts S q
  have hvw0 : v ≠ w0 := fun h => hvS (h ▸ hw0S)
  rw [Finset.card_le_one]
  intro p hp r hr
  have hpA := Finset.mem_filter.mp hp
  have hrA := Finset.mem_filter.mp hr
  let wp := projTo S p
  have hwpS : wp ∈ S := projTo_mem S hpA.2.2
  have hwpp : wp ∈ Paper28MatchingBound.endpts p := projTo_mem_endpts S p
  have huwp : u ≠ wp := fun h => huS (h ▸ hwpS)
  have hwp_eq : wp = w0 := by
    by_contra hne
    exact hnoSplit p hpA.1 q hqE wp hwpS w0 hw0S hne
      ⟨hpA.2.1, hwpp, hqv, hw0q⟩
  have hp_eq : Paper28MatchingBound.endpts p = {u, w0} := by
    rw [← hwp_eq]
    exact G.endpts_eq_pair_of_mem_distinct hpA.1 huwp hpA.2.1 hwpp
  let wr := projTo S r
  have hwrS : wr ∈ S := projTo_mem S hrA.2.2
  have hwrr : wr ∈ Paper28MatchingBound.endpts r := projTo_mem_endpts S r
  have huur : u ≠ wr := fun h => huS (h ▸ hwrS)
  have hwr_eq : wr = w0 := by
    by_contra hne
    exact hnoSplit r hrA.1 q hqE wr hwrS w0 hw0S hne
      ⟨hrA.2.1, hwrr, hqv, hw0q⟩
  have hr_eq : Paper28MatchingBound.endpts r = {u, w0} := by
    rw [← hwr_eq]
    exact G.endpts_eq_pair_of_mem_distinct hrA.1 huur hrA.2.1 hwrr
  exact endpts_inj_on_oriented (G.edge_oriented p hpA.1) (G.edge_oriented r hrA.1)
    (hp_eq.trans hr_eq.symm)

/-- Two `u,v` blocks to a set `S` have combined size at most `|S|` when `|S|≥2`
and `u,v` never split onto distinct elements of `S`. -/
lemma card_edges_two_vertices_to_set_le (G : FinLoopyGraph) {u v : ℕ}
    (huv : u ≠ v) {S : Finset ℕ} (huS : u ∉ S) (hvS : v ∉ S)
    (hnoSplit : ∀ e1 ∈ G.E, ∀ e2 ∈ G.E, ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 →
      ¬ (u ∈ Paper28MatchingBound.endpts e1 ∧ w1 ∈ Paper28MatchingBound.endpts e1 ∧
        v ∈ Paper28MatchingBound.endpts e2 ∧ w2 ∈ Paper28MatchingBound.endpts e2))
    (hS2 : 2 ≤ S.card) :
    (G.E.filter (fun p => (u ∈ Paper28MatchingBound.endpts p ∨
      v ∈ Paper28MatchingBound.endpts p) ∧ (p.1 ∈ S ∨ p.2 ∈ S))).card ≤ S.card := by
  classical
  let A := G.E.filter (fun p => (u ∈ Paper28MatchingBound.endpts p ∨
    v ∈ Paper28MatchingBound.endpts p) ∧ (p.1 ∈ S ∨ p.2 ∈ S))
  let Au := G.E.filter (fun p => u ∈ Paper28MatchingBound.endpts p ∧
    (p.1 ∈ S ∨ p.2 ∈ S))
  let Av := G.E.filter (fun p => v ∈ Paper28MatchingBound.endpts p ∧
    (p.1 ∈ S ∨ p.2 ∈ S))
  have hA_sub : A ⊆ Au ∪ Av := by
    intro p hp
    have hf := Finset.mem_filter.mp hp
    rcases hf.2.1 with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hu, hf.2.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hv, hf.2.2⟩)
  have hnoSplit_sym : ∀ e1 ∈ G.E, ∀ e2 ∈ G.E, ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 →
      ¬ (v ∈ Paper28MatchingBound.endpts e1 ∧ w1 ∈ Paper28MatchingBound.endpts e1 ∧
        u ∈ Paper28MatchingBound.endpts e2 ∧ w2 ∈ Paper28MatchingBound.endpts e2) := by
    intro e1 he1 e2 he2 w1 hw1 w2 hw2 hne h
    exact hnoSplit e2 he2 e1 he1 w2 hw2 w1 hw1 (Ne.symm hne)
      ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
  have hAu_le : Au.card ≤ S.card := by
    simpa [Au] using G.card_edges_vertex_to_set_le (u := u) (S := S) huS
  have hAv_le : Av.card ≤ S.card := by
    simpa [Av] using G.card_edges_vertex_to_set_le (u := v) (S := S) hvS
  by_cases hAu_empty : Au = ∅
  · have hsub : A ⊆ Av := by
      intro p hp
      have := hA_sub hp
      rw [hAu_empty] at this
      simpa using this
    exact le_trans (Finset.card_le_card hsub) hAv_le
  · by_cases hAv_empty : Av = ∅
    · have hsub : A ⊆ Au := by
        intro p hp
        have := hA_sub hp
        rw [hAv_empty] at this
        simpa using this
      exact le_trans (Finset.card_le_card hsub) hAu_le
    · have hAu_ne : Au.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAu_empty
      have hAv_ne : Av.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAv_empty
      obtain ⟨p_u, hp_u⟩ := hAu_ne
      obtain ⟨p_v, hp_v⟩ := hAv_ne
      have hp_u_f := Finset.mem_filter.mp hp_u
      have hp_v_f := Finset.mem_filter.mp hp_v
      have hAu_one : Au.card ≤ 1 :=
        G.card_edges_vertex_block_le_one (u := u) (v := v) (S := S)
          huS hvS hnoSplit hp_v_f.1 hp_v_f.2.1 hp_v_f.2.2
      have hAv_one : Av.card ≤ 1 :=
        G.card_edges_vertex_block_le_one (u := v) (v := u) (S := S)
          hvS huS hnoSplit_sym hp_u_f.1 hp_u_f.2.1 hp_u_f.2.2
      have hAcard_le : A.card ≤ Au.card + Av.card := by
        calc A.card ≤ (Au ∪ Av).card := Finset.card_le_card hA_sub
          _ ≤ Au.card + Av.card := Finset.card_union_le Au Av
      change A.card ≤ S.card
      omega

/-- Number of true edges of a matching is at most half the covered vertices. -/
lemma two_mul_card_trueEdges_le_covered (G : FinLoopyGraph) {M : Finset (ℕ × ℕ)}
    (hM : G.IsMatching M) :
    2 * (M.filter (fun e => e.1 ≠ e.2)).card ≤ G.covered M := by
  have hcov := G.covered_eq_sum_card_endpts hM
  have hsum_true :
      ∑ e ∈ M.filter (fun e => e.1 ≠ e.2), (Paper28MatchingBound.endpts e).card =
        2 * (M.filter (fun e => e.1 ≠ e.2)).card := by
    have hterm : ∀ e ∈ M.filter (fun e => e.1 ≠ e.2),
        (Paper28MatchingBound.endpts e).card = 2 := by
      intro e he
      rw [card_endpts_eq]
      simp [(Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl hterm]
    simp [Nat.mul_comm]
  calc 2 * (M.filter (fun e => e.1 ≠ e.2)).card
      = ∑ e ∈ M.filter (fun e => e.1 ≠ e.2),
          (Paper28MatchingBound.endpts e).card := hsum_true.symm
    _ ≤ ∑ e ∈ M, (Paper28MatchingBound.endpts e).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (by intro x _ _; exact Nat.zero_le _)
    _ = G.covered M := hcov.symm

end FinLoopyGraph


/-- **Lemma `lem:edge-bound`.** In a finite loopy graph `G` with no isolated
vertices, `n = |V(G)|` vertices and vertex matching number `k = vm(G)`, the
number of edges satisfies `|E(G)| ≤ k(n+1)/2` (loops count as one edge).
We state and prove the equivalent doubled inequality `2|E(G)| ≤ k(n+1)`. -/
theorem edge_bound (G : FinLoopyGraph) (hno : G.NoIsolated) :
    2 * G.E.card ≤ G.vm * (G.V.card + 1) := by
  classical
  obtain ⟨M, hM, hcov⟩ := G.exists_vm_matching
  let U : Finset ℕ := M.biUnion Paper28MatchingBound.endpts
  let W : Finset ℕ := G.V \ U
  have hUsub : U ⊆ G.V := by
    intro x hx
    change x ∈ M.biUnion Paper28MatchingBound.endpts at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨e, heM, hxe⟩ := hx
    exact G.endpts_subset_V (hM.1 heM) hxe
  have hUcard : U.card = G.vm := hcov
  have hWcard : W.card = G.V.card - G.vm := by
    change (G.V \ U).card = G.V.card - G.vm
    rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  have hWmem : ∀ x ∈ W, x ∈ G.V := by
    intro x hx
    change x ∈ G.V \ U at hx
    exact (Finset.mem_sdiff.mp hx).1
  have hWnotU : ∀ x ∈ W, x ∉ U := by
    intro x hx
    change x ∈ G.V \ U at hx
    exact (Finset.mem_sdiff.mp hx).2
  have hkn : G.vm ≤ G.V.card := by
    have := Finset.card_le_card hUsub
    rw [hUcard] at this
    exact this

  -- (A) No edge has both endpoints in `W`.
  have no_WW : ∀ e ∈ G.E, ¬ (e.1 ∈ W ∧ e.2 ∈ W) := by
    intro e heE hWW
    have heNotM : e ∉ M := by
      intro heM
      have h1U : e.1 ∈ U :=
        Finset.mem_biUnion.mpr ⟨e, heM,
          Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)⟩
      exact hWnotU e.1 hWW.1 h1U
    have hdisj : ∀ m ∈ M, Disjoint (Paper28MatchingBound.endpts e)
        (Paper28MatchingBound.endpts m) := by
      intro m hm
      rw [Finset.disjoint_left]
      intro x hxe hxm
      have hxW : x ∈ W := by
        rw [Paper28MatchingBound.mem_endpts] at hxe
        rcases hxe with hx | hx
        · rw [hx]; exact hWW.1
        · rw [hx]; exact hWW.2
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨m, hm, hxm⟩
      exact hWnotU x hxW hxU
    exact G.no_disjoint_edge_of_max hM hcov heE heNotM hdisj

  -- (B) A vertex covered by a loop of `M` has no neighbour in `W`.
  have no_loop_to_W : ∀ e0 ∈ M, e0.1 = e0.2 → ∀ e1 ∈ G.E,
      ¬ ((e1.1 = e0.1 ∧ e1.2 ∈ W) ∨ (e1.2 = e0.1 ∧ e1.1 ∈ W)) := by
    intro e0 he0 hdiag e1 he1E hconn
    have huU : e0.1 ∈ U :=
      Finset.mem_biUnion.mpr ⟨e0, he0,
        Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)⟩
    have hw_exists : ∃ w ∈ W, w ∈ Paper28MatchingBound.endpts e1 ∧
        e0.1 ∈ Paper28MatchingBound.endpts e1 := by
      rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨e1.2, h2, Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl), ?_⟩
        rw [← h1]
        exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
      · refine ⟨e1.1, h2, Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl), ?_⟩
        rw [← h1]
        exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
    obtain ⟨w, hwW, hwe1, hue1⟩ := hw_exists
    have huw : e0.1 ≠ w := fun h => hWnotU w hwW (h ▸ huU)
    have he1eq : Paper28MatchingBound.endpts e1 = {e0.1, w} :=
      G.endpts_eq_pair_of_mem_distinct he1E huw hue1 hwe1
    have he1NotM : e1 ∉ M := by
      intro h
      exact hWnotU w hwW (Finset.mem_biUnion.mpr ⟨e1, h, hwe1⟩)
    have hcard0 : (Paper28MatchingBound.endpts e0).card = 1 := by
      rw [FinLoopyGraph.card_endpts_eq]
      simp [hdiag]
    have hcard1 : (Paper28MatchingBound.endpts e1).card = 2 := by
      rw [he1eq, Finset.card_pair huw]
    have hdisj : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
        (Paper28MatchingBound.endpts m) := by
      intro m hm
      rw [Finset.disjoint_left]
      intro x hxe hxm
      have hmM := Finset.mem_of_mem_erase hm
      have hmne := (Finset.mem_erase.mp hm).1
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨m, hmM, hxm⟩
      rw [he1eq] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with h1 | h1
      · have hdisjM := hM.2 e0 he0 m hmM hmne.symm
        have hx_e : x ∈ Paper28MatchingBound.endpts e0 := by
          rw [h1]
          exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
        exact (Finset.disjoint_left.mp hdisjM) hx_e hxm
      · have hwU : w ∈ U := by rw [← h1]; exact hxU
        exact hWnotU w hwW hwU
    exact G.no_replace_one_of_max hM hcov he0 he1E he1NotM hdisj (by omega)

  -- (C) Endpoints of a true edge of `M` cannot split onto two distinct
  -- vertices of `W`.
  have no_split_W : ∀ e0 ∈ M, e0.1 ≠ e0.2 →
      ∀ e1 ∈ G.E, ∀ e2 ∈ G.E, ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 →
      ¬ (e0.1 ∈ Paper28MatchingBound.endpts e1 ∧
          w1 ∈ Paper28MatchingBound.endpts e1 ∧
          e0.2 ∈ Paper28MatchingBound.endpts e2 ∧
          w2 ∈ Paper28MatchingBound.endpts e2) := by
    intro e0 he0 htrue e1 he1E e2 he2E w1 hw1W w2 hw2W hwne hconn
    rcases hconn with ⟨hu1, hw1e1, hu2, hw2e2⟩
    have hu1U : e0.1 ∈ U :=
      Finset.mem_biUnion.mpr ⟨e0, he0, Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)⟩
    have hu2U : e0.2 ∈ U :=
      Finset.mem_biUnion.mpr ⟨e0, he0, Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)⟩
    have hne1 : e0.1 ≠ w1 := fun h => hWnotU w1 hw1W (h ▸ hu1U)
    have hne2 : e0.2 ≠ w2 := fun h => hWnotU w2 hw2W (h ▸ hu2U)
    have he1eq : Paper28MatchingBound.endpts e1 = {e0.1, w1} :=
      G.endpts_eq_pair_of_mem_distinct he1E hne1 hu1 hw1e1
    have he2eq : Paper28MatchingBound.endpts e2 = {e0.2, w2} :=
      G.endpts_eq_pair_of_mem_distinct he2E hne2 hu2 hw2e2
    have he1NotM : e1 ∉ M := by
      intro h
      exact hWnotU w1 hw1W (Finset.mem_biUnion.mpr ⟨e1, h, hw1e1⟩)
    have he2NotM : e2 ∉ M := by
      intro h
      exact hWnotU w2 hw2W (Finset.mem_biUnion.mpr ⟨e2, h, hw2e2⟩)
    have h12 : e1 ≠ e2 := by
      intro h
      have hw1e2 : w1 ∈ Paper28MatchingBound.endpts e2 := by
        rw [← h]
        exact hw1e1
      rw [he2eq] at hw1e2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1e2
      rcases hw1e2 with h1 | h1
      · exact hWnotU e0.2 (h1 ▸ hw1W) hu2U
      · exact hwne h1
    have hdisj12 : Disjoint (Paper28MatchingBound.endpts e1)
        (Paper28MatchingBound.endpts e2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [he1eq] at hx1
      rw [he2eq] at hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
      · exact htrue (by omega)
      · have hw2U : w2 ∈ U := by rw [← h2, h1]; exact hu1U
        exact hWnotU w2 hw2W hw2U
      · have hw1U : w1 ∈ U := by rw [← h1, h2]; exact hu2U
        exact hWnotU w1 hw1W hw1U
      · exact hwne (by omega)
    have hdisj1 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e1)
        (Paper28MatchingBound.endpts m) := by
      intro m hm
      rw [Finset.disjoint_left]
      intro x hx1 hxm
      have hmM := Finset.mem_of_mem_erase hm
      have hmne := (Finset.mem_erase.mp hm).1
      rw [he1eq] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with h1 | h1
      · have hdisjM := hM.2 e0 he0 m hmM hmne.symm
        have hx_e : x ∈ Paper28MatchingBound.endpts e0 := by
          rw [h1]
          exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
        exact (Finset.disjoint_left.mp hdisjM) hx_e hxm
      · have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨m, hmM, hxm⟩
        have hw1U : w1 ∈ U := by rw [← h1]; exact hxU
        exact hWnotU w1 hw1W hw1U
    have hdisj2 : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts e2)
        (Paper28MatchingBound.endpts m) := by
      intro m hm
      rw [Finset.disjoint_left]
      intro x hx2 hxm
      have hmM := Finset.mem_of_mem_erase hm
      have hmne := (Finset.mem_erase.mp hm).1
      rw [he2eq] at hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with h2 | h2
      · have hdisjM := hM.2 e0 he0 m hmM hmne.symm
        have hx_e : x ∈ Paper28MatchingBound.endpts e0 := by
          rw [h2]
          exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
        exact (Finset.disjoint_left.mp hdisjM) hx_e hxm
      · have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨m, hmM, hxm⟩
        have hw2U : w2 ∈ U := by rw [← h2]; exact hxU
        exact hWnotU w2 hw2W hw2U
    have hcard0 : (Paper28MatchingBound.endpts e0).card = 2 := by
      rw [FinLoopyGraph.card_endpts_eq]
      simp [htrue]
    have hcard1 : (Paper28MatchingBound.endpts e1).card = 2 := by
      rw [he1eq, Finset.card_pair hne1]
    have hcard2 : (Paper28MatchingBound.endpts e2).card = 2 := by
      rw [he2eq, Finset.card_pair hne2]
    exact G.no_replace_two_of_max hM hcov he0 he1E he2E he1NotM he2NotM h12
      hdisj1 hdisj2 hdisj12 (by omega)

  -- (D) Replacing a true edge of `M` by a loop at one endpoint and an edge
  -- from the other endpoint to `W` is impossible.
  have no_loop_plus_W : ∀ e0 ∈ M, e0.1 ≠ e0.2 →
      ∀ u v w : ℕ, ((e0.1 = u ∧ e0.2 = v) ∨ (e0.1 = v ∧ e0.2 = u)) →
      (u, u) ∈ G.E → w ∈ W → ∀ p ∈ G.E,
        v ∈ Paper28MatchingBound.endpts p → w ∈ Paper28MatchingBound.endpts p → False := by
    intro e0 he0 htrue u v w hend hloopE hwW p hpE hvp hwp
    have huv : u ≠ v := by
      intro h
      apply htrue
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, h]
      · rw [h1, h2, h]
    have hu_e0 : u ∈ Paper28MatchingBound.endpts e0 := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1]; exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
      · rw [← h2]; exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
    have hv_e0 : v ∈ Paper28MatchingBound.endpts e0 := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]; exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
      · rw [← h1]; exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
    have he0eq : Paper28MatchingBound.endpts e0 = {u, v} :=
      G.endpts_eq_pair_of_mem_distinct (hM.1 he0) huv hu_e0 hv_e0
    have huU : u ∈ U := Finset.mem_biUnion.mpr ⟨e0, he0, hu_e0⟩
    have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨e0, he0, hv_e0⟩
    have huw : u ≠ w := fun h => hWnotU w hwW (h ▸ huU)
    have hvw : v ≠ w := fun h => hWnotU w hwW (h ▸ hvU)
    have hp_eq : Paper28MatchingBound.endpts p = {v, w} :=
      G.endpts_eq_pair_of_mem_distinct hpE hvw hvp hwp
    have hlNotM : (u, u) ∉ M := by
      intro hlM
      have hne : e0 ≠ (u, u) := by
        intro h
        apply htrue
        rw [h]
      have hdisjM := hM.2 e0 he0 (u, u) hlM hne
      exact (Finset.disjoint_left.mp hdisjM) hu_e0
        (Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl))
    have hpNotM : p ∉ M := by
      intro hpM
      exact hWnotU w hwW (Finset.mem_biUnion.mpr ⟨p, hpM, hwp⟩)
    have hpl : (u, u) ≠ p := by
      intro h
      have hw_loop : w ∈ Paper28MatchingBound.endpts (u, u) := by
        rw [h]; exact hwp
      rw [Paper28MatchingBound.mem_endpts] at hw_loop
      rcases hw_loop with hw | hw
      · have hwU : w ∈ U := by rw [hw]; exact huU
        exact hWnotU w hwW hwU
      · have hwU : w ∈ U := by rw [hw]; exact huU
        exact hWnotU w hwW hwU
    have hdisj_lp : Disjoint (Paper28MatchingBound.endpts (u, u))
        (Paper28MatchingBound.endpts p) := by
      rw [Finset.disjoint_left]
      intro x hxl hxp
      rw [Paper28MatchingBound.mem_endpts] at hxl
      rcases hxl with hxu | hxu
      · rw [hxu] at hxp
        rw [hp_eq] at hxp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with h | h
        · exact huv h
        · have hwU : w ∈ U := by rw [← h]; exact huU
          exact hWnotU w hwW hwU
      · rw [hxu] at hxp
        rw [hp_eq] at hxp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with h | h
        · exact huv h
        · have hwU : w ∈ U := by rw [← h]; exact huU
          exact hWnotU w hwW hwU
    have hdisj_l : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts (u, u))
        (Paper28MatchingBound.endpts m) := by
      intro m hm
      rw [Finset.disjoint_left]
      intro x hxl hxm
      rw [Paper28MatchingBound.mem_endpts] at hxl
      have hmM := Finset.mem_of_mem_erase hm
      have hmne := (Finset.mem_erase.mp hm).1
      have hdisjM := hM.2 e0 he0 m hmM hmne.symm
      rcases hxl with hxu | hxu
      · have hxu' : x = u := by simpa using hxu
        exact (Finset.disjoint_left.mp hdisjM) hu_e0 (by rw [← hxu']; exact hxm)
      · have hxu' : x = u := by simpa using hxu
        exact (Finset.disjoint_left.mp hdisjM) hu_e0 (by rw [← hxu']; exact hxm)
    have hdisj_p : ∀ m ∈ M.erase e0, Disjoint (Paper28MatchingBound.endpts p)
        (Paper28MatchingBound.endpts m) := by
      intro m hm
      rw [Finset.disjoint_left]
      intro x hxp hxm
      have hmM := Finset.mem_of_mem_erase hm
      have hmne := (Finset.mem_erase.mp hm).1
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨m, hmM, hxm⟩
      rw [hp_eq] at hxp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with hxv | hxw
      · have hdisjM := hM.2 e0 he0 m hmM hmne.symm
        exact (Finset.disjoint_left.mp hdisjM) hv_e0
          (by rw [← hxv]; exact hxm)
      · have hwU : w ∈ U := by rw [← hxw]; exact hxU
        exact hWnotU w hwW hwU
    have hcard0 : (Paper28MatchingBound.endpts e0).card = 2 := by
      rw [he0eq, Finset.card_pair huv]
    have hcardl : (Paper28MatchingBound.endpts (u, u)).card = 1 := by
      rw [FinLoopyGraph.card_endpts_eq]
      simp
    have hcardp : (Paper28MatchingBound.endpts p).card = 2 := by
      rw [hp_eq, Finset.card_pair hvw]
    exact G.no_replace_two_of_max hM hcov he0 hloopE hpE hlNotM hpNotM hpl
      hdisj_l hdisj_p hdisj_lp (by omega)

  -- Split all edges into internal (`EU`) and cross (`Ec`) edges.
  let EU : Finset (ℕ × ℕ) := G.E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)
  let Ec : Finset (ℕ × ℕ) := G.E.filter (fun p =>
    (p.1 ∈ U ∧ p.2 ∈ W) ∨ (p.1 ∈ W ∧ p.2 ∈ U))
  have hE_subset : G.E ⊆ EU ∪ Ec := by
    intro p hp
    have h1V : p.1 ∈ G.V := G.edge_left_mem p hp
    have h2V : p.2 ∈ G.V := G.edge_right_mem p hp
    by_cases h1U : p.1 ∈ U <;> by_cases h2U : p.2 ∈ U
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, h1U, h2U⟩)
    · have h2W : p.2 ∈ W := by
        change p.2 ∈ G.V \ U
        exact Finset.mem_sdiff.mpr ⟨h2V, h2U⟩
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, Or.inl ⟨h1U, h2W⟩⟩)
    · have h1W : p.1 ∈ W := by
        change p.1 ∈ G.V \ U
        exact Finset.mem_sdiff.mpr ⟨h1V, h1U⟩
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, Or.inr ⟨h1W, h2U⟩⟩)
    · exfalso
      have h1W : p.1 ∈ W := by
        change p.1 ∈ G.V \ U
        exact Finset.mem_sdiff.mpr ⟨h1V, h1U⟩
      have h2W : p.2 ∈ W := by
        change p.2 ∈ G.V \ U
        exact Finset.mem_sdiff.mpr ⟨h2V, h2U⟩
      exact no_WW p hp ⟨h1W, h2W⟩
  have hEcard_le : G.E.card ≤ EU.card + Ec.card := by
    calc G.E.card ≤ (EU ∪ Ec).card := Finset.card_le_card hE_subset
      _ ≤ EU.card + Ec.card := Finset.card_union_le EU Ec

  have hEU2 : 2 * EU.card ≤ G.vm * (G.vm + 1) := by
    have hEUle : EU.card ≤ Nat.choose (U.card + 1) 2 :=
      G.card_internal_le_sym2 U
    rw [hUcard] at hEUle
    calc 2 * EU.card ≤ 2 * Nat.choose (G.vm + 1) 2 :=
          Nat.mul_le_mul_left 2 hEUle
      _ = (G.vm + 1) * ((G.vm + 1) - 1) := Nat.two_mul_choose_two (G.vm + 1)
      _ = G.vm * (G.vm + 1) := by
            have hsub : G.vm + 1 - 1 = G.vm := by omega
            rw [hsub, Nat.mul_comm]

  by_cases hm0 : W.card = 0
  · -- Case `m0 = 0`: all edges are internal.
    have hWempty : W = ∅ := Finset.card_eq_zero.mp hm0
    have hEc_zero : Ec.card = 0 := by
      have hempty : Ec = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hpEc
        have hf := Finset.mem_filter.mp hpEc
        rcases hf.2 with ⟨_, h2W⟩ | ⟨h1W, _⟩
        · rw [hWempty] at h2W
          exact Finset.notMem_empty _ h2W
        · rw [hWempty] at h1W
          exact Finset.notMem_empty _ h1W
      rw [hempty]
      simp
    have hEbound : G.E.card ≤ EU.card := by omega
    calc 2 * G.E.card ≤ 2 * EU.card := Nat.mul_le_mul_left 2 hEbound
      _ ≤ G.vm * (G.vm + 1) := hEU2
      _ = G.vm * (G.V.card + 1) := by
            have hVeq : G.V.card = G.vm := by
              rw [hWcard] at hm0
              omega
            rw [hVeq]
  · by_cases hm01 : W.card = 1
    · -- Case `m0 = 1`.
      obtain ⟨w, hW_eq⟩ := Finset.card_eq_one.mp hm01
      have hwW : w ∈ W := by rw [hW_eq]; simp
      have hw_notU : w ∉ U := hWnotU w hwW
      let Lset : Finset ℕ := G.V.filter (fun v => (v, v) ∈ G.E)
      have hnoLoop : ∀ v ∈ U, v ∉ Lset → (v, v) ∉ G.E := by
        intro v _ hvnot hloop
        exact hvnot (Finset.mem_filter.mpr ⟨G.edge_left_mem (v, v) hloop, hloop⟩)
      have hEU_refined : EU.card + (U \ Lset).card ≤
          Nat.choose (G.vm + 1) 2 := by
        have h := G.card_internal_add_nonloop_le_sym2 U Lset hnoLoop
        rw [hUcard] at h
        exact h
      have hEc_eq : Ec = G.E.filter (fun p =>
          (p.1 ∈ U ∧ p.2 = w) ∨ (p.1 = w ∧ p.2 ∈ U)) := by
        ext p
        simp only [Ec, Finset.mem_filter]
        constructor
        · rintro ⟨hpE, h⟩
          refine ⟨hpE, ?_⟩
          rcases h with ⟨h1U, h2W⟩ | ⟨h1W, h2U⟩
          · left
            refine ⟨h1U, ?_⟩
            rw [hW_eq] at h2W
            simpa using h2W
          · right
            refine ⟨?_, h2U⟩
            rw [hW_eq] at h1W
            simpa using h1W
        · rintro ⟨hpE, h⟩
          refine ⟨hpE, ?_⟩
          rcases h with ⟨h1U, h2w⟩ | ⟨h1w, h2U⟩
          · left
            exact ⟨h1U, by rw [hW_eq]; simp [h2w]⟩
          · right
            exact ⟨by rw [hW_eq]; simp [h1w], h2U⟩
      let Bw : ℕ × ℕ → Finset (ℕ × ℕ) := fun e =>
        G.E.filter (fun p => (p.1 ∈ Paper28MatchingBound.endpts e ∧ p.2 = w) ∨
          (p.2 ∈ Paper28MatchingBound.endpts e ∧ p.1 = w))
      have hEc_sub_blocks : Ec ⊆ M.biUnion Bw := by
        intro p hpEc
        rw [hEc_eq] at hpEc
        have hf := Finset.mem_filter.mp hpEc
        rcases hf.2 with ⟨h1U, h2w⟩ | ⟨h1w, h2U⟩
        · rcases Finset.mem_biUnion.mp h1U with ⟨e, heM, hue⟩
          exact Finset.mem_biUnion.mpr ⟨e, heM,
            Finset.mem_filter.mpr ⟨hf.1, Or.inl ⟨hue, h2w⟩⟩⟩
        · rcases Finset.mem_biUnion.mp h2U with ⟨e, heM, hue⟩
          exact Finset.mem_biUnion.mpr ⟨e, heM,
            Finset.mem_filter.mpr ⟨hf.1, Or.inr ⟨hue, h1w⟩⟩⟩
      have hEc_le_sum : Ec.card ≤ ∑ e ∈ M, (Bw e).card := by
        calc Ec.card ≤ (M.biUnion Bw).card := Finset.card_le_card hEc_sub_blocks
          _ ≤ ∑ e ∈ M, (Bw e).card := Finset.card_biUnion_le
      have hendptsU : ∀ e ∈ M, Paper28MatchingBound.endpts e ⊆ U := by
        intro e he x hx
        exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
      have hBw_bound : ∀ e ∈ M,
          (Bw e).card ≤ (Paper28MatchingBound.endpts e \ Lset).card := by
        intro e heM
        have hw_not_ep : w ∉ Paper28MatchingBound.endpts e := by
          intro hwep
          exact hw_notU (hendptsU e heM hwep)
        by_cases hdiag : e.1 = e.2
        · have he_eq : Paper28MatchingBound.endpts e = {e.1} := by
            ext x
            simp [Paper28MatchingBound.endpts, hdiag]
          have he1L : e.1 ∈ Lset := by
            apply Finset.mem_filter.mpr
            refine ⟨G.edge_left_mem e (hM.1 heM), ?_⟩
            have heval : ((e.1, e.1) : ℕ × ℕ) = e := Prod.ext rfl hdiag
            rw [heval]
            exact hM.1 heM
          have hdiff_zero : (Paper28MatchingBound.endpts e \ Lset).card = 0 := by
            have hempty : Paper28MatchingBound.endpts e \ Lset = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro x hx
              have hx' := Finset.mem_sdiff.mp hx
              rw [he_eq] at hx'
              simp only [Finset.mem_singleton] at hx'
              exact hx'.2 (hx'.1 ▸ he1L)
            rw [hempty]
            simp
          have hBempty : Bw e = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro p hpB
            have hf := Finset.mem_filter.mp hpB
            rcases hf.2 with ⟨hp1e, hp2w⟩ | ⟨hp2e, hp1w⟩
            · have hp1_eq : p.1 = e.1 := by
                rw [he_eq] at hp1e
                simpa using hp1e
              have hp2W : p.2 ∈ W := by rw [hW_eq]; simp [hp2w]
              exact no_loop_to_W e heM hdiag p hf.1 (Or.inl ⟨hp1_eq, hp2W⟩)
            · have hp2_eq : p.2 = e.1 := by
                rw [he_eq] at hp2e
                simpa using hp2e
              have hp1W : p.1 ∈ W := by rw [hW_eq]; simp [hp1w]
              exact no_loop_to_W e heM hdiag p hf.1 (Or.inr ⟨hp2_eq, hp1W⟩)
          rw [hBempty, hdiff_zero]
          simp
        · have htrue := hdiag
          have he_eq : Paper28MatchingBound.endpts e = {e.1, e.2} :=
            G.endpts_eq_pair_of_mem_distinct (hM.1 heM) hdiag
              (Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl))
              (Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl))
          have hcard_endpts2 : (Paper28MatchingBound.endpts e).card = 2 := by
            rw [he_eq, Finset.card_pair hdiag]
          let other : ℕ × ℕ → ℕ := fun p => if p.1 = w then p.2 else p.1
          have hOther_mem : ∀ {p}, p ∈ Bw e → other p ∈ Paper28MatchingBound.endpts e := by
            intro p hpB
            have hf := Finset.mem_filter.mp hpB
            rcases hf.2 with ⟨hp1e, hp2w⟩ | ⟨hp2e, hp1w⟩
            · have hp1ne : p.1 ≠ w := by
                intro h
                exact hw_not_ep (by rw [← h]; exact hp1e)
              dsimp [other]
              rw [if_neg hp1ne]
              exact hp1e
            · dsimp [other]
              rw [if_pos hp1w]
              exact hp2e
          have hOther_in_p : ∀ {p}, p ∈ Bw e → other p ∈ Paper28MatchingBound.endpts p := by
            intro p hpB
            dsimp [other]
            split_ifs with h1
            · exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
            · exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
          have hOther_endpts_w : ∀ {p}, p ∈ Bw e → w ∈ Paper28MatchingBound.endpts p := by
            intro p hpB
            have hf := Finset.mem_filter.mp hpB
            rcases hf.2 with ⟨_, hp2w⟩ | ⟨_, hp1w⟩
            · exact Paper28MatchingBound.mem_endpts.mpr (Or.inr hp2w.symm)
            · exact Paper28MatchingBound.mem_endpts.mpr (Or.inl hp1w.symm)
          have hBw_card_le : (Bw e).card ≤ (Paper28MatchingBound.endpts e).card := by
            have hinj : Set.InjOn other ↑(Bw e) := by
              intro p hpB q hqB hpq
              have hf := Finset.mem_filter.mp hpB
              have hg := Finset.mem_filter.mp hqB
              have hp_other_e := hOther_mem hpB
              have hp_other_p := hOther_in_p hpB
              have hq_other_p := hOther_in_p hqB
              have hpw := hOther_endpts_w hpB
              have hqw := hOther_endpts_w hqB
              have hxU : other p ∈ U := Finset.mem_biUnion.mpr ⟨e, heM, hp_other_e⟩
              have hxw : other p ≠ w := fun h => hw_notU (h ▸ hxU)
              have hq_other_p' : other p ∈ Paper28MatchingBound.endpts q := by
                rw [hpq]
                exact hq_other_p
              exact G.eq_of_mem_distinct_endpts hf.1 hg.1 hxw hp_other_p hpw
                hq_other_p' hqw
            have hsub : (Bw e).image other ⊆ Paper28MatchingBound.endpts e := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨p, hpB, rfl⟩
              exact hOther_mem hpB
            have hcard := Finset.card_image_of_injOn hinj
            calc (Bw e).card = ((Bw e).image other).card := hcard.symm
              _ ≤ (Paper28MatchingBound.endpts e).card := Finset.card_le_card hsub
          by_cases hL1 : e.1 ∈ Lset <;> by_cases hL2 : e.2 ∈ Lset
          · -- both endpoints loopy: no cross edge from this matching edge
            have hdiff0 : (Paper28MatchingBound.endpts e \ Lset).card = 0 := by
              have hempty : Paper28MatchingBound.endpts e \ Lset = ∅ := by
                apply Finset.eq_empty_iff_forall_notMem.mpr
                intro x hx
                have hx' := Finset.mem_sdiff.mp hx
                rw [he_eq] at hx'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
                rcases hx'.1 with h1 | h2
                · exact hx'.2 (h1 ▸ hL1)
                · exact hx'.2 (h2 ▸ hL2)
              rw [hempty]
              simp
            have hBempty : Bw e = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro p hpB
              have hf := Finset.mem_filter.mp hpB
              have hp_other_e := hOther_mem hpB
              have hp_other_p := hOther_in_p hpB
              have hpw := hOther_endpts_w hpB
              rw [he_eq] at hp_other_e
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp_other_e
              rcases hp_other_e with hp1 | hp2
              · have hloop2 : (e.2, e.2) ∈ G.E := (Finset.mem_filter.mp hL2).2
                have hx_p : e.1 ∈ Paper28MatchingBound.endpts p := by
                  rw [← hp1]
                  exact hp_other_p
                exact no_loop_plus_W e heM hdiag e.2 e.1 w (Or.inr ⟨rfl, rfl⟩)
                  hloop2 hwW p hf.1 hx_p hpw
              · have hloop1 : (e.1, e.1) ∈ G.E := (Finset.mem_filter.mp hL1).2
                have hx_p : e.2 ∈ Paper28MatchingBound.endpts p := by
                  rw [← hp2]
                  exact hp_other_p
                exact no_loop_plus_W e heM hdiag e.1 e.2 w (Or.inl ⟨rfl, rfl⟩)
                  hloop1 hwW p hf.1 hx_p hpw
            rw [hBempty, hdiff0]
            simp
          · -- `e.1` loopy, `e.2` nonloopy
            have hdiff1 : (Paper28MatchingBound.endpts e \ Lset).card = 1 := by
              have hsing : Paper28MatchingBound.endpts e \ Lset = {e.2} := by
                rw [he_eq]
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hx, hxnotL⟩
                  rcases hx with rfl | rfl
                  · exact absurd hL1 hxnotL
                  · rfl
                · intro hx
                  rw [hx]
                  exact ⟨Or.inr rfl, hL2⟩
              rw [hsing]
              simp
            rw [hdiff1]
            rw [Finset.card_le_one]
            intro p hpB q hqB
            by_contra hpq
            have hf := Finset.mem_filter.mp hpB
            have hg := Finset.mem_filter.mp hqB
            have hp_other_e0 := hOther_mem hpB
            have hq_other_e0 := hOther_mem hqB
            have hp_other_p := hOther_in_p hpB
            have hq_other_p := hOther_in_p hqB
            have hpw := hOther_endpts_w hpB
            have hqw := hOther_endpts_w hqB
            have hne_other : other p ≠ other q := by
              intro heq
              apply hpq
              have hxU : other p ∈ U :=
                Finset.mem_biUnion.mpr ⟨e, heM, hp_other_e0⟩
              have hxw : other p ≠ w := fun h => hw_notU (h ▸ hxU)
              have hq_other_p' : other p ∈ Paper28MatchingBound.endpts q := by
                rw [heq]
                exact hq_other_p
              exact G.eq_of_mem_distinct_endpts hf.1 hg.1 hxw hp_other_p hpw
                hq_other_p' hqw
            have hp_other_e := hp_other_e0
            have hq_other_e := hq_other_e0
            rw [he_eq] at hp_other_e hq_other_e
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_other_e hq_other_e
            have hloop1 : (e.1, e.1) ∈ G.E := (Finset.mem_filter.mp hL1).2
            rcases hp_other_e with hp1 | hp2
            · have hq_other2 : other q = e.2 := by
                rcases hq_other_e with hq1 | hq2
                · exfalso
                  apply hne_other
                  rw [hp1, hq1]
                · exact hq2
              have hq_e2 : e.2 ∈ Paper28MatchingBound.endpts q := by
                rw [← hq_other2]
                exact hq_other_p
              exact no_loop_plus_W e heM hdiag e.1 e.2 w (Or.inl ⟨rfl, rfl⟩)
                hloop1 hwW q hg.1 hq_e2 hqw
            · have hp_e2 : e.2 ∈ Paper28MatchingBound.endpts p := by
                rw [← hp2]
                exact hp_other_p
              exact no_loop_plus_W e heM hdiag e.1 e.2 w (Or.inl ⟨rfl, rfl⟩)
                hloop1 hwW p hf.1 hp_e2 hpw
          · -- `e.1` nonloopy, `e.2` loopy
            have hdiff1 : (Paper28MatchingBound.endpts e \ Lset).card = 1 := by
              have hsing : Paper28MatchingBound.endpts e \ Lset = {e.1} := by
                rw [he_eq]
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hx, hxnotL⟩
                  rcases hx with rfl | rfl
                  · rfl
                  · exact absurd hL2 hxnotL
                · intro hx
                  rw [hx]
                  exact ⟨Or.inl rfl, hL1⟩
              rw [hsing]
              simp
            rw [hdiff1]
            rw [Finset.card_le_one]
            intro p hpB q hqB
            by_contra hpq
            have hf := Finset.mem_filter.mp hpB
            have hg := Finset.mem_filter.mp hqB
            have hp_other_e0 := hOther_mem hpB
            have hq_other_e0 := hOther_mem hqB
            have hp_other_p := hOther_in_p hpB
            have hq_other_p := hOther_in_p hqB
            have hpw := hOther_endpts_w hpB
            have hqw := hOther_endpts_w hqB
            have hne_other : other p ≠ other q := by
              intro heq
              apply hpq
              have hxU : other p ∈ U :=
                Finset.mem_biUnion.mpr ⟨e, heM, hp_other_e0⟩
              have hxw : other p ≠ w := fun h => hw_notU (h ▸ hxU)
              have hq_other_p' : other p ∈ Paper28MatchingBound.endpts q := by
                rw [heq]
                exact hq_other_p
              exact G.eq_of_mem_distinct_endpts hf.1 hg.1 hxw hp_other_p hpw
                hq_other_p' hqw
            have hp_other_e := hp_other_e0
            have hq_other_e := hq_other_e0
            rw [he_eq] at hp_other_e hq_other_e
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_other_e hq_other_e
            have hloop2 : (e.2, e.2) ∈ G.E := (Finset.mem_filter.mp hL2).2
            rcases hp_other_e with hp1 | hp2
            · have hp_e1 : e.1 ∈ Paper28MatchingBound.endpts p := by
                rw [← hp1]
                exact hp_other_p
              exact no_loop_plus_W e heM hdiag e.2 e.1 w (Or.inr ⟨rfl, rfl⟩)
                hloop2 hwW p hf.1 hp_e1 hpw
            · have hq_other1 : other q = e.1 := by
                rcases hq_other_e with hq1 | hq2
                · exact hq1
                · exfalso
                  apply hne_other
                  rw [hp2, hq2]
              have hq_e1 : e.1 ∈ Paper28MatchingBound.endpts q := by
                rw [← hq_other1]
                exact hq_other_p
              exact no_loop_plus_W e heM hdiag e.2 e.1 w (Or.inr ⟨rfl, rfl⟩)
                hloop2 hwW q hg.1 hq_e1 hqw
          · -- both endpoints nonloopy: cardinal bound `≤ 2` suffices
            have hdiff2 : (Paper28MatchingBound.endpts e \ Lset).card = 2 := by
              have heq_no : Paper28MatchingBound.endpts e \ Lset =
                  Paper28MatchingBound.endpts e := by
                ext x
                constructor
                · intro h
                  exact (Finset.mem_sdiff.mp h).1
                · intro hx
                  refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
                  rw [he_eq] at hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hL1
                  · exact hL2
              rw [heq_no, hcard_endpts2]
            rw [hdiff2]
            exact le_trans hBw_card_le (le_of_eq hcard_endpts2)
      have hsum_eq : ∑ e ∈ M, (Paper28MatchingBound.endpts e \ Lset).card =
          (U \ Lset).card := by
        have hbiunion : U \ Lset = M.biUnion (fun e =>
            Paper28MatchingBound.endpts e \ Lset) := by
          ext x
          constructor
          · intro hx
            have hx' := Finset.mem_sdiff.mp hx
            have hxU : x ∈ U := hx'.1
            change x ∈ M.biUnion Paper28MatchingBound.endpts at hxU
            rcases Finset.mem_biUnion.mp hxU with ⟨e, heM, hxe⟩
            exact Finset.mem_biUnion.mpr ⟨e, heM,
              Finset.mem_sdiff.mpr ⟨hxe, hx'.2⟩⟩
          · intro hx
            rcases Finset.mem_biUnion.mp hx with ⟨e, heM, hxe⟩
            have hxe' := Finset.mem_sdiff.mp hxe
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e, heM, hxe'.1⟩, hxe'.2⟩
        have hdisj : (M : Set (ℕ × ℕ)).PairwiseDisjoint
            (fun e => Paper28MatchingBound.endpts e \ Lset) := by
          intro e1 he1 e2 he2 hne
          change Disjoint (Paper28MatchingBound.endpts e1 \ Lset)
            (Paper28MatchingBound.endpts e2 \ Lset)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.disjoint_left.mp (hM.2 e1 he1 e2 he2 hne))
            (Finset.mem_sdiff.mp hx1).1 (Finset.mem_sdiff.mp hx2).1
        have hcard := Finset.card_biUnion hdisj
        rw [← hbiunion] at hcard
        exact hcard.symm
      have hEc_le_UL : Ec.card ≤ (U \ Lset).card := by
        have hsum_le : ∑ e ∈ M, (Bw e).card ≤
            ∑ e ∈ M, (Paper28MatchingBound.endpts e \ Lset).card :=
          Finset.sum_le_sum (fun e heM => hBw_bound e heM)
        rw [hsum_eq] at hsum_le
        exact le_trans hEc_le_sum hsum_le
      have hE_le_choose : G.E.card ≤ Nat.choose (G.vm + 1) 2 := by
        have hcomb : EU.card + Ec.card ≤ EU.card + (U \ Lset).card := by omega
        exact le_trans hEcard_le (le_trans hcomb hEU_refined)
      calc 2 * G.E.card ≤ 2 * Nat.choose (G.vm + 1) 2 :=
            Nat.mul_le_mul_left 2 hE_le_choose
        _ = (G.vm + 1) * ((G.vm + 1) - 1) := Nat.two_mul_choose_two (G.vm + 1)
        _ = G.vm * (G.vm + 1) := by
              have hsub : G.vm + 1 - 1 = G.vm := by omega
              rw [hsub, Nat.mul_comm]
        _ ≤ G.vm * (G.vm + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = G.vm * (G.V.card + 1) := by
              have hVcard : G.V.card = G.vm + 1 := by
                rw [hWcard] at hm01
                omega
              rw [hVcard]
    · -- Case `m0 ≥ 2`.
      have hW2 : 2 ≤ W.card := by omega
      let B : ℕ × ℕ → Finset (ℕ × ℕ) := fun e =>
        G.E.filter (fun p => (p.1 ∈ Paper28MatchingBound.endpts e ∧ p.2 ∈ W) ∨
          (p.2 ∈ Paper28MatchingBound.endpts e ∧ p.1 ∈ W))
      have hEc_sub : Ec ⊆ M.biUnion B := by
        intro p hpEc
        have hf := Finset.mem_filter.mp hpEc
        rcases hf.2 with ⟨h1U, h2W⟩ | ⟨h1W, h2U⟩
        · rcases Finset.mem_biUnion.mp h1U with ⟨e, heM, hue⟩
          exact Finset.mem_biUnion.mpr ⟨e, heM,
            Finset.mem_filter.mpr ⟨hf.1, Or.inl ⟨hue, h2W⟩⟩⟩
        · rcases Finset.mem_biUnion.mp h2U with ⟨e, heM, hue⟩
          exact Finset.mem_biUnion.mpr ⟨e, heM,
            Finset.mem_filter.mpr ⟨hf.1, Or.inr ⟨hue, h1W⟩⟩⟩
      have hEc_le_sum : Ec.card ≤ ∑ e ∈ M, (B e).card := by
        calc Ec.card ≤ (M.biUnion B).card := Finset.card_le_card hEc_sub
          _ ≤ ∑ e ∈ M, (B e).card := Finset.card_biUnion_le
      have hblock_bound : ∀ e ∈ M,
          (B e).card ≤ (if e.1 = e.2 then 0 else W.card) := by
        intro e heM
        by_cases hdiag : e.1 = e.2
        · rw [if_pos hdiag]
          have hempty : B e = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro p hpB
            have hf := Finset.mem_filter.mp hpB
            rcases hf.2 with ⟨hp1e, hp2W⟩ | ⟨hp2e, hp1W⟩
            · have hp1_eq : p.1 = e.1 := by
                have h' := Paper28MatchingBound.mem_endpts.mp hp1e
                rcases h' with h' | h'
                · exact h'
                · exact h'.trans hdiag.symm
              exact no_loop_to_W e heM hdiag p hf.1 (Or.inl ⟨hp1_eq, hp2W⟩)
            · have hp2_eq : p.2 = e.1 := by
                have h' := Paper28MatchingBound.mem_endpts.mp hp2e
                rcases h' with h' | h'
                · exact h'
                · exact h'.trans hdiag.symm
              exact no_loop_to_W e heM hdiag p hf.1 (Or.inr ⟨hp2_eq, hp1W⟩)
          rw [hempty]
          rfl
        · rw [if_neg hdiag]
          have he_eq : Paper28MatchingBound.endpts e = {e.1, e.2} :=
            G.endpts_eq_pair_of_mem_distinct (hM.1 heM) hdiag
              (Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl))
              (Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl))
          have he1W : e.1 ∉ W := by
            intro h
            exact hWnotU e.1 h
              (Finset.mem_biUnion.mpr ⟨e, heM,
                Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)⟩)
          have he2W : e.2 ∉ W := by
            intro h
            exact hWnotU e.2 h
              (Finset.mem_biUnion.mpr ⟨e, heM,
                Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)⟩)
          have hB_sub : B e ⊆ G.E.filter (fun p =>
              (e.1 ∈ Paper28MatchingBound.endpts p ∨
                e.2 ∈ Paper28MatchingBound.endpts p) ∧
              (p.1 ∈ W ∨ p.2 ∈ W)) := by
            intro p hpB
            have hf := Finset.mem_filter.mp hpB
            refine Finset.mem_filter.mpr ⟨hf.1, ?_, ?_⟩
            · rcases hf.2 with ⟨hp1e, hp2W⟩ | ⟨hp2e, hp1W⟩
              · rw [he_eq] at hp1e
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp1e
                rcases hp1e with h | h
                · left
                  rw [← h]
                  exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
                · right
                  rw [← h]
                  exact Paper28MatchingBound.mem_endpts.mpr (Or.inl rfl)
              · rw [he_eq] at hp2e
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp2e
                rcases hp2e with h | h
                · left
                  rw [← h]
                  exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
                · right
                  rw [← h]
                  exact Paper28MatchingBound.mem_endpts.mpr (Or.inr rfl)
            · rcases hf.2 with ⟨_, hp2W⟩ | ⟨_, hp1W⟩
              · exact Or.inr hp2W
              · exact Or.inl hp1W
          have hnoSplit_e : ∀ e1 ∈ G.E, ∀ e2 ∈ G.E, ∀ w1 ∈ W, ∀ w2 ∈ W,
              w1 ≠ w2 →
              ¬ (e.1 ∈ Paper28MatchingBound.endpts e1 ∧
                  w1 ∈ Paper28MatchingBound.endpts e1 ∧
                  e.2 ∈ Paper28MatchingBound.endpts e2 ∧
                  w2 ∈ Paper28MatchingBound.endpts e2) := by
            intro e1 he1 e2 he2 w1 hw1 w2 hw2 hne
            exact no_split_W e heM hdiag e1 he1 e2 he2 w1 hw1 w2 hw2 hne
          have hcard_le : (G.E.filter (fun p =>
              (e.1 ∈ Paper28MatchingBound.endpts p ∨
                e.2 ∈ Paper28MatchingBound.endpts p) ∧
              (p.1 ∈ W ∨ p.2 ∈ W))).card ≤ W.card :=
            G.card_edges_two_vertices_to_set_le hdiag he1W he2W hnoSplit_e hW2
          exact le_trans (Finset.card_le_card hB_sub) hcard_le
      have hsum_bound : ∑ e ∈ M, (B e).card ≤
          (M.filter (fun e => e.1 ≠ e.2)).card * W.card := by
        have hle := Finset.sum_le_sum (fun e heM => hblock_bound e heM)
        have heq : ∑ e ∈ M, (if e.1 = e.2 then 0 else W.card) =
            (M.filter (fun e => e.1 ≠ e.2)).card * W.card := by
          have h1 : ∀ e ∈ M, (if e.1 = e.2 then 0 else W.card) =
              (if e.1 ≠ e.2 then W.card else 0) := by
            intro e _
            by_cases h : e.1 = e.2 <;> simp [h]
          rw [Finset.sum_congr rfl h1]
          rw [← Finset.sum_filter]
          simp [Nat.mul_comm]
        calc ∑ e ∈ M, (B e).card
            ≤ ∑ e ∈ M, (if e.1 = e.2 then 0 else W.card) := hle
          _ = (M.filter (fun e => e.1 ≠ e.2)).card * W.card := heq
      have hr2 : 2 * (M.filter (fun e => e.1 ≠ e.2)).card ≤ G.vm := by
        have h := G.two_mul_card_trueEdges_le_covered hM
        rw [hcov] at h
        exact h
      have hEc2 : 2 * Ec.card ≤ G.vm * W.card := by
        have h1 : Ec.card ≤ (M.filter (fun e => e.1 ≠ e.2)).card * W.card :=
          le_trans hEc_le_sum hsum_bound
        calc 2 * Ec.card ≤ 2 * ((M.filter (fun e => e.1 ≠ e.2)).card * W.card) :=
              Nat.mul_le_mul_left 2 h1
          _ = (2 * (M.filter (fun e => e.1 ≠ e.2)).card) * W.card := by ring
          _ ≤ G.vm * W.card := Nat.mul_le_mul_right W.card hr2
      have hEcard2 : 2 * G.E.card ≤ 2 * EU.card + 2 * Ec.card := by
        calc 2 * G.E.card ≤ 2 * (EU.card + Ec.card) :=
              Nat.mul_le_mul_left 2 hEcard_le
          _ = 2 * EU.card + 2 * Ec.card := by ring
      have harg : G.vm + 1 + W.card = G.V.card + 1 := by
        rw [hWcard]
        omega
      calc 2 * G.E.card ≤ 2 * EU.card + 2 * Ec.card := hEcard2
        _ ≤ G.vm * (G.vm + 1) + G.vm * W.card := Nat.add_le_add hEU2 hEc2
        _ = G.vm * (G.vm + 1 + W.card) := by ring
        _ = G.vm * (G.V.card + 1) := by rw [harg]


/-- **Corollary `cor:easy-vertex`.** If `e(S) ≥ |V(G(S))| + 1`, then the
e-tame matching inequality `e(S) vm(G(S)) ≥ 2|X ∩ D|` holds. -/
theorem cor_easy_vertex (S : NS)
    (he : (Vfinset S).card + 1 ≤ S.embeddingDim) :
    2 * (XcapD S).card ≤ S.embeddingDim * vm S := by
  have h1 : 2 * (XcapD S).card ≤ 2 * (EdgeFinset S).card :=
    Nat.mul_le_mul_left 2 (card_XcapD_le_card_edges S)
  have h2 := edge_bound (eliahouGraph S) (eliahouGraph_noIsolated S)
  rw [eliahouGraph_vm] at h2
  change 2 * (EdgeFinset S).card ≤
    vm S * ((Vfinset S).card + 1) at h2
  have h3 : vm S * ((Vfinset S).card + 1) ≤ vm S * S.embeddingDim :=
    Nat.mul_le_mul_left (vm S) he
  calc 2 * (XcapD S).card ≤ 2 * (EdgeFinset S).card := h1
    _ ≤ vm S * ((Vfinset S).card + 1) := h2
    _ ≤ vm S * S.embeddingDim := h3
    _ = S.embeddingDim * vm S := Nat.mul_comm _ _

/-- Paper form `|E(G)| ≤ k(n+1)/2` of `lem:edge-bound` (integer division). -/
theorem lem_edge_bound (G : FinLoopyGraph) (hno : G.NoIsolated) :
    G.E.card ≤ G.vm * (G.V.card + 1) / 2 := by
  have h := edge_bound G hno
  have h' : G.E.card * 2 ≤ G.vm * (G.V.card + 1) := by
    rw [Nat.mul_comm]
    exact h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h'



end

end Paper32
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper32.prop_star_bridge
#print axioms NumericalSemigroup.Paper32.edge_bound
#print axioms NumericalSemigroup.Paper32.lem_edge_bound
#print axioms NumericalSemigroup.Paper32.cor_easy_vertex
#print axioms NumericalSemigroup.Paper32.cor_easy_D

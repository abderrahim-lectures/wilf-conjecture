import NumericalSemigroup.Paper32Bridge
import NumericalSemigroup.Paper32FamiliesBase

/-!
# Paper 32: matching-number bridge between the residue graph and `G(S)`

This module proves `vmNS S = Paper32.vm S`: the residue-graph matching number
used by the capping API and the Eliahou-graph matching number of `Paper32Core`
agree.  It transports matchings along the order-preserving map
`(u,v) ↦ (u.val, v.val)` on the Kunz residue graph.
-/

namespace NumericalSemigroup
namespace Paper32Bridge

open Paper32Capping Paper32Families
attribute [local instance] Classical.propDecidable

lemma kunzOfNS_eq_kw (S : NS) : kunzOfNS S = kw S := by
  funext i
  unfold kunzOfNS kw
  rfl

lemma KEdges_eq_edgePairs (S : NS) :
    KEdges S = edgePairs S.mult (kunzOfNS S) := by
  ext p
  rw [mem_KEdges, mem_edgePairs, kunzOfNS_eq_kw S]
  unfold IsEdge target carry
  constructor
  · rintro ⟨h1, hle, hlt, hr, heq⟩
    exact ⟨h1, hle, hlt, hr, heq⟩
  · rintro ⟨h1, hle, hlt, hr, heq⟩
    exact ⟨h1, hle, hlt, hr, heq⟩

/-! ## Transports between `Fin m × Fin m` and the Kunz residue graph -/

def toNatPair (S : NS) (e : Fin S.mult × Fin S.mult) : ℕ × ℕ :=
  (e.1.val, e.2.val)

noncomputable def toFinPair (S : NS) (p : ℕ × ℕ) : Fin S.mult × Fin S.mult :=
  if h : p.1 < S.mult ∧ p.2 < S.mult then
    (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
  else
    (⟨0, S.mult_pos⟩, ⟨0, S.mult_pos⟩)

lemma toFinPair_of_mem_KEdges {S : NS} {p : ℕ × ℕ} (hp : p ∈ KEdges S) :
    toFinPair S p = (⟨p.1, by have := mem_KEdges.mp hp; omega⟩,
      ⟨p.2, by have := mem_KEdges.mp hp; omega⟩) := by
  have h := mem_KEdges.mp hp
  unfold toFinPair
  rw [dite_eq_left (show p.1 < S.mult ∧ p.2 < S.mult from
    ⟨by omega, h.2.2.1⟩)]

lemma endpts_toFinPair (S : NS) {p : ℕ × ℕ} (hp : p ∈ KEdges S) :
    (Paper28Loopy.endpts (toFinPair S p)).image Fin.val =
      Paper32Families.ep p := by
  have h := mem_KEdges.mp hp
  rw [toFinPair_of_mem_KEdges hp]
  unfold Paper28Loopy.endpts Paper32Families.ep
  ext x
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma ep_toNatPair (S : NS) (e : Fin S.mult × Fin S.mult) :
    Paper32Families.ep (toNatPair S e) =
      (Paper28Loopy.endpts e).image Fin.val := by
  unfold Paper32Families.ep Paper28Loopy.endpts toNatPair
  ext x
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma toFinPair_valid_edge {S : NS} {p : ℕ × ℕ} (hp : p ∈ KEdges S) :
    ((toFinPair S p).1 = (toFinPair S p).2 ∧ LoopNS S (toFinPair S p).1) ∨
    ((toFinPair S p).1.val < (toFinPair S p).2.val ∧
      AdjNS S (toFinPair S p).1 (toFinPair S p).2) := by
  have h := mem_KEdges.mp hp
  obtain ⟨h1, hle, hlt, hr, heq⟩ := h
  have h1m : p.1 < S.mult := by omega
  have hkw : kunzOfNS S ((p.1 + p.2) % S.mult) =
      kunzOfNS S p.1 + kunzOfNS S p.2 +
        (if S.mult ≤ p.1 + p.2 then 1 else 0) := by
    simpa [kunzOfNS_eq_kw S, target, carry] using heq
  have hisEdge : IsEdge S.mult (kunzOfNS S) p.1 p.2 :=
    ⟨h1, hle, hlt, hr, hkw⟩
  have hp1pos : p.1 ≠ 0 := by omega
  have hp2pos : p.2 ≠ 0 := by omega
  have hu0 : (⟨p.1, h1m⟩ : Fin S.mult).val ≠ 0 := hp1pos
  have hv0 : (⟨p.2, hlt⟩ : Fin S.mult).val ≠ 0 := hp2pos
  have hsum : S.aperyRep ⟨p.1, h1m⟩ + S.aperyRep ⟨p.2, hlt⟩ ∈ S.apery :=
    (aperyRep_sum_mem_iff_isEdge S ⟨p.1, h1m⟩ ⟨p.2, hlt⟩
      hu0 hv0 hle).mpr hisEdge
  rw [toFinPair_of_mem_KEdges hp]
  by_cases heq12 : p.1 = p.2
  · left
    have huv : (⟨p.1, h1m⟩ : Fin S.mult) = ⟨p.2, hlt⟩ := Fin.ext heq12
    refine ⟨huv, ?_⟩
    unfold LoopNS
    refine ⟨hu0, ?_⟩
    simpa [huv] using hsum
  · right
    have hlt12 : p.1 < p.2 := by omega
    refine ⟨hlt12, ?_⟩
    unfold AdjNS
    exact ⟨hlt12, hu0, hv0, hsum⟩

/-- Transporting a loopy matching of the residue graph gives a matching of the
Kunz edge set with the same covered cardinality. -/
lemma isMatch_image_toNatPair (S : NS) {N : Finset (Fin S.mult × Fin S.mult)}
    (hN : Paper28Loopy.IsLoopyMatching (AdjNS S) (LoopNS S) N) :
    IsMatch (KEdges S) (N.image (toNatPair S)) ∧
      covIdx (N.image (toNatPair S)) = Paper28Loopy.covered N := by
  constructor
  · constructor
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      rcases hN.1 e he with ⟨he12, hloop⟩ | ⟨hlt, hadj⟩
      · have hloop' := hloop
        unfold LoopNS at hloop'
        have htarget : toNatPair S e = (e.1.val, e.1.val) := by
          unfold toNatPair
          rw [he12]
        rw [htarget, KEdges_eq_edgePairs, mem_edgePairs]
        have hu0 : e.1.val ≠ 0 := hloop'.1
        have hsum : S.aperyRep e.1 + S.aperyRep e.1 ∈ S.apery := hloop'.2
        exact (aperyRep_sum_mem_iff_isEdge S e.1 e.1 hu0 hu0 le_rfl).mp hsum
      · have hadj' := hadj
        unfold AdjNS at hadj'
        obtain ⟨_, hu0, hv0, hsum⟩ := hadj'
        rw [KEdges_eq_edgePairs, mem_edgePairs]
        exact (aperyRep_sum_mem_iff_isEdge S e.1 e.2 hu0 hv0
          (le_of_lt hlt)).mp hsum
    · intro e1 he1 e2 he2 hne
      rw [Finset.mem_image] at he1 he2
      obtain ⟨a1, ha1, rfl⟩ := he1
      obtain ⟨a2, ha2, rfl⟩ := he2
      have hne' : a1 ≠ a2 := by
        intro h; apply hne; rw [h]
      have hdisj := hN.2 a1 ha1 a2 ha2 hne'
      rw [ep_toNatPair S a1, ep_toNatPair S a2]
      rw [Finset.disjoint_left] at hdisj ⊢
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨v1, hv1, rfl⟩ := hx1
      obtain ⟨v2, hv2, hv12⟩ := hx2
      have hv : v2 = v1 := Fin.ext hv12
      exact hdisj (a := v1) hv1 (by simpa [hv] using hv2)
  · classical
    unfold covIdx Paper28Loopy.covered
    have hunion : ((N.image (toNatPair S)).biUnion Paper32Families.ep) =
        (N.biUnion Paper28Loopy.endpts).image Fin.val := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨e, ⟨e0, he0, rfl⟩, hx⟩
        rw [ep_toNatPair S e0] at hx
        rw [Finset.mem_image] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        exact ⟨v, ⟨e0, he0, hv⟩, rfl⟩
      · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
        refine ⟨toNatPair S e, ⟨e, he, rfl⟩, ?_⟩
        rw [ep_toNatPair S e]
        exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    rw [hunion, Finset.card_image_of_injOn
      (fun a _ b _ h => Fin.ext h)]

/-- Transporting a matching of the Kunz edge set gives a loopy matching of the
residue graph with the same covered cardinality. -/
lemma isLoopyMatching_image_toFinPair (S : NS) {M : Finset (ℕ × ℕ)}
    (hM : IsMatch (KEdges S) M) :
    Paper28Loopy.IsLoopyMatching (AdjNS S) (LoopNS S) (M.image (toFinPair S)) ∧
      Paper28Loopy.covered (M.image (toFinPair S)) = covIdx M := by
  constructor
  · constructor
    · intro e he
      rw [Finset.mem_image] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact toFinPair_valid_edge (hM.1 hp)
    · intro e1 he1 e2 he2 hne
      rw [Finset.mem_image] at he1 he2
      obtain ⟨p1, hp1, rfl⟩ := he1
      obtain ⟨p2, hp2, rfl⟩ := he2
      have hne' : p1 ≠ p2 := by
        intro h; apply hne; rw [h]
      have hdisj := hM.2 p1 hp1 p2 hp2 hne'
      rw [Finset.disjoint_left] at hdisj ⊢
      intro u hu1 hu2
      -- map endpoints to natural numbers via Fin.val
      have hu1' : u.val ∈ Paper32Families.ep p1 := by
        have hmem : u.val ∈ (Paper28Loopy.endpts (toFinPair S p1)).image Fin.val :=
          Finset.mem_image.mpr ⟨u, hu1, rfl⟩
        rw [endpts_toFinPair S (hM.1 hp1)] at hmem
        exact hmem
      have hu2' : u.val ∈ Paper32Families.ep p2 := by
        have hmem : u.val ∈ (Paper28Loopy.endpts (toFinPair S p2)).image Fin.val :=
          Finset.mem_image.mpr ⟨u, hu2, rfl⟩
        rw [endpts_toFinPair S (hM.1 hp2)] at hmem
        exact hmem
      exact hdisj hu1' hu2'
  · classical
    unfold Paper28Loopy.covered covIdx
    have hmap : ((M.image (toFinPair S)).biUnion Paper28Loopy.endpts).image Fin.val =
        M.biUnion Paper32Families.ep := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_image] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [Finset.mem_biUnion] at hv
        obtain ⟨e, he, hve⟩ := hv
        rw [Finset.mem_image] at he
        obtain ⟨p, hp, rfl⟩ := he
        have hmem : v.val ∈ (Paper28Loopy.endpts (toFinPair S p)).image Fin.val :=
          Finset.mem_image.mpr ⟨v, hve, rfl⟩
        rw [endpts_toFinPair S (hM.1 hp)] at hmem
        exact Finset.mem_biUnion.mpr ⟨p, hp, hmem⟩
      · intro hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨p, hp, hxp⟩ := hx
        have hxp' : x ∈ (Paper28Loopy.endpts (toFinPair S p)).image Fin.val := by
          rw [endpts_toFinPair S (hM.1 hp)]
          exact hxp
        rw [Finset.mem_image] at hxp'
        obtain ⟨v, hv, rfl⟩ := hxp'
        exact Finset.mem_image.mpr
          ⟨v, Finset.mem_biUnion.mpr
            ⟨toFinPair S p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hv⟩, rfl⟩
    have hinj : Set.InjOn (Fin.val : Fin S.mult → ℕ)
        ↑(((M.image (toFinPair S)).biUnion Paper28Loopy.endpts : Finset (Fin S.mult))) :=
      fun a _ b _ h => Fin.ext h
    rw [← hmap, Finset.card_image_of_injOn hinj]

lemma covered_le_vmLoopy {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (adj : V → V → Prop) [DecidableRel adj] (loop : V → Prop) [DecidablePred loop]
    {N : Finset (V × V)} (hN : Paper28Loopy.IsLoopyMatching adj loop N) :
    Paper28Loopy.covered N ≤ Paper28Loopy.vmLoopy adj loop := by
  classical
  unfold Paper28Loopy.vmLoopy
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun M : Finset (V × V) =>
      if Paper28Loopy.IsLoopyMatching adj loop M then Paper28Loopy.covered M else 0)
    (Finset.mem_univ N)
  simpa [hN] using h

/-- The residue-graph matching number equals the Kunz edge-set matching number. -/
theorem vmNS_eq_Kvm (S : NS) : vmNS S = Kvm S := by
  classical
  unfold vmNS Kvm
  apply le_antisymm
  · unfold Paper28Loopy.vmLoopy
    apply Finset.sup_le
    intro N _
    by_cases hN : Paper28Loopy.IsLoopyMatching (AdjNS S) (LoopNS S) N
    · obtain ⟨hM, hcov⟩ := isMatch_image_toNatPair S hN
      have hle := le_matchNum hM
      rw [hcov] at hle
      simpa [hN] using hle
    · simp [hN]
  · unfold Paper32Families.matchNum
    apply Finset.sup_le
    intro M _
    by_cases hM : Paper32Families.IsMatch (KEdges S) M
    · obtain ⟨hN, hcov⟩ := isLoopyMatching_image_toFinPair S hM
      have hle := covered_le_vmLoopy (AdjNS S) (LoopNS S) hN
      rw [hcov] at hle
      simpa [hM] using hle
    · simp [hM]

lemma ep_eq_endpts (p : ℕ × ℕ) :
    Paper32Families.ep p = Paper28MatchingBound.endpts p := by
  ext x
  simp [Paper32Families.ep, Paper28MatchingBound.endpts]

lemma GEdges_eq_EdgeFinset (S : NS) :
    Paper32Families.GEdges S = Paper28MatchingBound.EdgeFinset S := by
  ext p
  rw [Paper32Families.mem_GEdges, Paper28MatchingBound.mem_EdgeFinset]
  simp [Paper32Families.X, Paper28MatchingBound.Xstar]

lemma IsMatch_iff_core (S : NS) (M : Finset (ℕ × ℕ)) :
    Paper32Families.IsMatch (Paper32Families.GEdges S) M ↔
      Paper32.IsMatching S M := by
  unfold Paper32Families.IsMatch Paper32.IsMatching
  rw [GEdges_eq_EdgeFinset]
  have hdisj : (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
      Disjoint (Paper32Families.ep e1) (Paper32Families.ep e2)) ↔
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
      Disjoint (Paper28MatchingBound.endpts e1) (Paper28MatchingBound.endpts e2)) := by
    constructor <;> intro h e1 he1 e2 he2 hne
    · simpa [ep_eq_endpts] using h e1 he1 e2 he2 hne
    · simpa [ep_eq_endpts] using h e1 he1 e2 he2 hne
  exact and_congr_right (fun _ => hdisj)

lemma covIdx_eq_core_covered (M : Finset (ℕ × ℕ)) :
    Paper32Families.covIdx M = Paper32.covered M := by
  unfold Paper32Families.covIdx Paper32.covered
  unfold Paper32Families.ep Paper28MatchingBound.endpts
  rfl

lemma families_vm_eq_core (S : NS) :
    Paper32Families.vm S = Paper32.vm S := by
  unfold Paper32Families.vm Paper32.vm
  rw [GEdges_eq_EdgeFinset]
  unfold Paper32Families.matchNum
  apply Finset.sup_congr rfl
  intro M _
  have hiff := IsMatch_iff_core S M
  by_cases h : Paper32.IsMatching S M
  · have h' : Paper32Families.IsMatch (Paper28MatchingBound.EdgeFinset S) M := by
      rw [← GEdges_eq_EdgeFinset]
      exact hiff.mpr h
    simp [h, h', covIdx_eq_core_covered]
  · have h' : ¬ Paper32Families.IsMatch (Paper28MatchingBound.EdgeFinset S) M := by
      rw [← GEdges_eq_EdgeFinset]
      exact fun hh => h (hiff.mp hh)
    simp [h, h']

theorem vmNS_eq_core_vm (S : NS) : vmNS S = Paper32.vm S := by
  rw [vmNS_eq_Kvm S, Paper32Families.Kvm_eq_vm S, families_vm_eq_core S]

theorem cor_descent_reduction_core
    (hTerm : ∀ (m q : ℕ) (k : ℕ → ℕ), IsTerminal m q k → 0 ≤ M m k) :
    ∀ S : NS, S.rho = 0 →
      (S.embeddingDim : ℤ) * (Paper32.vm S : ℤ) ≥
        2 * ((Paper32.XcapD S).card : ℤ) := by
  intro S hρ
  have h := cor_descent_reduction hTerm S hρ
  rwa [XcapDN5_eq_XcapD, vmNS_eq_core_vm] at h

end Paper32Bridge
end NumericalSemigroup

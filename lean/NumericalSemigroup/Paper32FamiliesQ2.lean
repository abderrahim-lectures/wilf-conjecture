import NumericalSemigroup.Paper32FamiliesTwoGen
import NumericalSemigroup.Paper32EasyCore

namespace NumericalSemigroup
namespace Paper32Families

open Classical
open NumericalSemigroup.AperyCertificate

set_option linter.unusedVariables false

/-! ## `thm:q2` (special semigroups of depth two) -/

theorem thm_q2 (S : NS) (hρ : S.rho = 0) (hq : S.q = 2) :
    2 * (XcapD S).card ≤ S.embeddingDim * vm S := by
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  let I : Finset ℕ := Finset.Icc 1 (S.mult - 1)
  let A1 : Finset ℕ := I.filter (fun i => kw S i = 1)
  let A2 : Finset ℕ := I.filter (fun i => kw S i = 2)
  have hIcard : I.card = S.mult - 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  -- every nonzero residue has Kunz coordinate 1 or 2
  have hkw_cases : ∀ i ∈ I, kw S i = 1 ∨ kw S i = 2 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have him : i < S.mult := by omega
    have hpos := kw_pos (S := S) hi.1 him
    have hle := kw_le_q (S := S) (i := i) him
    rw [hq] at hle
    omega
  have hA2_eq_not : A2 = I.filter (fun i => ¬ kw S i = 1) := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      omega
    · intro hi
      rw [Finset.mem_filter] at hi ⊢
      rcases hkw_cases i hi.1 with h1 | h2
      · exact absurd h1 hi.2
      · exact ⟨hi.1, h2⟩
  have hpart : A1.card + A2.card = S.mult - 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := I) (p := fun i => kw S i = 1)
    have hA1 : I.filter (fun i => kw S i = 1) = A1 := rfl
    rw [hA1, ← hA2_eq_not] at hsplit
    rw [hsplit, hIcard]
  -- edges in depth two have both endpoints in A1 and target in A2
  have hEdge_kw : ∀ p ∈ KEdges S,
      kw S p.1 = 1 ∧ kw S p.2 = 1 ∧ kw S ((p.1 + p.2) % S.mult) = 2 := by
    intro p hp
    rw [mem_KEdges] at hp
    obtain ⟨h1, hle, h2m, hrne, heq⟩ := hp
    have hp1m : p.1 < S.mult := by omega
    have hk1 := kw_pos (S := S) h1 hp1m
    have hk2 := kw_pos (S := S) (by omega : 1 ≤ p.2) h2m
    have hkt := kw_le_q (S := S) (i := (p.1 + p.2) % S.mult)
      (Nat.mod_lt _ S.mult_pos)
    rw [hq] at hkt
    by_cases hge : S.mult ≤ p.1 + p.2
    · rw [if_pos hge] at heq
      exfalso
      omega
    · rw [if_neg hge] at heq
      refine ⟨?_, ?_, ?_⟩ <;> omega
  have hT_sub : KTargets S ⊆ A2 := by
    intro r hr
    rw [mem_KTargets] at hr
    obtain ⟨p, hp, hpr⟩ := hr
    have hE := hEdge_kw p hp
    have hpk := (mem_KEdges (S := S)).1 hp
    have hne : (p.1 + p.2) % S.mult ≠ 0 := hpk.2.2.2.1
    have hmodlt : (p.1 + p.2) % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · dsimp [I]
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩ <;> omega
    · rw [← hpr]
      exact hE.2.2
  -- vertices of G(S) map injectively into the ape-image of A1
  have hGV_sub : GV S ⊆ A1.image (ape S) := by
    intro x hx
    rw [mem_GV] at hx
    obtain ⟨hxX, y, hyX, hxy⟩ := hx
    have hxap : x ∈ S.apery := ((mem_X (S := S)).1 hxX).1
    have hx0 : x ≠ 0 := ((mem_X (S := S)).1 hxX).2
    obtain ⟨i, him, hxi⟩ := (mem_apery_iff_exists_ape (S := S)).1 hxap
    have hi1 : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, ape_zero] at hxi
      exact hx0 hxi
    have hmemEdge : ∃ e ∈ GEdges S, e.1 = x ∨ e.2 = x := by
      by_cases hle : x ≤ y
      · refine ⟨(x, y), ?_, Or.inl rfl⟩
        rw [mem_GEdges]
        exact ⟨hxX, hyX, hle, hxy⟩
      · have hle' : y ≤ x := by omega
        refine ⟨(y, x), ?_, Or.inr rfl⟩
        rw [mem_GEdges]
        exact ⟨hyX, hxX, hle', by rwa [Nat.add_comm]⟩
    obtain ⟨e, he, hxe⟩ := hmemEdge
    have hspec := toK_spec (S := S) he
    set p := toK S e with hpdef
    have hpK : p ∈ KEdges S := hspec.1
    have htoGE : toGE S p = e := hspec.2
    have hEk := hEdge_kw p hpK
    have hpKinfo := (mem_KEdges (S := S)).1 hpK
    have hp1m : p.1 < S.mult := by omega
    have hp2m : p.2 < S.mult := hpKinfo.2.2.1
    have hx_ep : x ∈ ep (toGE S p) := by
      rw [htoGE]
      rw [ep]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxe with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    rw [ep_toGE (S := S)] at hx_ep
    rw [Finset.mem_image] at hx_ep
    obtain ⟨v, hv, hva⟩ := hx_ep
    have hv_ep : v = p.1 ∨ v = p.2 := by
      rw [ep] at hv
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
    have hvm : v < S.mult := by
      rcases hv_ep with h | h <;> omega
    have hvi : v = i := by
      apply ape_mod_injective S hvm him
      rw [hva, hxi]
    have hkwi : kw S i = 1 := by
      rw [← hvi]
      rcases hv_ep with h | h
      · rw [h]; exact hEk.1
      · rw [h]; exact hEk.2.1
    refine Finset.mem_image.mpr ⟨i, ?_, hxi.symm⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hkwi⟩
    dsimp [I]
    rw [Finset.mem_Icc]
    exact ⟨hi1, by omega⟩
  have hGVcard_le : (GV S).card ≤ A1.card := by
    have h := Finset.card_le_card hGV_sub
    have hcard_img : (A1.image (ape S)).card = A1.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha' : a ∈ A1 := ha
      have hb' : b ∈ A1 := hb
      have haI := Finset.mem_filter.mp ha'
      have hbI := Finset.mem_filter.mp hb'
      have haIcc := Finset.mem_Icc.mp haI.1
      have hbIcc := Finset.mem_Icc.mp hbI.1
      have ham : a < S.mult := by omega
      have hbm : b < S.mult := by omega
      exact ape_mod_injective S ham hbm hab
    rwa [hcard_img] at h
  -- bridge the vertex set to the canonical `Vfinset`
  have hGV_eq : GV S = Paper28MatchingBound.Vfinset S := by
    ext x
    simp only [mem_GV, Paper28MatchingBound.mem_Vfinset, X,
      Paper28MatchingBound.Xstar]
  have hVcard_le : (Paper28MatchingBound.Vfinset S).card ≤ A1.card := by
    rw [← hGV_eq]
    exact hGVcard_le
  -- cardinal bounds on targets and embedding dimension
  have hTcard_le : (KTargets S).card ≤ A2.card := Finset.card_le_card hT_sub
  have he_eq : S.embeddingDim = S.mult - (KTargets S).card :=
    embeddingDim_eq_mult_sub_card_KTargets S
  have hV_ge : (Paper28MatchingBound.Vfinset S).card + 1 ≤ S.embeddingDim := by
    omega
  -- apply the proven easy-vertex corollary (root module)
  have hroot := Paper32.cor_easy_vertex S hV_ge
  have hXcap_eq : XcapD S = Paper32.XcapD S := rfl
  have hvm_eq : vm S = Paper32.vm S := rfl
  rwa [← hXcap_eq, ← hvm_eq] at hroot

theorem thm_q2_margin (S : NS) (hρ : S.rho = 0) (hq : S.q = 2) :
    0 ≤ margin S := by
  have h := thm_q2 S hρ hq
  unfold margin
  have hcast : ((2 * (XcapD S).card : ℕ) : ℤ) ≤
      ((S.embeddingDim * vm S : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hcast
  linarith

end Paper32Families
end NumericalSemigroup

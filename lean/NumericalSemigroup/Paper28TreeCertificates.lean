import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28TreeBase
import NumericalSemigroup.Paper28BelowNS

/-!
# Exact concrete certificates for the tree-transform counterexamples

This file formalizes the two finite counterexample theorems of Paper 28,
`thm:cistoleaves` and `thm:cistoremark511`, on concrete numerical semigroups
represented by their elements below the conductor (`ofBelow`).
All finite facts are checked in the kernel with `decide`.
-/

set_option linter.unusedVariables false

namespace NumericalSemigroup
namespace TreeTransforms

/-! ## The six concrete below-conductor sets -/

def BSB : Finset ℕ := {0, 6, 7, 9, 10}
def BUB : Finset ℕ := {0, 3, 6, 9, 10}
def BSA : Finset ℕ := {0, 6, 9, 11, 12, 13}
def BUA : Finset ℕ := {0, 3, 6, 9, 12, 13}
def BT : Finset ℕ := {0, 12, 14, 16, 19, 20, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36}
def BS : Finset ℕ := {0, 10, 12, 14, 16, 20, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36}

noncomputable def nsSB : NS :=
  ofBelow 12 BSB (by decide) (by decide) (by decide) (by decide) (by norm_num)
noncomputable def nsUB : NS :=
  ofBelow 12 BUB (by decide) (by decide) (by decide) (by decide) (by norm_num)
noncomputable def nsSA : NS :=
  ofBelow 15 BSA (by decide) (by decide) (by decide) (by decide) (by norm_num)
noncomputable def nsUA : NS :=
  ofBelow 15 BUA (by decide) (by decide) (by decide) (by decide) (by norm_num)
noncomputable def nsT : NS :=
  ofBelow 38 BT (by decide) (by decide) (by decide) (by decide) (by norm_num)
noncomputable def nsS : NS :=
  ofBelow 38 BS (by decide) (by decide) (by decide) (by decide) (by norm_num)

/-! ## Basic invariants, all by kernel computation -/

lemma nsSB_mult : nsSB.mult = 6 := by
  unfold nsSB
  exact ofBelow_mult 12 BSB _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsSB_c : nsSB.conductor = 12 := by
  unfold nsSB; exact ofBelow_conductor 12 BSB _ _ _ _ _
lemma nsSB_L : nsSB.L.card = 5 := by
  unfold nsSB
  rw [ofBelow_L_eq]
  decide
lemma nsSB_g : nsSB.genus = 7 := by
  unfold nsSB
  rw [ofBelow_genus]
  decide
lemma nsSB_P : nsSB.primitives = {6, 7, 9, 10} := by
  unfold nsSB
  rw [ofBelow_primitives_eq (m := 6) (hmult := ?_)]
  · decide
  · exact ofBelow_mult 12 BSB _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsSB_e : nsSB.embeddingDim = 4 := by
  unfold NS.embeddingDim
  rw [nsSB_P]
  decide
lemma nsSB_q : nsSB.q = 2 := by
  unfold NS.q
  rw [nsSB_c, nsSB_mult]
lemma nsSB_rho : nsSB.rho = 0 := by
  unfold NS.rho
  rw [nsSB_q, nsSB_mult, nsSB_c]
lemma nsSB_W : nsSB.W = 8 := by
  unfold NS.W
  rw [nsSB_e, nsSB_L, nsSB_c]
  norm_num

lemma nsUB_mult : nsUB.mult = 3 := by
  unfold nsUB
  exact ofBelow_mult 12 BUB _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsUB_c : nsUB.conductor = 12 := by
  unfold nsUB; exact ofBelow_conductor 12 BUB _ _ _ _ _
lemma nsUB_L : nsUB.L.card = 5 := by
  unfold nsUB; rw [ofBelow_L_eq]; decide
lemma nsUB_g : nsUB.genus = 7 := by
  unfold nsUB; rw [ofBelow_genus]; decide
lemma nsUB_P : nsUB.primitives = {3, 10, 14} := by
  unfold nsUB
  rw [ofBelow_primitives_eq (m := 3) (hmult := ?_)]
  · decide
  · exact ofBelow_mult 12 BUB _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsUB_e : nsUB.embeddingDim = 3 := by
  unfold NS.embeddingDim; rw [nsUB_P]; decide
lemma nsUB_W : nsUB.W = 3 := by
  unfold NS.W; rw [nsUB_e, nsUB_L, nsUB_c]; norm_num

lemma nsSA_mult : nsSA.mult = 6 := by
  unfold nsSA
  exact ofBelow_mult 15 BSA _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsSA_c : nsSA.conductor = 15 := by
  unfold nsSA; exact ofBelow_conductor 15 BSA _ _ _ _ _
lemma nsSA_L : nsSA.L.card = 6 := by
  unfold nsSA; rw [ofBelow_L_eq]; decide
lemma nsSA_g : nsSA.genus = 9 := by
  unfold nsSA; rw [ofBelow_genus]; decide
lemma nsSA_P : nsSA.primitives = {6, 9, 11, 13, 16} := by
  unfold nsSA
  rw [ofBelow_primitives_eq (m := 6) (hmult := ?_)]
  · decide
  · exact ofBelow_mult 15 BSA _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsSA_e : nsSA.embeddingDim = 5 := by
  unfold NS.embeddingDim; rw [nsSA_P]; decide
lemma nsSA_W : nsSA.W = 15 := by
  unfold NS.W; rw [nsSA_e, nsSA_L, nsSA_c]; norm_num

lemma nsUA_mult : nsUA.mult = 3 := by
  unfold nsUA
  exact ofBelow_mult 15 BUA _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsUA_c : nsUA.conductor = 15 := by
  unfold nsUA; exact ofBelow_conductor 15 BUA _ _ _ _ _
lemma nsUA_L : nsUA.L.card = 6 := by
  unfold nsUA; rw [ofBelow_L_eq]; decide
lemma nsUA_g : nsUA.genus = 9 := by
  unfold nsUA; rw [ofBelow_genus]; decide
lemma nsUA_P : nsUA.primitives = {3, 13, 17} := by
  unfold nsUA
  rw [ofBelow_primitives_eq (m := 3) (hmult := ?_)]
  · decide
  · exact ofBelow_mult 15 BUA _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsUA_e : nsUA.embeddingDim = 3 := by
  unfold NS.embeddingDim; rw [nsUA_P]; decide
lemma nsUA_W : nsUA.W = 3 := by
  unfold NS.W; rw [nsUA_e, nsUA_L, nsUA_c]; norm_num

lemma nsT_mult : nsT.mult = 12 := by
  unfold nsT
  exact ofBelow_mult 38 BT _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsT_c : nsT.conductor = 38 := by
  unfold nsT; exact ofBelow_conductor 38 BT _ _ _ _ _
lemma nsT_L : nsT.L.card = 18 := by
  unfold nsT; rw [ofBelow_L_eq]; decide
lemma nsT_g : nsT.genus = 20 := by
  unfold nsT; rw [ofBelow_genus]; decide
lemma nsT_P : nsT.primitives =
    {12, 14, 16, 19, 20, 22, 29} := by
  unfold nsT
  rw [ofBelow_primitives_eq (m := 12) (hmult := ?_)]
  · decide
  · exact ofBelow_mult 38 BT _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsT_e : nsT.embeddingDim = 7 := by
  unfold NS.embeddingDim; rw [nsT_P]; decide
lemma nsT_q : nsT.q = 4 := by
  unfold NS.q; rw [nsT_c, nsT_mult]
lemma nsT_rho : nsT.rho = 10 := by
  unfold NS.rho; rw [nsT_q, nsT_mult, nsT_c]
lemma nsT_W : nsT.W = 88 := by
  unfold NS.W; rw [nsT_e, nsT_L, nsT_c]; norm_num

lemma nsS_mult : nsS.mult = 10 := by
  unfold nsS
  exact ofBelow_mult 38 BS _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsS_c : nsS.conductor = 38 := by
  unfold nsS; exact ofBelow_conductor 38 BS _ _ _ _ _
lemma nsS_L : nsS.L.card = 18 := by
  unfold nsS; rw [ofBelow_L_eq]; decide
lemma nsS_g : nsS.genus = 20 := by
  unfold nsS; rw [ofBelow_genus]; decide
lemma nsS_P : nsS.primitives =
    {10, 12, 14, 16, 29, 31, 33, 35} := by
  unfold nsS
  rw [ofBelow_primitives_eq (m := 10) (hmult := ?_)]
  · decide
  · exact ofBelow_mult 38 BS _ _ _ _ _ (by decide) (by norm_num) (by decide)
lemma nsS_e : nsS.embeddingDim = 8 := by
  unfold NS.embeddingDim; rw [nsS_P]; decide
lemma nsS_W : nsS.W = 106 := by
  unfold NS.W; rw [nsS_e, nsS_L, nsS_c]; norm_num

/-! ## Child relations between the concrete semigroups -/

lemma nsS_frob : nsS.frob = 37 := by
  unfold nsS; rw [ofBelow_frob]
lemma nsUB_frob : nsUB.frob = 11 := by
  unfold nsUB; rw [ofBelow_frob]
lemma nsUA_frob : nsUA.frob = 14 := by
  unfold nsUA; rw [ofBelow_frob]

lemma nsS_specialGap_19 : IsSpecialGap nsS 19 := by
  unfold nsS
  exact (ofBelow_isSpecialGap_iff_mem 38 BS (by decide) (by decide) (by decide)
    (by decide) (by norm_num) 19).2 (by decide)

lemma nsS_isAStep_nsT : IsAStep nsS nsT := by
  have hcar : nsT.carrier = {x : ℕ | (x ∈ nsS ∧ x ≠ nsS.mult) ∨ x = 19} := by
    have hswap : BT = insert 19 (BS.erase 10) := by decide
    ext x
    change memBelow 38 BT x ↔ (memBelow 38 BS x ∧ x ≠ nsS.mult) ∨ x = 19
    rw [nsS_mult]
    rw [memBelow_swap_iff (C := 38) (BU := BS) (BS := BT) (m := 10) (u := 19)
      (by norm_num) hswap x]
  refine ⟨19, nsS_specialGap_19, ?_, ?_, ?_, hcar⟩
  · intro h
    rw [nsS_frob] at h
    norm_num at h
  · intro g hg hgF
    have hgmem : g ∈ specialBelow 38 BS := by
      apply (ofBelow_isSpecialGap_iff_mem 38 BS (by decide) (by decide) (by decide)
        (by decide) (by norm_num) g).1
      simpa [nsS] using hg
    have hg37 : g ≠ 37 := by
      intro h37
      apply hgF
      rw [nsS_frob]
      exact h37
    have hcheck : ∀ g ∈ specialBelow 38 BS, g ≠ 37 → g ≤ 19 := by decide
    exact hcheck g hgmem hg37
  · show nsS.mult < 19
    rw [nsS_mult]
    norm_num

lemma nsUB_specialGap_7 : IsSpecialGap nsUB 7 := by
  unfold nsUB
  exact (ofBelow_isSpecialGap_iff_mem 12 BUB (by decide) (by decide) (by decide)
    (by decide) (by norm_num) 7).2 (by decide)

lemma nsUB_isAStep_nsSB : IsAStep nsUB nsSB := by
  have hcar : nsSB.carrier = {x : ℕ | (x ∈ nsUB ∧ x ≠ nsUB.mult) ∨ x = 7} := by
    have hswap : BSB = insert 7 (BUB.erase 3) := by decide
    ext x
    change memBelow 12 BSB x ↔ (memBelow 12 BUB x ∧ x ≠ nsUB.mult) ∨ x = 7
    rw [nsUB_mult]
    rw [memBelow_swap_iff (C := 12) (BU := BUB) (BS := BSB) (m := 3) (u := 7)
      (by norm_num) hswap x]
  refine ⟨7, nsUB_specialGap_7, ?_, ?_, ?_, hcar⟩
  · intro h
    rw [nsUB_frob] at h
    norm_num at h
  · intro g hg hgF
    have hgmem : g ∈ specialBelow 12 BUB := by
      apply (ofBelow_isSpecialGap_iff_mem 12 BUB (by decide) (by decide) (by decide)
        (by decide) (by norm_num) g).1
      simpa [nsUB] using hg
    have hg11 : g ≠ 11 := by
      intro h11
      apply hgF
      rw [nsUB_frob]
      exact h11
    have hcheck : ∀ g ∈ specialBelow 12 BUB, g ≠ 11 → g ≤ 7 := by decide
    exact hcheck g hgmem hg11
  · show nsUB.mult < 7
    rw [nsUB_mult]
    norm_num

lemma nsUA_subFrob_11 : IsSubFrob nsUA 11 := by
  unfold nsUA
  rw [ofBelow_isSubFrob_iff 15 BUA (by decide) (by decide) (by decide)
    (by decide) (by norm_num) 11]
  decide

lemma nsUA_isBStep_nsSA : IsBStep nsUA nsSA := by
  have hcar : nsSA.carrier = {x : ℕ | (x ∈ nsUA ∧ x ≠ nsUA.mult) ∨ x = 11} := by
    have hswap : BSA = insert 11 (BUA.erase 3) := by decide
    ext x
    change memBelow 15 BSA x ↔ (memBelow 15 BUA x ∧ x ≠ nsUA.mult) ∨ x = 11
    rw [nsUA_mult]
    rw [memBelow_swap_iff (C := 15) (BU := BUA) (BS := BSA) (m := 3) (u := 11)
      (by norm_num) hswap x]
  refine ⟨11, nsUA_subFrob_11, ?_, hcar⟩
  · show nsUA.mult < 11
    rw [nsUA_mult]
    norm_num

/-! ## Leaf status of `S_B` and `S_A` -/


lemma nsSB_mem_iff (n : ℕ) : n ∈ nsSB ↔ memBelow 12 BSB n := by
  unfold nsSB
  exact ofBelow_mem_iff 12 BSB (by decide) (by decide) (by decide) (by decide) (by norm_num) n

lemma nsSA_mem_iff (n : ℕ) : n ∈ nsSA ↔ memBelow 15 BSA n := by
  unfold nsSA
  exact ofBelow_mem_iff 15 BSA (by decide) (by decide) (by decide) (by decide) (by norm_num) n

lemma nsSB_isBLeaf : IsBLeaf nsSB := by
  intro hchild
  rcases hchild with ⟨T, hT⟩
  have hStep : IsBStep T nsSB := hT
  rcases hT with ⟨u, huSub, hmu, hcar⟩
  have hmemS : ∀ x : ℕ, x ∈ nsSB ↔ (x ∈ T ∧ x ≠ T.mult) ∨ x = u := by
    intro x
    change x ∈ nsSB.carrier ↔ (x ∈ T ∧ x ≠ T.mult) ∨ x = u
    rw [hcar]
    rfl
  have hnotT_gap : ∀ s : ℕ, s ∉ nsSB → s ∈ T → s ≠ T.mult → False := by
    intro s hsS hsT hsm
    exact hsS ((hmemS s).2 (Or.inl ⟨hsT, hsm⟩))
  have hT_of_S : ∀ s : ℕ, s ∈ nsSB → s ≠ u → s ≠ T.mult → s ∈ T := by
    intro s hsS hsu hsm
    rcases (hmemS s).1 hsS with h | h
    · exact h.1
    · exact absurd h hsu
  have huS_mem : u ∈ nsSB := (hmemS u).2 (Or.inr rfl)
  have hu_prim : nsSB.IsPrimitive u := by
    refine ⟨huS_mem, huSub.pos, ?_⟩
    intro y z hy hz hyp hzp heq
    rcases (hmemS y).1 hy with ⟨hyT, _⟩ | huy
    · rcases (hmemS z).1 hz with ⟨hzT, _⟩ | huz
      · exact huSub.1 (heq ▸ T.add_mem hyT hzT)
      · omega
    · omega
  have huP : u ∈ nsSB.primitives := (NS.mem_primitives).2 hu_prim
  rw [nsSB_P] at huP
  simp at huP
  have h8gap : (8 : ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
  have h8F : (8 : ℕ) ≠ nsSB.frob := by
    have hF : nsSB.frob = 11 := by unfold nsSB; rw [ofBelow_frob]
    omega
  have hFofT : T.frob = nsSB.frob := by
    have := BStep_frob hStep
    exact this.symm
  have h8u : (8 : ℕ) < u := by
    have h8ns : (8 : ℕ) ∉ T := by
      intro h8T
      have h8m : (8 : ℕ) = T.mult := by
        by_contra hne
        exact h8gap ((hmemS 8).2 (Or.inl ⟨h8T, hne⟩))
      have hlt := BStep_mult_lt hStep
      rw [nsSB_mult] at hlt
      omega
    have h8F' : (8 : ℕ) ≠ T.frob := by omega
    have hle := huSub.2.2 8 h8ns h8F'
    have hne : (8 : ℕ) ≠ u := by
      intro h
      exact h8gap (h ▸ huS_mem)
    omega
  have hu910 : u = 9 ∨ u = 10 := by omega
  have hmt_lt : T.mult < 6 := by
    have := BStep_mult_lt hStep
    rwa [nsSB_mult] at this
  have hmt_pos : 0 < T.mult := T.mult_pos
  have hmt_notS : T.mult ∉ nsSB := by
    intro hmem
    rcases (hmemS T.mult).1 hmem with h | h
    · exact h.2 rfl
    · omega
  have hmt_cases : T.mult = 1 ∨ T.mult = 2 ∨ T.mult = 3 ∨ T.mult = 4 ∨ T.mult = 5 := by omega
  have h_gap_sum : ∀ s : ℕ, s ∉ nsSB → s ≠ T.mult → s ∈ T → T.mult ∈ T → False := by
    intro s hsS hsm hsT hmtT
    -- not used directly; placeholder
    exact hnotT_gap s hsS hsT hsm
  rcases hu910 with rfl | rfl
  · -- u = 9
    rcases hmt_cases with hm | hm | hm | hm | hm
    · -- m=1 : 1+1=2 gap
      have h1T : (1:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h2gap : (2:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 2 h2gap (T.add_mem h1T h1T) (by omega)
    · have h2T : (2:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h4gap : (4:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 4 h4gap (T.add_mem h2T h2T) (by omega)
    · -- m=3 : 3+6=9=u
      have h3T : (3:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h6S : (6:ℕ) ∈ nsSB := by rw [nsSB_mem_iff]; decide
      have h6T : (6:ℕ) ∈ T := hT_of_S 6 h6S (by omega) (by omega)
      have h9T : (9:ℕ) ∈ T := by
        have h := T.add_mem h3T h6T
        have hsum : (3:ℕ) + 6 = 9 := by norm_num
        rwa [hsum] at h
      exact huSub.1 h9T
    · have h4T : (4:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h8gap : (8:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 8 h8gap (T.add_mem h4T h4T) (by omega)
    · -- m=5 : 5+6=11 gap
      have h5T : (5:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h6S : (6:ℕ) ∈ nsSB := by rw [nsSB_mem_iff]; decide
      have h6T : (6:ℕ) ∈ T := hT_of_S 6 h6S (by omega) (by omega)
      have h11gap : (11:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 11 h11gap (T.add_mem h5T h6T) (by omega)
  · -- u = 10
    rcases hmt_cases with hm | hm | hm | hm | hm
    · have h1T : (1:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h2gap : (2:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 2 h2gap (T.add_mem h1T h1T) (by omega)
    · have h2T : (2:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h4gap : (4:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 4 h4gap (T.add_mem h2T h2T) (by omega)
    · -- m=3 : 3+7=10=u
      have h3T : (3:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h7S : (7:ℕ) ∈ nsSB := by rw [nsSB_mem_iff]; decide
      have h7T : (7:ℕ) ∈ T := hT_of_S 7 h7S (by omega) (by omega)
      have h10T : (10:ℕ) ∈ T := by
        have h := T.add_mem h3T h7T
        have hsum : (3:ℕ) + 7 = 10 := by norm_num
        rwa [hsum] at h
      exact huSub.1 h10T
    · have h4T : (4:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h8gap : (8:ℕ) ∉ nsSB := by rw [nsSB_mem_iff]; decide
      exact hnotT_gap 8 h8gap (T.add_mem h4T h4T) (by omega)
    · -- m=5 : 5+5=10=u
      have h5T : (5:ℕ) ∈ T := by rw [← hm]; exact T.mult_mem
      have h10T : (10:ℕ) ∈ T := by
        have h := T.add_mem h5T h5T
        have hsum : (5:ℕ) + 5 = 10 := by norm_num
        rwa [hsum] at h
      exact huSub.1 h10T

lemma nsSA_no_A_child : ¬ ∃ T : NS, IsAStep T nsSA := by
  rintro ⟨T, hT⟩
  rcases AChild_special_gap_below_mult hT with ⟨h, hSG, hhlt⟩
  have hmem : h ∈ specialBelow 15 BSA := by
    apply (ofBelow_isSpecialGap_iff_mem 15 BSA (by decide) (by decide) (by decide)
      (by decide) (by norm_num) h).1
    simpa [nsSA] using hSG
  have hlt6 : h < 6 := by
    have h' := hhlt
    rw [nsSA_mult] at h'
    exact h' 
  have hcheck : ∀ h ∈ specialBelow 15 BSA, 6 ≤ h := by decide
  have hge6 := hcheck h hmem
  omega

lemma nsSA_not_BLeaf : ¬ IsBLeaf nsSA := by
  intro hleaf
  exact hleaf ⟨nsUA, nsUA_isBStep_nsSA⟩

lemma nsSB_not_ALeaf : ∃ T : NS, IsAStep T nsSB :=
  ⟨nsUB, nsUB_isAStep_nsSB⟩

lemma nsUB_at_g7_L5 : nsUB.genus = 7 ∧ nsUB.L.card = 5 :=
  ⟨nsUB_g, nsUB_L⟩

lemma nsUA_at_g9_L6 : nsUA.genus = 9 ∧ nsUA.L.card = 6 :=
  ⟨nsUA_g, nsUA_L⟩

/-! ## Theorem `thm:cistoleaves` -/

theorem theorem_cistoleaves :
    nsSB.genus = 7 ∧ nsSB.L.card = 5 ∧ nsSB.mult = 6 ∧
    nsSB.conductor = 12 ∧ nsSB.embeddingDim = 4 ∧ nsSB.W = 8 ∧
    nsSB.primitives = {6, 7, 9, 10} ∧
    IsBLeaf nsSB ∧ IsAStep nsUB nsSB ∧
    nsUB.embeddingDim = 3 ∧ nsUB.W = 3 ∧
    nsSA.genus = 9 ∧ nsSA.L.card = 6 ∧ nsSA.mult = 6 ∧
    nsSA.conductor = 15 ∧ nsSA.embeddingDim = 5 ∧ nsSA.W = 15 ∧
    nsSA.primitives = {6, 9, 11, 13, 16} ∧
    (¬ ∃ T : NS, IsAStep T nsSA) ∧ IsBStep nsUA nsSA ∧
    nsUA.embeddingDim = 3 ∧ nsUA.W = 3 := by
  exact ⟨nsSB_g, nsSB_L, nsSB_mult, nsSB_c, nsSB_e, nsSB_W, nsSB_P,
    nsSB_isBLeaf, nsUB_isAStep_nsSB, nsUB_e, nsUB_W,
    nsSA_g, nsSA_L, nsSA_mult, nsSA_c, nsSA_e, nsSA_W, nsSA_P,
    nsSA_no_A_child, nsUA_isBStep_nsSA, nsUA_e, nsUA_W⟩

/-! ## Uniqueness of the A-child of `T` (`thm:cistoremark511`) -/

lemma NS_ext_carrier {S T : NS} (h : S.carrier = T.carrier) : S = T := by
  cases S with
  | mk c1 z1 a1 f1 e1 =>
    cases T with
    | mk c2 z2 a2 f2 e2 =>
      simp only at h
      subst c2
      rfl

lemma memBelow_iff_mem_of_lt {C : ℕ} {B : Finset ℕ} {x : ℕ} (hx : x < C) :
    memBelow C B x ↔ x ∈ B := by
  unfold memBelow
  constructor
  · rintro (h | h)
    · exact h.2
    · omega
  · intro hB
    exact Or.inl ⟨hx, hB⟩

lemma IsSpecialGap_congr_carrier {S T : NS} (hcar : S.carrier = T.carrier) (h : ℕ) :
    IsSpecialGap S h ↔ IsSpecialGap T h := by
  unfold IsSpecialGap
  have hmem : ∀ x : ℕ, x ∈ S ↔ x ∈ T := by
    intro x
    change x ∈ S.carrier ↔ x ∈ T.carrier
    rw [hcar]
  simp only [hmem]

lemma isSpecialGap_of_memBelow_iff {U : NS} {C : ℕ} {B : Finset ℕ}
    (hmem : ∀ x : ℕ, memBelow C B x ↔ x ∈ U) {g : ℕ}
    (hg : g ∈ specialBelow C B) : IsSpecialGap U g := by
  rw [specialBelow, Finset.mem_filter, Finset.mem_range] at hg
  rcases hg with ⟨hgC, hgB, h2g, hsum⟩
  have hgS : g ∉ U := by
    intro hmemU
    have hmb := (hmem g).2 hmemU
    have := (memBelow_iff_mem_of_lt hgC).1 hmb
    exact hgB this
  have h2S : 2 * g ∈ U := (hmem (2 * g)).1 h2g
  refine ⟨hgS, h2S, ?_⟩
  intro s hsU hspos
  have hsmb := (hmem s).2 hsU
  by_cases hsC : s < C
  · have hsB := (memBelow_iff_mem_of_lt hsC).1 hsmb
    exact (hmem (g + s)).1 (hsum s hsB hspos)
  · have hsge : C ≤ s := by omega
    have hgsge : C ≤ g + s := le_trans hsge (Nat.le_add_left s g)
    exact (hmem (g + s)).1 (Or.inr hgsge)

lemma carrier_swap_of_eq {U V : NS} {m hd : ℕ}
    (hcar : V.carrier = {x : ℕ | (x ∈ U ∧ x ≠ m) ∨ x = hd})
    (hh_notU : hd ∉ U) (hmU : m ∈ U) (hmh : m ≠ hd) :
    U.carrier = {x : ℕ | (x ∈ V ∧ x ≠ hd) ∨ x = m} := by
  ext x
  constructor
  · intro hx
    by_cases hxm : x = m
    · exact Or.inr hxm
    · left
      refine ⟨?_, ?_⟩
      · have hmem : x ∈ V ↔ (x ∈ U ∧ x ≠ m) ∨ x = hd := by
          change x ∈ V.carrier ↔ _
          rw [hcar]
          rfl
        exact hmem.2 (Or.inl ⟨hx, hxm⟩)
      · intro hxh
        exact hh_notU (hxh ▸ hx)
  · rintro (⟨hxV, hxh⟩ | rfl)
    · have hmem := hxV
      change x ∈ V.carrier at hmem
      rw [hcar] at hmem
      rcases hmem with ⟨hxU, _⟩ | hxv
      · exact hxU
      · exact absurd hxv hxh
    · exact hmU

lemma aStep_frob {S T : NS} (h : IsAStep S T) : T.frob = S.frob := by
  rcases h with ⟨hd, hSG, hdF, hmax, hmd, hcar⟩
  have hd_le : hd ≤ S.frob := S.le_frob hSG.1
  have hd_lt : hd < S.frob := lt_of_le_of_ne hd_le hdF
  have hmS : S.mult < S.frob := lt_trans hmd hd_lt
  have hmemT : ∀ x : ℕ, x ∈ T ↔ (x ∈ S ∧ x ≠ S.mult) ∨ x = hd := by
    intro x
    change x ∈ T.carrier ↔ _
    rw [hcar]
    rfl
  have hFnot : S.frob ∉ T := by
    intro hmem
    rcases (hmemT S.frob).1 hmem with ⟨hS, _⟩ | hFh
    · exact S.frob_not_mem hS
    · exact hdF hFh.symm
  have hbound : ∀ n : ℕ, n ∉ T → n ≤ S.frob := by
    intro n hn
    by_contra hle
    have hgt : S.frob < n := Nat.lt_of_not_ge hle
    have hnS : n ∈ S := S.mem_of_conductor_le (by unfold NS.conductor; omega)
    have hnm : n ≠ S.mult := by omega
    apply hn
    exact (hmemT n).2 (Or.inl ⟨hnS, hnm⟩)
  exact le_antisymm (hbound T.frob T.frob_not_mem) (T.le_frob hFnot)

lemma aStep_mult_specialGap_and_lt {U V : NS} (h : IsAStep U V) :
    IsSpecialGap V U.mult ∧ U.mult < V.mult := by
  rcases h with ⟨hd, hSG, hdF, hmax, hmd, hcar⟩
  have hdpos : 0 < hd := by
    have hne0 : hd ≠ 0 := by
      intro h0
      rw [h0] at hSG
      exact hSG.1 U.zero_mem
    omega
  have hmU_pos : 0 < U.mult := U.mult_pos
  have hmemV : ∀ x : ℕ, x ∈ V ↔ (x ∈ U ∧ x ≠ U.mult) ∨ x = hd := by
    intro x
    change x ∈ V.carrier ↔ _
    rw [hcar]
    rfl
  have hmt_notV : U.mult ∉ V := by
    intro hmem
    rcases (hmemV U.mult).1 hmem with ⟨_, hne⟩ | heq
    · exact hne rfl
    · exact hmd heq.symm
  have h2m_memV : 2 * U.mult ∈ V := by
    have h2U : 2 * U.mult ∈ U := by
      rw [two_mul]
      exact U.add_mem U.mult_mem U.mult_mem
    have h2ne : 2 * U.mult ≠ U.mult := by omega
    exact (hmemV (2 * U.mult)).2 (Or.inl ⟨h2U, h2ne⟩)
  have hsumV : ∀ s : ℕ, s ∈ V → 0 < s → U.mult + s ∈ V := by
    intro s hsV hspos
    rcases (hmemV s).1 hsV with ⟨hsU, hsm⟩ | rfl
    · have hsumU : U.mult + s ∈ U := U.add_mem U.mult_mem hsU
      have hne : U.mult + s ≠ U.mult := by omega
      exact (hmemV (U.mult + s)).2 (Or.inl ⟨hsumU, hne⟩)
    · have hsumU : U.mult + hd ∈ U := by
        have := hSG.2.2 U.mult U.mult_mem U.mult_pos
        simpa [Nat.add_comm] using this
      have hne : U.mult + hd ≠ U.mult := by omega
      exact (hmemV (U.mult + hd)).2 (Or.inl ⟨hsumU, hne⟩)
  have hSG_V : IsSpecialGap V U.mult := ⟨hmt_notV, h2m_memV, hsumV⟩
  have hlt : U.mult < V.mult := by
    have hall : ∀ x : ℕ, x ∈ V → 0 < x → U.mult < x := by
      intro x hxV hxpos
      rcases (hmemV x).1 hxV with ⟨hxU, hxm⟩ | rfl
      · have hle : U.mult ≤ x := U.mult_le hxU hxpos
        exact lt_of_le_of_ne hle hxm
      · exact hmd
    exact hall V.mult V.mult_mem V.mult_pos
  exact ⟨hSG_V, hlt⟩

def AChildCandidateOK (hd : ℕ) : Prop :=
  let BU : Finset ℕ := insert 10 (BT.erase hd)
  0 ∈ BU ∧
  (∀ x ∈ BU, x < 38) ∧
  (∀ x ∈ BU, ∀ y ∈ BU, x + y < 38 → x + y ∈ BU) ∧
  (37 ∉ BU) ∧
  (∀ x ∈ BU, 0 < x → 10 ≤ x) ∧
  hd ∈ specialBelow 38 BU ∧
  (∀ g ∈ specialBelow 38 BU, g ≠ 37 → g ≤ hd)

lemma nsT_specialBelow_eq : specialBelow 38 BT = {10, 27, 37} := by decide

lemma nsS_unique_A_child (U : NS) (hU : IsAStep U nsT) : U = nsS := by
  have hmSG_T := aStep_mult_specialGap_and_lt hU
  rcases hmSG_T with ⟨hm_sg, hm_lt⟩
  rcases hU with ⟨hd, hSG, hdF, hmax, hmd, hcar⟩
  have hmemT : ∀ x : ℕ, x ∈ nsT ↔ (x ∈ U ∧ x ≠ U.mult) ∨ x = hd := by
    intro x
    change x ∈ nsT.carrier ↔ (x ∈ U ∧ x ≠ U.mult) ∨ x = hd
    rw [hcar]
    rfl
  -- m = U.mult is a special gap of T below 12, hence equals 10
  have hm_sg_below : U.mult ∈ specialBelow 38 BT := by
    apply (ofBelow_isSpecialGap_iff_mem 38 BT (by decide) (by decide) (by decide)
      (by decide) (by norm_num) U.mult).1
    simpa [nsT] using hm_sg
  have hm10 : U.mult = 10 := by
    rw [nsT_specialBelow_eq] at hm_sg_below
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_sg_below
    have hlt12 : U.mult < 12 := by simpa [nsT_mult] using hm_lt
    omega
  -- hd is primitive in T
  have hdT : hd ∈ nsT := (hmemT hd).2 (Or.inr rfl)
  have hdpos : 0 < hd := by omega
  have hd_primT : nsT.IsPrimitive hd := by
    refine ⟨hdT, hdpos, ?_⟩
    intro a b haT hbT hapos hbpos heq
    rcases (hmemT a).1 haT with ⟨haU, ham⟩ | hah
    · rcases (hmemT b).1 hbT with ⟨hbU, hbm⟩ | hbh
      · exact hSG.1 (heq ▸ U.add_mem haU hbU)
      · omega
    · omega
  have hdP : hd ∈ nsT.primitives := (NS.mem_primitives).2 hd_primT
  rw [nsT_P] at hdP
  simp at hdP
  have hdPset : hd ∈ ({12, 14, 16, 19, 20, 22, 29} : Finset ℕ) := by
    simpa using hdP
  -- carrier swap: U is described by BU = insert 10 (BT.erase hd)
  have hcarU : U.carrier = {x : ℕ | (x ∈ nsT ∧ x ≠ hd) ∨ x = 10} := by
    have := carrier_swap_of_eq (U := U) (V := nsT) (m := U.mult) (hd := hd)
      hcar hSG.1 U.mult_mem (by omega)
    rw [hm10] at this
    exact this
  let BU : Finset ℕ := insert 10 (BT.erase hd)
  have hTcond : nsT.conductor = 38 := by
    unfold NS.conductor; rw [show nsT.frob = 37 by unfold nsT; rw [ofBelow_frob]]; norm_num
  have hUfrob : U.frob = 37 := by
    rw [aStep_frob ⟨hd, hSG, hdF, hmax, hmd, hcar⟩]
    unfold nsT at hTcond ⊢
    exact ofBelow_frob 38 BT (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hUcond : U.conductor = 38 := by
    unfold NS.conductor; rw [hUfrob]
  -- equivalence between memBelow 38 BU and membership in U
  have hmemU_iff : ∀ x : ℕ, memBelow 38 BU x ↔ x ∈ U := by
    intro x
    by_cases hxC : x < 38
    · have hxTiff : x ∈ nsT ↔ x ∈ BT := by
        change x ∈ nsT ↔ x ∈ BT
        unfold nsT
        rw [ofBelow_mem_iff 38 BT (by decide) (by decide) (by decide) (by decide) (by norm_num)]
        exact memBelow_iff_mem_of_lt hxC
      rw [show memBelow 38 BU x ↔ x ∈ BU from memBelow_iff_mem_of_lt hxC]
      have hBUx : x ∈ BU ↔ (x ∈ nsT ∧ x ≠ hd) ∨ x = 10 := by
        dsimp [BU]
        rw [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxh, hxB⟩)
          · exact Or.inr rfl
          · exact Or.inl ⟨(hxTiff).2 hxB, hxh⟩
        · rintro (⟨hxT, hxh⟩ | rfl)
          · exact Or.inr ⟨hxh, (hxTiff).1 hxT⟩
          · exact Or.inl rfl
      rw [hBUx, hcarU]
      constructor
      · intro h; exact (by
          rcases h with ⟨hxT, _⟩ | rfl
          · exact hxT
          · exact U.mult_mem)
      · intro hxU
        exact hxU
    · have hxge : 38 ≤ x := by omega
      constructor
      · intro _; exact U.mem_of_conductor_le (by rw [hUcond]; exact hxge)
      · intro _; exact Or.inr hxge
  -- verify the finite candidate predicate for hd
  have hOK : AChildCandidateOK hd := by
    dsimp [AChildCandidateOK, BU]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 0 in BU
      have h0U : (0 : ℕ) ∈ U := U.zero_mem
      have h0mb := (hmemU_iff 0).2 h0U
      exact (memBelow_iff_mem_of_lt (by norm_num : (0:ℕ) < 38)).1 h0mb
    · decide
    · intro x hx y hy hxy
      have hxlt : x < 38 := by
        dsimp [BU] at hx
        revert hx; decide
      have hylt : y < 38 := by
        dsimp [BU] at hy
        revert hy; decide
      have hxU : x ∈ U := (hmemU_iff x).1 ((memBelow_iff_mem_of_lt hxlt).2 hx)
      have hyU : y ∈ U := (hmemU_iff y).1 ((memBelow_iff_mem_of_lt hylt).2 hy)
      have hsumU := U.add_mem hxU hyU
      have hsummb := (hmemU_iff (x + y)).2 hsumU
      exact (memBelow_iff_mem_of_lt hxy).1 hsummb
    · decide
    · intro x hx hxpos
      have hxlt : x < 38 := by
        dsimp [BU] at hx
        revert hx; decide
      have hxU : x ∈ U := (hmemU_iff x).1 ((memBelow_iff_mem_of_lt hxlt).2 hx)
      have := U.mult_le hxU hxpos
      omega
    · -- hd is a special gap of U, hence in specialBelow
      have hSG' := hSG
      -- transfer via hmemU_iff and explicit special gap conditions
      dsimp [specialBelow]
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by
        have : hd ≤ 37 := by
          have := U.le_frob hSG.1
          omega
        omega, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hdB
        have hdmb := (memBelow_iff_mem_of_lt (by
          have : hd ≤ 37 := by
            have := U.le_frob hSG.1
            omega
          omega : hd < 38)).2 hdB
        exact hSG.1 ((hmemU_iff hd).1 hdmb)
      · exact (hmemU_iff (2 * hd)).2 hSG.2.1 |> (fun h => ?_)
        -- need memBelow direction: hmemU_iff is ↔ memBelow ↔ x∈U
        exact (hmemU_iff (2 * hd)).1 (by
          have h2 := hSG.2.1
          exact h2)
      · intro s hsB hspos
        have hslt : s < 38 := by
          dsimp [BU] at hsB
          revert hsB; decide
        have hsU : s ∈ U := (hmemU_iff s).1 ((memBelow_iff_mem_of_lt hslt).2 hsB)
        have hsumU := hSG.2.2 s hsU hspos
        exact (hmemU_iff (hd + s)).2 hsumU
    · intro g hg hg37
      have hgSG := isSpecialGap_of_memBelow_iff hmemU_iff hg
      have hgF : g ≠ U.frob := by rw [hUfrob]; exact hg37
      exact hmax g hgSG hgF
  have hd19 : hd = 19 := by
    have hcheck : ∀ h ∈ ({12, 14, 16, 19, 20, 22, 29} : Finset ℕ),
        AChildCandidateOK h → h = 19 := by decide
    exact hcheck hd hdPset hOK
  -- conclude U = nsS from carrier equality
  have hBUeq : BU = BS := by
    dsimp [BU]
    rw [hd19]
    decide
  apply NS_ext_carrier
  ext x
  change x ∈ U.carrier ↔ memBelow 38 BS x
  have hx := (hmemU_iff x).symm
  -- rewrite BU to BS in hmemU_iff
  have hmemBS : memBelow 38 BU x ↔ memBelow 38 BS x := by rw [hBUeq]
  exact hx.trans hmemBS

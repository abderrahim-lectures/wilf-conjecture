import NumericalSemigroup.PrimalVector
import NumericalSemigroup.Q6CheckBridge

/-!
# Cardinality bounds for the `q = 6` LP constraints

This file proves, for the semigroup primal vector `lpX S i`:
* type-capacity bounds from the multiset fiber estimate
  `Q6Levels.card_levelFiber_le`;
* sumset-capacity bounds by injection into `Bset.sym r`;
* the band sums identifying the LP band expressions with
  `Depth5Gen.bandSurv` cardinalities.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

attribute [local irreducible] richTypes rawRich

/-! ## Elementary helpers -/

lemma capFactor_eq_choose (b c : Nat) :
    capFactor b c = Nat.choose (b + c - 1) c := by
  rw [capFactor_eq_natChoose]
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hb : b = 0
    · subst hb
      simp only [hc, ite_false, ite_true, Nat.zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    · simp [hc, hb]

lemma H1_prof_eq {S : NS} {w : Nat} (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    H1 (prof S) w = (∑ j ∈ Finset.Icc 1 (min w 4), S.p j) - 1 := by
  interval_cases w
  · simp [H1, prof]
  · have hI : Finset.Icc 1 (min 2 4) = ({1, 2} : Finset Nat) := by decide
    rw [hI]; simp [H1, prof]; try omega
  · have hI : Finset.Icc 1 (min 3 4) = ({1, 2, 3} : Finset Nat) := by decide
    rw [hI]; simp [H1, prof]; try omega
  · have hI : Finset.Icc 1 (min 4 4) = ({1, 2, 3, 4} : Finset Nat) := by decide
    rw [hI]; simp [H1, prof]; try omega
  · have hI : Finset.Icc 1 (min 5 4) = ({1, 2, 3, 4} : Finset Nat) := by decide
    rw [hI]; simp [H1, prof]; try omega
  · have hI : Finset.Icc 1 (min 6 4) = ({1, 2, 3, 4} : Finset Nat) := by decide
    rw [hI]; simp [H1, prof]; try omega

lemma Bset_card_eq {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    (Bset S).card = nOf (prof S) - 1 := by
  have hm := mult_mem_Pleft (S := S) hq
  have herase : Bset S = S.Pleft.erase S.mult := rfl
  rw [herase, Finset.card_erase_of_mem hm]
  have hp := Pleft_card_eq_profile (S := S) hq hp5
  rw [nOf_prof, hp]

lemma eq_of_repSym_eq {S : NS} {r x y : Nat} {j k : Nat}
    (hx : x ∈ gStratum S S.Pleft j r) (hy : y ∈ gStratum S S.Pleft k r)
    (heq : repSym S r x = repSym S r y) : x = y := by
  have sx := repSym_spec r x (exists_sym_of_mem_gStratum hx)
  have sy := repSym_spec r y (exists_sym_of_mem_gStratum hy)
  rw [← sx.1, ← sy.1, heq]

/-! ## Type-capacity bound -/

lemma type_cap_bound {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (t : Fin (Tnum (prof S) (cellAt i))) :
    (∑ j : Fin 7, lpX S i (t, j)) ≤
      ((RInfo (prof S) (cellAt i) t).cap : ℚ) := by
  -- reduce lpX to fiber cardinalities
  have hsum : (∑ j : Fin 7, lpX S i (t, j)) =
      ∑ j : Fin 7, ((cellFiber S i t j.val).card : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact lpX_eq_card hq hp5 hi hcell (t, j)
  rw [hsum]
  -- raw type data
  have hRTmem := get_richTypes_mem (p := prof S) (c := cellAt i) t
  have hrc := richType_info_r_cap hRTmem
  have hrg := richType_r_ge_two hRTmem
  have hmemR := (mem_richTypes_iff.mp hRTmem).1
  rw [mem_rawRich_iff] at hmemR
  rcases hmemR with ⟨hmemcv, hcapR, hSR, hn1R, hposR⟩
  have hcvsum := mem_countVectors_sum hmemcv
  have hbounds := mem_countVectors_bounds hmemcv
  -- name abbreviations
  let r : Nat := ((richTypes (prof S) (cellAt i)).get t).raw.r
  have hrinfo : (RInfo (prof S) (cellAt i) t).r = r := by
    show ((richTypes (prof S) (cellAt i)).get t).info.r = r
    exact hrc.1
  let c1 : Nat := ((richTypes (prof S) (cellAt i)).get t).raw.c1
  let c2 : Nat := ((richTypes (prof S) (cellAt i)).get t).raw.c2
  let c3 : Nat := ((richTypes (prof S) (cellAt i)).get t).raw.c3
  let c4 : Nat := ((richTypes (prof S) (cellAt i)).get t).raw.c4
  -- Tau symmetric power
  let τ : Sym Nat r := ⟨tauMs c1 c2 c3 c4, by
    rw [tauMs_card]
    exact hcvsum⟩
  -- disjoint union of fibers over j
  let U : Finset Nat := (Finset.univ : Finset (Fin 7)).biUnion (fun j => cellFiber S i t j.val)
  have hdisj : (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint
      (fun j => cellFiber S i t j.val) := by
    intro j1 _ j2 _ hjne
    change Disjoint (cellFiber S i t j1.val) (cellFiber S i t j2.val)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' := (mem_cellFiber.mp hx1).1
    have hx2' := (mem_cellFiber.mp hx2).1
    have hlev : j1.val = j2.val := by
      by_contra hne
      exact Finset.disjoint_left.mp (gStratum_disjoint_level hne) hx1' hx2'
    exact hjne (Fin.ext hlev)
  have hcardU : U.card = ∑ j : Fin 7, (cellFiber S i t j.val).card := by
    unfold U
    rw [Finset.card_biUnion hdisj]
  -- map into the level fiber
  have hmaps : Set.MapsTo (fun x : Nat => repSym S r x) ↑U
      ↑(levelFiber (Bset S) (lvlOf S) r τ) := by
    intro x hx
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, hxj⟩
    have hxmf := mem_cellFiber.mp hxj
    have hxgs : x ∈ gStratum S S.Pleft j r := by
      have h := hxmf.1
      rwa [hrinfo] at h
    have hxsym := exists_sym_of_mem_gStratum hxgs
    have hspec := repSym_spec r x hxsym
    -- membership in Bset.sym r
    have hsymm : repSym S r x ∈ (Bset S).sym r := by
      rw [Finset.mem_sym_iff]
      intro a ha
      exact hspec.2 a ha
    -- level counts match tau
    have hkey := cellFiber_key_eq hxj
    have hkey' : keyOfRich ((richTypes (prof S) (cellAt i)).get t) =
        keyOfX S r x := by
      rw [← hkey, hrinfo]
    have hcomp := keyOfX_components hkey'
    rcases hcomp with ⟨-, hc1, hc2, hc3, hc4⟩
    rw [levelFiber]
    refine Finset.mem_filter.mpr ⟨hsymm, ?_⟩
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    have hu1 : 1 ≤ u := hu'.1
    have hu4 : u ≤ 4 := hu'.2
    interval_cases u
    · show Multiset.count 1 (Multiset.map (lvlOf S) (repSym S r x)) =
        Multiset.count 1 (τ : Multiset Nat)
      have hcount : Multiset.count 1 (Multiset.map (lvlOf S) (repSym S r x)) = c1 := by
        change (levelCounts S (repSym S r x)).1 = c1
        rw [← hc1]
      rw [hcount]
      change c1 = Multiset.count 1 (tauMs c1 c2 c3 c4)
      rw [count_tauMs_one]
    · show Multiset.count 2 (Multiset.map (lvlOf S) (repSym S r x)) =
        Multiset.count 2 (τ : Multiset Nat)
      have hcount : Multiset.count 2 (Multiset.map (lvlOf S) (repSym S r x)) = c2 := by
        change (levelCounts S (repSym S r x)).2.1 = c2
        rw [← hc2]
      rw [hcount]
      change c2 = Multiset.count 2 (tauMs c1 c2 c3 c4)
      rw [count_tauMs_two]
    · show Multiset.count 3 (Multiset.map (lvlOf S) (repSym S r x)) =
        Multiset.count 3 (τ : Multiset Nat)
      have hcount : Multiset.count 3 (Multiset.map (lvlOf S) (repSym S r x)) = c3 := by
        change (levelCounts S (repSym S r x)).2.2.1 = c3
        rw [← hc3]
      rw [hcount]
      change c3 = Multiset.count 3 (tauMs c1 c2 c3 c4)
      rw [count_tauMs_three]
    · show Multiset.count 4 (Multiset.map (lvlOf S) (repSym S r x)) =
        Multiset.count 4 (τ : Multiset Nat)
      have hcount : Multiset.count 4 (Multiset.map (lvlOf S) (repSym S r x)) = c4 := by
        change (levelCounts S (repSym S r x)).2.2.2 = c4
        rw [← hc4]
      rw [hcount]
      change c4 = Multiset.count 4 (tauMs c1 c2 c3 c4)
      rw [count_tauMs_four]
  have hinj : Set.InjOn (fun x : Nat => repSym S r x) ↑U := by
    intro x hx y hy heq
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨jx, hxjx⟩
    rcases hy with ⟨jy, hxjy⟩
    have h1 := (mem_cellFiber.mp hxjx).1
    have h2 := (mem_cellFiber.mp hxjy).1
    rw [hrinfo] at h1 h2
    exact eq_of_repSym_eq h1 h2 heq
  have hcard_le : U.card ≤ (levelFiber (Bset S) (lvlOf S) r τ).card :=
    Finset.card_le_card_of_injOn (fun x : Nat => repSym S r x) hmaps hinj
  -- capacity estimate from Q6Levels
  have hBlev : ∀ b ∈ Bset S, lvlOf S b ∈ Finset.Icc 1 4 :=
    fun b hb => Bset_lvl_mem_Icc14 hq hp5 hb
  have hfiber_le := card_levelFiber_le (Bset S) (lvlOf S) hBlev r τ
  -- identify the product with `cvCap` and `info.cap`
  have hcap_info : (RInfo (prof S) (cellAt i) t).cap =
      cvCap (prof S) c1 c2 c3 c4 := by
    show ((richTypes (prof S) (cellAt i)).get t).info.cap = _
    rw [hrc.2, hcapR]
  have hcapList : ((RInfo (prof S) (cellAt i) t).cap : ℚ) =
      ((cvCap (prof S) c1 c2 c3 c4 : Nat) : ℚ) := by rw [hcap_info]
  rw [hcapList]
  -- convert the ℚ inequality to Nat inequality through the card bound
  have hNat : (∑ j : Fin 7, (cellFiber S i t j.val).card) ≤ cvCap (prof S) c1 c2 c3 c4 := by
    have hcard_eq_Q : ((∑ j : Fin 7, (cellFiber S i t j.val).card : Nat) : ℚ) ≤
        ((cvCap (prof S) c1 c2 c3 c4 : Nat) : ℚ) := by
      have h1 : ((∑ j : Fin 7, (cellFiber S i t j.val).card : Nat) : ℚ) =
          ((U.card : Nat) : ℚ) := by rw [hcardU]
      rw [h1]
      have hle' : U.card ≤ (levelFiber (Bset S) (lvlOf S) r τ).card := hcard_le
      have hle'' : (levelFiber (Bset S) (lvlOf S) r τ).card ≤ cvCap (prof S) c1 c2 c3 c4 := by
        refine hfiber_le.trans_eq ?_
        have ht1 : Multiset.count 1 (τ : Multiset Nat) = c1 := count_tauMs_one _ _ _ _
        have ht2 : Multiset.count 2 (τ : Multiset Nat) = c2 := count_tauMs_two _ _ _ _
        have ht3 : Multiset.count 3 (τ : Multiset Nat) = c3 := count_tauMs_three _ _ _ _
        have ht4 : Multiset.count 4 (τ : Multiset Nat) = c4 := count_tauMs_four _ _ _ _
        have hB1 : ((Bset S).filter (fun b => lvlOf S b = 1)).card = bCount (prof S) 1 := by
          rw [bCount_prof_eq_card hq (by norm_num) (by norm_num)]
          rfl
        have hB2 : ((Bset S).filter (fun b => lvlOf S b = 2)).card = bCount (prof S) 2 := by
          rw [bCount_prof_eq_card hq (by norm_num) (by norm_num)]
          rfl
        have hB3 : ((Bset S).filter (fun b => lvlOf S b = 3)).card = bCount (prof S) 3 := by
          rw [bCount_prof_eq_card hq (by norm_num) (by norm_num)]
          rfl
        have hB4 : ((Bset S).filter (fun b => lvlOf S b = 4)).card = bCount (prof S) 4 := by
          rw [bCount_prof_eq_card hq (by norm_num) (by norm_num)]
          rfl
        rw [ht1, ht2, ht3, ht4, hB1, hB2, hB3, hB4]
        unfold cvCap
        rw [capFactor_eq_choose, capFactor_eq_choose, capFactor_eq_choose, capFactor_eq_choose]
        ring
      exact_mod_cast (hle'.trans hle'')
    exact_mod_cast hcard_eq_Q
  -- finish in ℚ
  rw [show (∑ j : Fin 7, ((cellFiber S i t j.val).card : ℚ)) =
      ((∑ j : Fin 7, (cellFiber S i t j.val).card : Nat) : ℚ) by push_cast; rfl]
  exact_mod_cast hNat

lemma nOf_prof_pos {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    1 ≤ nOf (prof S) := by
  have hm := mult_mem_Pleft (S := S) hq
  have hcardpos : 0 < S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hm⟩
  have hp := Pleft_card_eq_profile (S := S) hq hp5
  rw [hp] at hcardpos
  rw [nOf_prof]
  omega

/-! ## Sumset-capacity bound -/

lemma sumset_cap_bound {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (r0 : Fin 5) :
    (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r0.val + 2
        then lpX S i (t, j) else 0)
      ≤ (Nat.choose (nOf (prof S) + (r0.val + 2) - 2) (r0.val + 2) : ℚ) := by
  let r : Nat := r0.val + 2
  have hr2 : 2 ≤ r := by omega
  have hr6 : r ≤ 6 := by omega
  -- rewrite the left sum as a sum of fiber cardinalities over an index set
  let Idx : Finset (Fin (Tnum (prof S) (cellAt i)) × Fin 7) :=
    Finset.univ.filter (fun col => (RInfo (prof S) (cellAt i) col.1).r = r)
  have hL : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r0.val + 2
        then lpX S i (t, j) else 0)
      = ∑ col ∈ Idx, ((cellFiber S i col.1 col.2.val).card : ℚ) := by
    have h1 : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
          if (RInfo (prof S) (cellAt i) t).r = r0.val + 2
          then lpX S i (t, j) else 0)
        = ∑ col : Fin (Tnum (prof S) (cellAt i)) × Fin 7,
            if (RInfo (prof S) (cellAt i) col.1).r = r then lpX S i col else 0 := by
      rw [Fintype.sum_prod_type]
    rw [h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro col hcol
    split_ifs with hp
    · exact lpX_eq_card hq hp5 hi hcell col
    · simp
  rw [hL]
  -- disjoint union of the fibers over Idx
  let U : Finset Nat := Idx.biUnion (fun col => cellFiber S i col.1 col.2.val)
  have hdisj : (↑Idx : Set (Fin (Tnum (prof S) (cellAt i)) × Fin 7)).PairwiseDisjoint
      (fun col => cellFiber S i col.1 col.2.val) := by
    intro c1 hc1 c2 hc2 hne
    change Disjoint (cellFiber S i c1.1 c1.2.val) (cellFiber S i c2.1 c2.2.val)
    by_cases ht : c1.1 = c2.1
    · have hjne : c1.2 ≠ c2.2 := by
        intro hj
        apply hne
        cases c1; cases c2
        simp_all
      have hje : c1.2.val ≠ c2.2.val := fun h => hjne (Fin.ext h)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_cellFiber.mp hx1).1
      have h2 := (mem_cellFiber.mp hx2).1
      rw [ht] at h1
      exact Finset.disjoint_left.mp (gStratum_disjoint_level hje) h1 h2
    · by_cases hj : c1.2.val = c2.2.val
      · have hdisj := cellFiber_disjoint (S := S) (i := i) (j := c1.2.val) ht
        simpa [hj] using hdisj
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hcond1 : (RInfo (prof S) (cellAt i) c1.1).r = r :=
          (Finset.mem_filter.mp hc1).2
        have hcond2 : (RInfo (prof S) (cellAt i) c2.1).r = r :=
          (Finset.mem_filter.mp hc2).2
        have h1 := (mem_cellFiber.mp hx1).1
        have h2 := (mem_cellFiber.mp hx2).1
        rw [hcond1] at h1
        rw [hcond2] at h2
        exact Finset.disjoint_left.mp (gStratum_disjoint_level (by omega : c1.2.val ≠ c2.2.val)) h1 h2
  have hcardU : U.card = ∑ col ∈ Idx, (cellFiber S i col.1 col.2.val).card := by
    unfold U
    rw [Finset.card_biUnion hdisj]
  -- inject into Bset.sym r
  have hmaps : Set.MapsTo (fun x : Nat => repSym S r x) ↑U
      ↑((Bset S).sym r) := by
    intro x hx
    simp only [U, Finset.mem_coe, Finset.mem_biUnion] at hx
    rcases hx with ⟨col, hcolIdx, hxcol⟩
    have hcond : (RInfo (prof S) (cellAt i) col.1).r = r :=
      (Finset.mem_filter.mp hcolIdx).2
    have hxgs : x ∈ gStratum S S.Pleft col.2.val r := by
      have h := (mem_cellFiber.mp hxcol).1
      rwa [hcond] at h
    have hspec := repSym_spec r x (exists_sym_of_mem_gStratum hxgs)
    rw [Finset.mem_coe, Finset.mem_sym_iff]
    intro a ha
    exact hspec.2 a ha
  have hinj : Set.InjOn (fun x : Nat => repSym S r x) ↑U := by
    intro x hx y hy heq
    simp only [U, Finset.mem_coe, Finset.mem_biUnion] at hx hy
    rcases hx with ⟨cx, hcx, hxcx⟩
    rcases hy with ⟨cy, hcy, hxcy⟩
    have hcxr : (RInfo (prof S) (cellAt i) cx.1).r = r :=
      (Finset.mem_filter.mp hcx).2
    have hcyr : (RInfo (prof S) (cellAt i) cy.1).r = r :=
      (Finset.mem_filter.mp hcy).2
    have h1 := (mem_cellFiber.mp hxcx).1
    have h2 := (mem_cellFiber.mp hxcy).1
    rw [hcxr] at h1
    rw [hcyr] at h2
    exact eq_of_repSym_eq h1 h2 heq
  have hcard_le : U.card ≤ ((Bset S).sym r).card :=
    Finset.card_le_card_of_injOn (fun x : Nat => repSym S r x) hmaps hinj
  have hsymcard : ((Bset S).sym r).card = Nat.choose (nOf (prof S) + r - 2) r := by
    rw [Depth5Bands.card_sym]
    have hbc := Bset_card_eq (S := S) hq hp5
    have hn := nOf_prof_pos (S := S) hq hp5
    have hidx : (Bset S).card + r - 1 = nOf (prof S) + r - 2 := by
      rw [hbc]; omega
    rw [hidx]
  -- assemble in ℕ then cast
  have hNat : (∑ col ∈ Idx, (cellFiber S i col.1 col.2.val).card) ≤
      Nat.choose (nOf (prof S) + r - 2) r := by
    rw [← hcardU, ← hsymcard]
    exact hcard_le
  have hQ : ((∑ col ∈ Idx, (cellFiber S i col.1 col.2.val).card : Nat) : ℚ) ≤
      (Nat.choose (nOf (prof S) + r - 2) r : ℚ) := by
    exact_mod_cast hNat
  rw [show (∑ col ∈ Idx, ((cellFiber S i col.1 col.2.val).card : ℚ)) =
      ((∑ col ∈ Idx, (cellFiber S i col.1 col.2.val).card : Nat) : ℚ) by
    push_cast; rfl]
  simpa [r] using hQ

/-! ## Band sums -/

lemma band_sum_eq {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i w r : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r ∧
            j.val ≤ min 6 (r + w - 1)
        then lpX S i (t, j) else 0)
      = ((Depth5Gen.bandSurv S S.Pleft w r).card : ℚ) := by
  let Idx : Finset (Fin (Tnum (prof S) (cellAt i)) × Fin 7) :=
    Finset.univ.filter (fun col =>
      (RInfo (prof S) (cellAt i) col.1).r = r ∧
        col.2.val ≤ min 6 (r + w - 1))
  have hL : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r ∧
            j.val ≤ min 6 (r + w - 1)
        then lpX S i (t, j) else 0)
      = ∑ col ∈ Idx, ((cellFiber S i col.1 col.2.val).card : ℚ) := by
    have h1 : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
          if (RInfo (prof S) (cellAt i) t).r = r ∧
              j.val ≤ min 6 (r + w - 1)
          then lpX S i (t, j) else 0)
        = ∑ col : Fin (Tnum (prof S) (cellAt i)) × Fin 7,
            if (RInfo (prof S) (cellAt i) col.1).r = r ∧
                col.2.val ≤ min 6 (r + w - 1)
            then lpX S i col else 0 := by
      rw [Fintype.sum_prod_type]
    rw [h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro col hcol
    split_ifs with hp
    · exact lpX_eq_card hq hp5 hi hcell col
    · simp
  rw [hL]
  let U : Finset Nat := Idx.biUnion (fun col => cellFiber S i col.1 col.2.val)
  have hdisj : (↑Idx : Set (Fin (Tnum (prof S) (cellAt i)) × Fin 7)).PairwiseDisjoint
      (fun col => cellFiber S i col.1 col.2.val) := by
    intro c1 hc1 c2 hc2 hne
    change Disjoint (cellFiber S i c1.1 c1.2.val) (cellFiber S i c2.1 c2.2.val)
    by_cases ht : c1.1 = c2.1
    · have hjne : c1.2 ≠ c2.2 := by
        intro hj
        apply hne
        cases c1; cases c2
        simp_all
      have hje : c1.2.val ≠ c2.2.val := fun h => hjne (Fin.ext h)
      have hc1r : (RInfo (prof S) (cellAt i) c1.1).r = r :=
        (Finset.mem_filter.mp hc1).2.1
      have hc2r : (RInfo (prof S) (cellAt i) c2.1).r = r :=
        (Finset.mem_filter.mp hc2).2.1
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_cellFiber.mp hx1).1
      have h2 := (mem_cellFiber.mp hx2).1
      rw [ht] at h1
      rw [hc2r] at h1
      rw [hc2r] at h2
      exact Finset.disjoint_left.mp (gStratum_disjoint_level hje) h1 h2
    · by_cases hj : c1.2.val = c2.2.val
      · have hdisj := cellFiber_disjoint (S := S) (i := i) (j := c1.2.val) ht
        simpa [hj] using hdisj
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hc1r : (RInfo (prof S) (cellAt i) c1.1).r = r :=
          (Finset.mem_filter.mp hc1).2.1
        have hc2r : (RInfo (prof S) (cellAt i) c2.1).r = r :=
          (Finset.mem_filter.mp hc2).2.1
        have h1 := (mem_cellFiber.mp hx1).1
        have h2 := (mem_cellFiber.mp hx2).1
        rw [hc1r] at h1
        rw [hc2r] at h2
        exact Finset.disjoint_left.mp (gStratum_disjoint_level (by omega : c1.2.val ≠ c2.2.val)) h1 h2
  have hcardU : U.card = ∑ col ∈ Idx, (cellFiber S i col.1 col.2.val).card := by
    unfold U
    rw [Finset.card_biUnion hdisj]
  -- identify U with bandSurv
  have hband_eq : U = Depth5Gen.bandSurv S S.Pleft w r := by
    rw [Q6.bandSurv_eq_biUnion_gStratum (S := S) hq (by omega : 1 ≤ r) hw1]
    ext x
    constructor
    · intro hx
      simp only [U, Finset.mem_biUnion] at hx
      rcases hx with ⟨col, hcolIdx, hxcol⟩
      have hcol := Finset.mem_filter.mp hcolIdx
      have hcond := hcol.2
      have hxgs : x ∈ gStratum S S.Pleft col.2.val r := by
        have h := (mem_cellFiber.mp hxcol).1
        rwa [hcond.1] at h
      have hrle : r ≤ col.2.val := stratum_r_le_level hxgs
      rw [Finset.mem_biUnion]
      exact ⟨col.2.val, Finset.mem_Icc.mpr ⟨hrle, hcond.2⟩, hxgs⟩
    · intro hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨j, hj, hxgj⟩
      have hj' := Finset.mem_Icc.mp hj
      have hj2 : 2 ≤ j := le_trans hr2 hj'.1
      have hj6 : j ≤ 6 := le_trans hj'.2 (min_le_left 6 _)
      obtain ⟨t, htr, hxt⟩ :=
        mem_cellFiber_of_mem_gStratum hq hp5 hi hj2 hj6 hr2 hr6 hxgj hcell
      let jf : Fin 7 := ⟨j, by omega⟩
      have hcol : (t, jf) ∈ Idx := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨htr, by simpa [jf] using hj'.2⟩
      exact Finset.mem_biUnion.mpr ⟨(t, jf), hcol, by simpa [jf] using hxt⟩
  have hcardQ : (∑ col ∈ Idx, ((cellFiber S i col.1 col.2.val).card : ℚ)) =
      ((Depth5Gen.bandSurv S S.Pleft w r).card : ℚ) := by
    rw [← hband_eq]
    have hcast : (∑ col ∈ Idx, ((cellFiber S i col.1 col.2.val).card : ℚ)) =
        ((∑ col ∈ Idx, (cellFiber S i col.1 col.2.val).card : Nat) : ℚ) := by
      push_cast; rfl
    rw [hcast, hcardU]
  exact hcardQ

end
end Q6LP

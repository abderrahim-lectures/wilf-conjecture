import NumericalSemigroup.M4LeafMargin

/-!
# `checkLeaf = true` implies semantic `LeafValid`

Assembles the four `LeafValid` obligations from the checker data:
dual nonpositivity, `x`-column feasibility, `z`-column feasibility at unfixed
supports, and the strict margin lower bound.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section
open GeneralProfilesQ7Small

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkLeaf_leafValid
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (fixed : List (Nat × Nat)) (hvals : FixedSpec fixed)
    (M : Nat) (hM : M = Mbig (nOf [p1,p2,p3,p4,p5]))
    (lf : GeneralProfilesQ7Small.Leaf)
    (hleaf : GeneralProfilesQ7Small.checkLeaf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.cellAt ic)
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
      M fixed lf = true) :
    LeafValid [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))
      (fixedOf (p := [p1,p2,p3,p4,p5])
        (c := toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed)
      (leafY p1 p2 p3 p4 p5 ic
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
        lf) := by
  classical
  let P : List Nat := [p1,p2,p3,p4,p5]
  let cc : GeneralProfilesQ7Small.Cell := GeneralProfilesQ7Small.cellAt ic
  let c : Cell := toModelCell cc
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strataCheck : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  let f : Fixed P c := fixedOf (p := P) (c := c) fixed
  let y : RowC P c → ℚ := leafY p1 p2 p3 p4 p5 ic pairsCheck lf
  have hprops := checkLeaf_props p1 p2 p3 p4 p5 cc types pairsCheck strataCheck M fixed lf hleaf
  rcases hprops with
    ⟨hL, hlenT, hlenR, hlenH, hvH, hlenBeta, hlenZ, hvalidPairW, hTypes, hLeafZ, hmargin⟩
  have hLq : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
  have hnod : pairsCheck.Nodup := pairsOf_nodup types
  -- unfold LeafValid at the explicit terms
  change LeafValid P c f y
  unfold LeafValid
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- nonpositive dual weights
    intro row
    exact leafY_nonpos p1 p2 p3 p4 p5 ic pairsCheck lf hL row
  · -- x-columns
    intro x
    exact leaf_x_dual p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5 ic hic24 lf x
      hL hlenH hvH (by simpa [pairsCheck, types, cc] using hlenBeta)
      (by simpa [strataCheck, pairsCheck, types, cc] using hvalidPairW)
      (by simpa [strataCheck, pairsCheck, types, cc] using hTypes)
  · -- z-columns at unfixed supports
    intro k hfk
    have hfix : GeneralProfilesQ7Small.isFixed fixed k.val = false :=
      (fixedOf_eq_none_iff (p := P) (c := c) (fixed := fixed)).mp hfk
    have hklt : k.val < pairsCheck.length := by
      have := k.isLt
      change k.val < (pairsOf P c).length at this
      rw [show pairsCheck = pairsOf P c from pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
      exact this
    -- checker z inequality at index k
    have hZspec := checkLeafZ_spec (nOf5 p1 p2 p3 p4 p5) M strataCheck fixed lf.pairW 0
      pairsCheck lf.betaW lf.zW hLeafZ
    have hineq := hZspec.2.2 k.val hklt
    have h0k : (0 : Nat) + k.val = k.val := Nat.zero_add k.val
    rw [h0k, hfix] at hineq
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hineq
    -- pair alignment
    have hpat : pairAt P c k = pairsCheck[k.val]'hklt := by
      have h1' := pairAt_eq_pairs_get p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 k
      rw [h1', List.get_eq_getElem]
    set r : Nat := (pairsCheck[k.val]'hklt).1
    have hr2 : 2 ≤ r := by
      have hmem : (r, (pairsCheck[k.val]'hklt).2) ∈ pairsCheck := List.get_mem _ _
      rcases mem_pairsOf hmem with ⟨i, hi, kk, hkk, hx⟩
      have : r = i + 2 := by simpa using congrArg Prod.fst hx
      omega
    have hr14 : r ≤ 14 := by
      have hmem : (r, (pairsCheck[k.val]'hklt).2) ∈ pairsCheck := List.get_mem _ _
      rcases mem_pairsOf hmem with ⟨i, hi, kk, hkk, hx⟩
      have : r = i + 2 := by simpa using congrArg Prod.fst hx
      omega
    have hbinc : GeneralProfilesQ7Small.binom (nOf5 p1 p2 p3 p4 p5 + r - 2) r =
        Nat.choose (nOf P + r - 2) r := by
      have h := binom_Br_align p1 p2 p3 p4 p5 hn3 hn5 r hr2 hr14
      have hn : nOf [p1,p2,p3,p4,p5] = GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 := by
        rw [nOf_cons5]; rfl
      simpa [P, hn] using h
    rw [hbinc] at hineq
    -- rewrite M to model Mbig
    have hMq : M = Mbig (nOf P) := by simpa [P] using hM
    rw [hMq] at hineq
    -- cast the Nat inequality to Q
    have hQ : ((Nat.choose (nOf P + r - 2) r : Nat) : ℚ) *
        ((lf.betaW.getD k.val 0 : Nat) : ℚ) ≤
        ((lf.zW.getD k.val 0 : Nat) : ℚ) +
          ((Mbig (nOf P) : Nat) : ℚ) *
            ((pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ) := by
      exact_mod_cast hineq
    have hBr : Nat.choose (nOf P + r - 2) r = Br P r := rfl
    rw [hBr] at hQ
    have hQ2 : ((lf.betaW.getD k.val 0 : Nat) : ℚ) * ((Br P r : Nat) : ℚ) ≤
        ((lf.zW.getD k.val 0 : Nat) : ℚ) +
          ((Mbig (nOf P) : Nat) : ℚ) *
            ((pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ) := by
      rw [mul_comm]; exact hQ
    -- z-column row sum
    have hsum := sum_rowC_leafY_coef_z p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 lf k
      hL (by simpa [pairsCheck, types, cc] using hlenBeta)
      (by simpa [strataCheck, pairsCheck, types, cc] using hvalidPairW)
    have hbeta := betaAt_pairAt_eq_getD p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 lf k
      hnod hlenBeta
    have hsum' : (∑ row : RowC P c, y row * coefC P c row (Sum.inr k)) =
        (((lf.betaW.getD k.val 0 : Nat) : ℚ) * ((Br P (pairAt P c k).1 : Nat) : ℚ) -
          ((lf.zW.getD k.val 0 : Nat) : ℚ) -
          ((Mbig (nOf P) : Nat) : ℚ) *
            ((pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) / (lf.L : ℚ) := by
      have h := hsum
      rw [hbeta] at h
      simpa [y, P, c, cc, pairsCheck, types, strataCheck] using h
    rw [hsum', hpat]
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith
    · exact le_of_lt hLq
  · -- strict margin
    exact checkLeaf_margin p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5 hn3 hn5 ic hic24
      fixed hvals M hM lf hleaf

end

end Q7Small
end GeneralProfilesD7

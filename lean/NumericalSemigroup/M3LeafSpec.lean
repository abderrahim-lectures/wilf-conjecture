import NumericalSemigroup.M3TreeAlign

/-!
# Specification lemmas for the checker's leaf predicates
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma checkLeafLevels_spec (p1 p2 p3 p4 p5 n : Nat)
    (c : GeneralProfilesQ7Small.Cell) (L : Nat)
    (strata : List GeneralProfilesQ7Small.Stratum) (pairs : List (Nat × Nat))
    (lf : GeneralProfilesQ7Small.Leaf) (r : Nat) (tw rw : Nat) :
    ∀ (j len : Nat),
      GeneralProfilesQ7Small.checkLeafLevels p1 p2 p3 p4 p5 n c L
          strata pairs lf r tw rw j len = true →
      ∀ k < len,
        GeneralProfilesQ7Small.checkLeafVar p1 p2 p3 p4 p5 n c L
          strata pairs lf r tw rw (j + k) = true := by
  intro j len
  induction len generalizing j with
  | zero => intro h k hk; simp at hk
  | succ len ih =>
      intro h k hk
      simp only [GeneralProfilesQ7Small.checkLeafLevels, Bool.and_eq_true] at h
      rcases h with ⟨hhead, htail⟩
      cases k with
      | zero => simpa using hhead
      | succ k =>
          have hk' : k < len := by simpa using hk
          have hstep := ih (j + 1) htail k hk'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

lemma checkLeafTypes_spec (p1 p2 p3 p4 p5 n : Nat)
    (c : GeneralProfilesQ7Small.Cell) (L : Nat)
    (strata : List GeneralProfilesQ7Small.Stratum) (pairs : List (Nat × Nat))
    (lf : GeneralProfilesQ7Small.Leaf) :
    ∀ (types : List GeneralProfilesQ7Small.TypeInfo) (typeW : List Nat),
      GeneralProfilesQ7Small.checkLeafTypes p1 p2 p3 p4 p5 n c L
          strata pairs lf types typeW = true →
      typeW.length = types.length ∧
        ∀ (k : Nat) (hk : k < types.length),
          let t := types[k]'(hk)
          GeneralProfilesQ7Small.checkLeafLevels p1 p2 p3 p4 p5 n c L
            strata pairs lf t.r (typeW.getD k 0)
            (lf.rsumW.getD (t.r - 2) 0)
            t.lo (t.hi + 1 - t.lo) = true := by
  intro types
  induction types with
  | nil =>
      intro typeW h
      cases typeW with
      | nil => exact ⟨rfl, by intro k hk; simp at hk⟩
      | cons w ws => simp [GeneralProfilesQ7Small.checkLeafTypes] at h
  | cons t ts ih =>
      intro typeW h
      cases typeW with
      | nil => simp [GeneralProfilesQ7Small.checkLeafTypes] at h
      | cons w ws =>
          simp only [GeneralProfilesQ7Small.checkLeafTypes, Bool.and_eq_true] at h
          rcases h with ⟨hhead, htail⟩
          have ihspec := ih ws htail
          refine ⟨by simp [ihspec.1], ?_⟩
          intro k hk
          cases k with
          | zero =>
              dsimp only
              simpa using hhead
          | succ k =>
              have hk' : k < ts.length := by simpa using hk
              have hget : (t :: ts)[k + 1]'(hk) = ts[k]'(hk') := by
                simp
              rw [hget]
              have hspec := ihspec.2 k hk'
              simpa using hspec

lemma checkLeafVar_ineq (p1 p2 p3 p4 p5 n : Nat)
    (c : GeneralProfilesQ7Small.Cell) (L : Nat)
    (strata : List GeneralProfilesQ7Small.Stratum) (pairs : List (Nat × Nat))
    (lf : GeneralProfilesQ7Small.Leaf) (r tw rw j : Nat)
    (h : GeneralProfilesQ7Small.checkLeafVar p1 p2 p3 p4 p5 n c L
      strata pairs lf r tw rw j = true) :
    c.ld * (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r j
        (lf.hW.getD (r - 1) []) + 7 * L) ≤
      c.ld * (GeneralProfilesQ7Small.hPosSum r j (lf.hW.getD (r - 2) []) +
          tw + rw +
          GeneralProfilesQ7Small.betaAt r j pairs lf.betaW +
          GeneralProfilesQ7Small.pairXSum strata lf.pairW r j +
          L * n * (7 - j)) + L * c.ln := by
  unfold GeneralProfilesQ7Small.checkLeafVar at h
  dsimp only at h
  exact of_decide_eq_true h

lemma checkLeafZ_spec (n Mbig : Nat) (strata : List GeneralProfilesQ7Small.Stratum)
    (fixed : List (Nat × Nat))
    (pairW : List (Nat × Nat × Nat)) :
    ∀ (k : Nat) (ps : List (Nat × Nat)) (bs zs : List Nat),
      GeneralProfilesQ7Small.checkLeafZ n Mbig strata fixed pairW k ps bs zs = true →
      bs.length = ps.length ∧ zs.length = ps.length ∧
        ∀ (d : Nat) (hd : d < ps.length),
          (if GeneralProfilesQ7Small.isFixed fixed (k + d) then true
           else decide (GeneralProfilesQ7Small.binom (n + (ps[d]'(hd)).1 - 2)
                (ps[d]'(hd)).1 * bs.getD d 0 ≤
              zs.getD d 0 + Mbig * GeneralProfilesQ7Small.pairOccSum strata pairW (k + d))) = true := by
  intro k ps
  induction ps generalizing k with
  | nil =>
      intro bs zs h
      cases bs with
      | nil => cases zs with
        | nil => simp [GeneralProfilesQ7Small.checkLeafZ]
        | cons z zs => simp [GeneralProfilesQ7Small.checkLeafZ] at h
      | cons b bs => simp [GeneralProfilesQ7Small.checkLeafZ] at h
  | cons p ps' ih =>
      intro bs zs h
      cases bs with
      | nil => simp [GeneralProfilesQ7Small.checkLeafZ] at h
      | cons b bs' =>
          cases zs with
          | nil => simp [GeneralProfilesQ7Small.checkLeafZ] at h
          | cons z zs' =>
              simp only [GeneralProfilesQ7Small.checkLeafZ, Bool.and_eq_true] at h
              rcases h with ⟨hhead, htail⟩
              have ihspec := ih (k + 1) bs' zs' htail
              refine ⟨by simp [ihspec.1], by simp [ihspec.2.1], ?_⟩
              intro d hd
              cases d with
              | zero =>
                  simpa using hhead
              | succ d =>
                  have hd' : d < ps'.length := by simpa using hd
                  have hget : (p :: ps')[d + 1]'(hd) = ps'[d]'(hd') := by simp
                  have hres := ihspec.2.2 d hd'
                  have hadd : k + (d + 1) = (k + 1) + d := by omega
                  rw [hget, hadd]
                  exact hres

lemma checkLeaf_props (p1 p2 p3 p4 p5 : Nat)
    (c : GeneralProfilesQ7Small.Cell)
    (types : List GeneralProfilesQ7Small.TypeInfo)
    (pairs : List (Nat × Nat)) (strata : List GeneralProfilesQ7Small.Stratum)
    (Mbig : Nat) (fixed : List (Nat × Nat))
    (lf : GeneralProfilesQ7Small.Leaf)
    (h : GeneralProfilesQ7Small.checkLeaf p1 p2 p3 p4 p5 c types pairs strata Mbig fixed lf = true) :
    0 < lf.L ∧ lf.typeW.length = types.length ∧ lf.rsumW.length = 6 ∧
      lf.hW.length = 6 ∧ validHList lf.hW = true ∧
      lf.betaW.length = pairs.length ∧ lf.zW.length = pairs.length ∧
      validPairW strata.length lf.pairW = true ∧
      GeneralProfilesQ7Small.checkLeafTypes p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) c lf.L strata pairs lf types lf.typeW = true ∧
      GeneralProfilesQ7Small.checkLeafZ (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) Mbig
        strata fixed lf.pairW 0 pairs lf.betaW lf.zW = true ∧
      GeneralProfilesQ7Small.marginOK p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) c lf.L
        (GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf
            (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) +
          GeneralProfilesQ7Small.betaZObj (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
            fixed 0 pairs lf.betaW lf.zW +
          GeneralProfilesQ7Small.pairObjAux (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
            Mbig strata fixed lf.pairW) = true := by
  unfold GeneralProfilesQ7Small.checkLeaf at h
  repeat (rw [Bool.and_eq_true] at h)
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hlenT⟩, hlenR⟩, hlenH⟩, hvH⟩, hlenBeta⟩, hlenZ⟩, hvPair⟩, hTypes⟩, hLeafZ⟩, hmargin⟩
  have hL' : 0 < lf.L := by
    simp only [decide_eq_true_eq, Nat.blt_eq] at hL
    exact hL
  exact ⟨hL', beq_iff_eq.mp hlenT, beq_iff_eq.mp hlenR, beq_iff_eq.mp hlenH,
    hvH, beq_iff_eq.mp hlenBeta, beq_iff_eq.mp hlenZ, hvPair, hTypes, hLeafZ, hmargin⟩

end

end Q7Small
end GeneralProfilesD7

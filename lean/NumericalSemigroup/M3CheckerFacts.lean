import NumericalSemigroup.M3BridgeHelpers

/-!
# Extraction facts from the checker predicates
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma checkTypes_spec (p1 p2 p3 p4 p5 n : Nat)
    (c : GeneralProfilesQ7Small.Cell) (L : Nat)
    (rsumW : List Nat) (hW : List (List (Nat × Nat))) :
    ∀ (types : List GeneralProfilesQ7Small.TypeInfo) (typeW : List Nat),
      GeneralProfilesQ7Small.checkTypes p1 p2 p3 p4 p5 n c L rsumW hW types typeW = true →
      typeW.length = types.length ∧
        ∀ (k : Nat) (hk : k < types.length),
          GeneralProfilesQ7Small.checkTypeBlock p1 p2 p3 p4 p5 n c L rsumW hW
            (types.get ⟨k, hk⟩) (typeW.getD k 0) = true := by
  intro types
  induction types with
  | nil =>
      intro typeW h
      cases typeW with
      | nil => exact ⟨rfl, by intro k hk; simp at hk⟩
      | cons w ws => simp [GeneralProfilesQ7Small.checkTypes] at h
  | cons t ts ih =>
      intro typeW h
      cases typeW with
      | nil => simp [GeneralProfilesQ7Small.checkTypes] at h
      | cons w ws =>
          simp only [GeneralProfilesQ7Small.checkTypes, Bool.and_eq_true] at h
          rcases h with ⟨hhead, htail⟩
          have ihspec := ih ws htail
          refine ⟨by simp [ihspec.1], ?_⟩
          intro k hk
          cases k with
          | zero =>
              simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getD_cons_zero]
              exact hhead
          | succ k =>
              have hk' : k < ts.length := by simpa using hk
              have hget : (t :: ts).get ⟨k + 1, hk⟩ = ts.get ⟨k, hk'⟩ := by
                simp
              rw [hget]
              have hspec := ihspec.2 k hk'
              simpa using hspec

lemma checkLevels_spec (p1 p2 p3 p4 p5 n : Nat)
    (c : GeneralProfilesQ7Small.Cell) (L : Nat)
    (r : Nat) (base : Nat)
    (posGrp negGrp : List (Nat × Nat)) :
    ∀ (len j : Nat),
      GeneralProfilesQ7Small.checkLevels p1 p2 p3 p4 p5 n c L r base posGrp negGrp j len = true →
      ∀ k < len,
        c.ld * (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r (j + k) negGrp + 7 * L) ≤
          c.ld * (GeneralProfilesQ7Small.hPosSum r (j + k) posGrp + base +
              L * n * (7 - (j + k))) + L * c.ln := by
  intro len
  induction len with
  | zero =>
      intro j h k hk
      simp at hk
  | succ len ih =>
      intro j h k hk
      simp only [GeneralProfilesQ7Small.checkLevels, Bool.and_eq_true] at h
      rcases h with ⟨hhead, htail⟩
      cases k with
      | zero =>
          have hle : c.ld * (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r j negGrp + 7 * L) ≤
              c.ld * (GeneralProfilesQ7Small.hPosSum r j posGrp + base +
                L * n * (7 - j)) + L * c.ln := by
            simpa using of_decide_eq_true hhead
          simpa using hle
      | succ k =>
          have hk' : k < len := by simpa using hk
          have hstep := ih (j + 1) htail k hk'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

lemma checkLP_props (p1 p2 p3 p4 p5 : Nat)
    (c : GeneralProfilesQ7Small.Cell)
    (types : List GeneralProfilesQ7Small.TypeInfo)
    (L : Nat) (typeW rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (h : GeneralProfilesQ7Small.checkLP p1 p2 p3 p4 p5 c types L typeW rsumW hW = true) :
    0 < L ∧ typeW.length = types.length ∧ rsumW.length = 6 ∧
      hW.length = 6 ∧ validHList hW = true ∧
      GeneralProfilesQ7Small.checkTypes p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) c L rsumW hW types typeW = true ∧
      GeneralProfilesQ7Small.marginOK p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) c L
        (typeCapSum types typeW + rsumCap (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) rsumW +
          h2Cap p1 p2 p3 p4 p5 hW) = true := by
  unfold GeneralProfilesQ7Small.checkLP at h
  repeat (rw [Bool.and_eq_true] at h)
  rcases h with ⟨⟨⟨⟨⟨⟨hL, hlenT⟩, hlenR⟩, hlenH⟩, hval⟩, hcheck⟩, hmargin⟩
  have hL' : 0 < L := by
    have := hL
    simp only [decide_eq_true_eq, Nat.blt_eq] at this
    exact this
  have hlenT' : typeW.length = types.length := beq_iff_eq.mp hlenT
  have hlenR' : rsumW.length = 6 := beq_iff_eq.mp hlenR
  have hlenH' : hW.length = 6 := beq_iff_eq.mp hlenH
  exact ⟨hL', hlenT', hlenR', hlenH', hval, hcheck, hmargin⟩

lemma validHGroup_of_lt {hW : List (List (Nat × Nat))}
    (hlen : hW.length = 6) (hv : validHList hW = true) {g : Nat} (hg : g < 6) :
    validHGroup (hW.getD g []) = true := by
  apply validHList_getD hv
  omega

end

end Q7Small
end GeneralProfilesD7

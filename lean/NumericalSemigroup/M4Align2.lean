import NumericalSemigroup.M4RowBound

/-!
# Extra alignment facts for tree leaves: strata bounds and binomials
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma nat_sub_cast_ge (a b : Nat) : (a : ℚ) - (b : ℚ) ≤ ((a - b : Nat) : ℚ) := by
  by_cases h : a ≤ b
  · have hz : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [hz]
    push_cast
    have hq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
    linarith
  · have hba : b ≤ a := le_of_not_ge h
    rw [Nat.cast_sub hba]

lemma nat_sub_sub_cast_ge (a b c d : Nat) :
    (a : ℚ) - (b : ℚ) + (c : ℚ) - (d : ℚ) ≤ ((a - b + c - d : Nat) : ℚ) := by
  have h1 := nat_sub_cast_ge (a - b + c) d
  have h2 := nat_sub_cast_ge a b
  have h3 : ((a - b + c : Nat) : ℚ) = ((a - b : Nat) : ℚ) + (c : ℚ) := by
    rw [Nat.cast_add]
  calc
    (a : ℚ) - (b : ℚ) + (c : ℚ) - (d : ℚ)
        ≤ (((a - b : Nat)) : ℚ) + (c : ℚ) - (d : ℚ) := by linarith
    _ = ((a - b + c : Nat) : ℚ) - (d : ℚ) := by rw [h3]
    _ ≤ ((a - b + c - d : Nat) : ℚ) := h1

lemma binom_Br_align (p1 p2 p3 p4 p5 : Nat)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (t : Nat) (ht2 : 2 ≤ t) (ht14 : t ≤ 14) :
    GeneralProfilesQ7Small.binom
        (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 + t - 2) t =
      Nat.choose (nOf [p1,p2,p3,p4,p5] + t - 2) t := by
  have hn : nOf [p1,p2,p3,p4,p5] =
      GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 := by
    rw [nOf_cons5]; rfl
  rw [hn]
  apply binom_eq_choose
  · simp only [GeneralProfilesQ7Small.nOf5]; omega
  · simp only [GeneralProfilesQ7Small.nOf5]; omega



lemma strataCheck_ar_bounds (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length) :
    1 ≤ ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar ∧
      ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar ≤ 7 := by
  set pairsCheck := GeneralProfilesQ7Small.pairsOf
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
    with hpairsdef
  set strataCheck := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
    with hstratadef
  have hstrlen : strataCheck.length = (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      pairsCheck).length := rfl
  have hpclen : pairsCheck.length = (GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))).length := rfl
  by_cases hlt : i < (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length
  · have hfix := strata_get_fixed_asize p1 p2 p3 p4 p5 pairsCheck i hi hlt
    have har : (strataCheck.get ⟨i, hi⟩).ar = 1 := hfix.2
    rw [har]
    omega
  · have hge : (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ≤ i := by omega
    rcases strata_get_var_spec p1 p2 p3 p4 p5 pairsCheck i hi hge with ⟨hk, hget⟩
    rw [hget]
    simp only [GeneralProfilesQ7Small.Stratum.ar]
    have hmem := mem_pairsOf (List.getElem_mem hk)
    rcases hmem with ⟨i0, hi0, k, hk', heq⟩
    rw [heq]
    simp only
    omega

lemma strataCheck_asize_of_ar_one (p1 p2 p3 p4 p5 : Nat)
    (ic : Nat)
    (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length)
    (har : ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar = 1) :
    ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).asize =
      bCount [p1,p2,p3,p4,p5]
        (((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
          (GeneralProfilesQ7Small.pairsOf
            (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
              (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).au) := by
  set pairsCheck := GeneralProfilesQ7Small.pairsOf
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
    with hpairsdef
  exact strata_get_ar_one_asize p1 p2 p3 p4 p5 pairsCheck
    (fun x hx => pairsOf_ge_two hx) i hi har

lemma strataCheck_var_apid_lt (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length)
    (har2 : 2 ≤ ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar) :
    ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).apid =
        i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ∧
      ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).apid <
        numPairs [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  set pairsCheck := GeneralProfilesQ7Small.pairsOf
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
    with hpairsdef
  set strataCheck := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
    with hstratadef
  have hstrlen : strataCheck.length = (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      pairsCheck).length := rfl
  have hpclen : pairsCheck.length = (GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))).length := rfl
  have hge : (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ≤ i := by
    by_contra hnot
    have hlt : i < (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length := by omega
    have hfix := strata_get_fixed_asize p1 p2 p3 p4 p5 pairsCheck i hi hlt
    rw [hfix.2] at har2
    omega
  rcases strata_get_var_spec p1 p2 p3 p4 p5 pairsCheck i hi hge with ⟨hk, hget⟩
  rw [hget]
  constructor
  · rfl
  · have hlen0 := pairsOf_length_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
    have hlen : pairsCheck.length = numPairs [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := hlen0
    simp only [GeneralProfilesQ7Small.Stratum.apid]
    omega

end

end Q7Small
end GeneralProfilesD7

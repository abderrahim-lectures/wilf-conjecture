import NumericalSemigroup.Q7SmallCapB

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf stratumAll repList

noncomputable section

lemma zVal_eq_indicator (S : NS) (c : Cell)
    (k : Fin (numPairs (profList S) c)) :
    zVal S c k =
      if 0 < Depth5Gen.gbeta S (Bset S)
          (pairAt (profList S) c k).2 (pairAt (profList S) c k).1
        then 1 else 0 := by
  unfold zVal zBool
  by_cases h : 0 < Depth5Gen.gbeta S (Bset S)
      (pairAt (profList S) c k).2 (pairAt (profList S) c k).1 <;> simp [h]

lemma gbeta_pos_pair_exists (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r u : Nat} (hr2 : 2 ≤ r) (hpos : 0 < Depth5Gen.gbeta S (Bset S) u r) :
    ∃ k : Fin (numPairs (profList S) c),
      pairAt (profList S) c k = (r, u) := by
  have hrNe1 : r ≠ 1 := by omega
  have hcard : 0 < (AStrata S u r).card := by
    rw [card_AStrata_eq_gbeta (S := S) (u := u) (r := r) hrNe1]
    exact hpos
  rcases Finset.card_pos.mp hcard with ⟨z, hz⟩
  have hzr : r ≤ u := AStrata_r_le_level S hr2 hz
  have hzu : u ≤ 7 := AStrata_level_le_seven S hq (by omega) hz
  have hzAll : z ∈ stratumAll S r := by
    rw [mem_stratumAll]
    exact ⟨u, Finset.mem_Icc.mpr ⟨hzr, hzu⟩, hz⟩
  rcases exists_typeAt_cuOf S hq hp6 hcell hc hr2 (by omega) hzAll with ⟨ti, hcu, htr⟩
  have hzlevel : levelOf S z = u := levelOf_eq_of_inLevel S (AStrata_inLevel hz)
  have hzAll' : z ∈ stratumAll S (typeAt (profList S) c ti).r := by
    rw [htr]; exact hzAll
  have hbounds := level_mem_type_range S hq hp6 hcell hc ti hzAll' (by
    rw [htr]; exact hcu.symm)
  have hb1 : (typeAt (profList S) c ti).lo ≤ u := by
    have := hbounds.1; rwa [hzlevel] at this
  have hb2 : u ≤ (typeAt (profList S) c ti).hi := by
    have := hbounds.2; rwa [hzlevel] at this
  have hbv : bvNonempty (typesOf (profList S) c) r u = true := by
    unfold bvNonempty
    apply List.any_eq_true.mpr
    refine ⟨typeAt (profList S) c ti, ?_, ?_⟩
    · exact List.get_mem _ ti
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
      exact ⟨htr, hb1, hb2⟩
  have hmem : (r, u) ∈ pairsOf (profList S) c := by
    unfold pairsOf
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨r - 2, by omega, u - r, by omega, ?_⟩
    have harg1 : r - 2 + 2 = r := by omega
    rw [harg1]
    have harg2 : r + (u - r) = u := by omega
    rw [harg2, hbv]
    simp
  rcases List.mem_iff_get.mp hmem with ⟨k, hk⟩
  exact ⟨k, hk⟩

lemma pairAt_eq_of_equal (S : NS) (c : Cell)
    {k1 k2 : Fin (numPairs (profList S) c)} {r u : Nat}
    (h1 : pairAt (profList S) c k1 = (r, u))
    (h2 : pairAt (profList S) c k2 = (r, u)) : k1 = k2 := by
  have hget : (pairsOf (profList S) c).get k1 = (pairsOf (profList S) c).get k2 := by
    unfold pairAt at h1 h2
    rw [h1, h2]
  exact (List.Nodup.get_inj_iff (pairsOf_nodupB (profList S) c)).mp hget

lemma sum_z_indicator_pair (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r u : Nat} (hr2 : 2 ≤ r) :
    (∑ k : Fin (numPairs (profList S) c),
        (if pairAt (profList S) c k = (r, u) then zVal S c k else 0))
      = if 0 < Depth5Gen.gbeta S (Bset S) u r then 1 else 0 := by
  classical
  by_cases hpos : 0 < Depth5Gen.gbeta S (Bset S) u r
  · rcases gbeta_pos_pair_exists S hq hp6 hcell hc hr2 hpos with ⟨k0, hk0⟩
    have hz0 : zVal S c k0 = 1 := by
      rw [zVal_eq_indicator S c k0, hk0]
      simp [hpos]
    rw [if_pos hpos, Finset.sum_eq_single k0]
    · rw [if_pos hk0, hz0]
    · intro k hk hne
      by_cases hke : pairAt (profList S) c k = (r, u)
      · exfalso
        exact hne (pairAt_eq_of_equal S c hke hk0)
      · simp [hke]
    · intro hnot
      exact absurd (Finset.mem_univ k0) hnot
  · have hzero : Depth5Gen.gbeta S (Bset S) u r = 0 := Nat.eq_zero_of_not_pos hpos
    rw [if_neg hpos]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hke : pairAt (profList S) c k = (r, u)
    · rw [if_pos hke, zVal_eq_indicator S c k, hke]
      simp [hzero]
    · simp [hke]

lemma sum_x_capXCoeff_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {u r v s : Nat} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s)
    (hru : 2 ≤ r → u ∈ Finset.Icc r 7)
    (hsv : 2 ≤ s → v ∈ Finset.Icc s 7) :
    (∑ x : XVar (profList S) c, capXCoeff (profList S) c u r v s x * xVal S c x)
      = (∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
          (Depth5Gen.gbeta S (Bset S) ell (r + s) : ℚ)) +
        (if 2 ≤ r then (Depth5Gen.gbeta S (Bset S) u r : ℚ) else 0) +
        (if 2 ≤ s then (Depth5Gen.gbeta S (Bset S) v s : ℚ) else 0) := by
  classical
  let CL : XVar (profList S) c → Prop := fun x =>
    (xType (profList S) c x).r = r + s ∧ r + s ≤ xLevel (profList S) c x ∧
      xLevel (profList S) c x ≤ min 7 (u + v - 2)
  let CR : XVar (profList S) c → Prop := fun x =>
    2 ≤ r ∧ (xType (profList S) c x).r = r ∧ xLevel (profList S) c x = u
  let CS : XVar (profList S) c → Prop := fun x =>
    2 ≤ s ∧ (xType (profList S) c x).r = s ∧ xLevel (profList S) c x = v
  have hsplit : (∑ x : XVar (profList S) c,
      capXCoeff (profList S) c u r v s x * xVal S c x)
      = (∑ x : XVar (profList S) c,
          (if CL x then (1 : ℚ) else 0) * xVal S c x) +
        (∑ x : XVar (profList S) c,
          (if CR x then (1 : ℚ) else 0) * xVal S c x) +
        (∑ x : XVar (profList S) c,
          (if CS x then (1 : ℚ) else 0) * xVal S c x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    unfold capXCoeff
    dsimp only [CL, CR, CS]
    ring
  rw [hsplit]
  have hL : (∑ x : XVar (profList S) c,
      (if CL x then (1 : ℚ) else 0) * xVal S c x) =
      ∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
        (Depth5Gen.gbeta S (Bset S) ell (r + s) : ℚ) := by
    have ht2 : 2 ≤ r + s := by omega
    by_cases ht7 : r + s ≤ 7
    · have hsum := sum_xVal_r_le_level S hq hp6 hcell hc (r := r + s)
        (h := min 7 (u + v - 2)) ht2 ht7 (min_le_left _ _)
      have hLcond : (∑ x : XVar (profList S) c,
          (if CL x then (1 : ℚ) else 0) * xVal S c x)
          = ∑ x : XVar (profList S) c,
              (if (xType (profList S) c x).r = r + s ∧
                  r + s ≤ xLevel (profList S) c x ∧
                  xLevel (profList S) c x ≤ min 7 (u + v - 2)
                then (1 : ℚ) else 0) * xVal S c x := by
        apply Finset.sum_congr rfl
        intro x hx
        rfl
      rw [hLcond, hsum]
      have hI : Finset.Ico (r + s) (min 7 (u + v - 2) + 1) =
          Finset.Icc (r + s) (min 7 (u + v - 2)) := by
        ext j; simp [Finset.mem_Ico, Finset.mem_Icc]
      rw [hI]
    · have hzero : (∑ x : XVar (profList S) c,
          (if CL x then (1 : ℚ) else 0) * xVal S c x) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx1 : ¬ CL x := by
          intro hcL
          have hb := typeAt_r_bounds (profList S) c x.val.1
          have hxr : (xType (profList S) c x).r = (typeAt (profList S) c x.val.1).r := rfl
          dsimp only [CL] at hcL
          omega
        simp [hx1]
      rw [hzero]
      have hempty : Finset.Ico (r + s) (min 7 (u + v - 2) + 1) = ∅ := by
        ext j; simp [Finset.mem_Ico]; omega
      rw [hempty, Finset.sum_empty]
  have hR : (∑ x : XVar (profList S) c,
      (if CR x then (1 : ℚ) else 0) * xVal S c x) =
      if 2 ≤ r then (Depth5Gen.gbeta S (Bset S) u r : ℚ) else 0 := by
    by_cases hr2 : 2 ≤ r
    · rw [if_pos hr2]
      have hruI := hru hr2
      have hr7 : r ≤ 7 := le_trans (Finset.mem_Icc.mp hruI).1 (Finset.mem_Icc.mp hruI).2
      have hsum := sum_xVal_r_exactLevel S hq hp6 hcell hc (r := r) (j0 := u)
        hr2 hr7 hruI
      have hRcond : (∑ x : XVar (profList S) c,
          (if CR x then (1 : ℚ) else 0) * xVal S c x)
          = ∑ x : XVar (profList S) c,
              (if (xType (profList S) c x).r = r ∧
                  xLevel (profList S) c x = u then (1 : ℚ) else 0) * xVal S c x := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [CR]
        by_cases hp : (xType (profList S) c x).r = r ∧ xLevel (profList S) c x = u
        · simp [hr2, hp]
        · simp [hr2, hp]
      rw [hRcond, hsum]
    · rw [if_neg hr2]
      apply Finset.sum_eq_zero
      intro x hx
      have hnot : ¬ CR x := by
        intro hCR; dsimp only [CR] at hCR; omega
      simp [hnot]
  have hS : (∑ x : XVar (profList S) c,
      (if CS x then (1 : ℚ) else 0) * xVal S c x) =
      if 2 ≤ s then (Depth5Gen.gbeta S (Bset S) v s : ℚ) else 0 := by
    by_cases hs2 : 2 ≤ s
    · rw [if_pos hs2]
      have hsvI := hsv hs2
      have hs7 : s ≤ 7 := le_trans (Finset.mem_Icc.mp hsvI).1 (Finset.mem_Icc.mp hsvI).2
      have hsum := sum_xVal_r_exactLevel S hq hp6 hcell hc (r := s) (j0 := v)
        hs2 hs7 hsvI
      have hScond : (∑ x : XVar (profList S) c,
          (if CS x then (1 : ℚ) else 0) * xVal S c x)
          = ∑ x : XVar (profList S) c,
              (if (xType (profList S) c x).r = s ∧
                  xLevel (profList S) c x = v then (1 : ℚ) else 0) * xVal S c x := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [CS]
        by_cases hp : (xType (profList S) c x).r = s ∧ xLevel (profList S) c x = v
        · simp [hs2, hp]
        · simp [hs2, hp]
      rw [hScond, hsum]
    · rw [if_neg hs2]
      apply Finset.sum_eq_zero
      intro x hx
      have hnot : ¬ CS x := by
        intro hCS; dsimp only [CS] at hCS; omega
      simp [hnot]
  rw [hL, hR, hS]

lemma sum_z_capZCoeff_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {u r v s : Nat} :
    (∑ k : Fin (numPairs (profList S) c),
        capZCoeff (profList S) c u r v s k * zVal S c k)
      = Mbig (nOf (profList S)) *
          ((if 2 ≤ r then
              (if 0 < Depth5Gen.gbeta S (Bset S) u r then (1 : ℚ) else 0) else 0) +
           (if 2 ≤ s then
              (if 0 < Depth5Gen.gbeta S (Bset S) v s then (1 : ℚ) else 0) else 0)) := by
  classical
  have hsplit : (∑ k : Fin (numPairs (profList S) c),
      capZCoeff (profList S) c u r v s k * zVal S c k)
      = (∑ k : Fin (numPairs (profList S) c),
          (if 2 ≤ r ∧ pairAt (profList S) c k = (r, u) then
            (Mbig (nOf (profList S)) : ℚ) else 0) * zVal S c k) +
        (∑ k : Fin (numPairs (profList S) c),
          (if 2 ≤ s ∧ pairAt (profList S) c k = (s, v) then
            (Mbig (nOf (profList S)) : ℚ) else 0) * zVal S c k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    unfold capZCoeff
    ring
  rw [hsplit]
  have hR : (∑ k : Fin (numPairs (profList S) c),
      (if 2 ≤ r ∧ pairAt (profList S) c k = (r, u) then
        (Mbig (nOf (profList S)) : ℚ) else 0) * zVal S c k)
      = (Mbig (nOf (profList S)) : ℚ) *
          (if 2 ≤ r then
            (if 0 < Depth5Gen.gbeta S (Bset S) u r then (1 : ℚ) else 0) else 0) := by
    by_cases hr2 : 2 ≤ r
    · rw [if_pos hr2]
      have hzsum := sum_z_indicator_pair S hq hp6 hcell hc (r := r) (u := u) hr2
      have h1 : (∑ k : Fin (numPairs (profList S) c),
          (if 2 ≤ r ∧ pairAt (profList S) c k = (r, u) then
            (Mbig (nOf (profList S)) : ℚ) else 0) * zVal S c k)
          = (Mbig (nOf (profList S)) : ℚ) *
              ∑ k : Fin (numPairs (profList S) c),
                (if pairAt (profList S) c k = (r, u) then zVal S c k else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hke : pairAt (profList S) c k = (r, u)
        · simp [hr2, hke]
        · simp [hke]
      rw [h1, hzsum]
    · rw [if_neg hr2, mul_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have : ¬ (2 ≤ r ∧ pairAt (profList S) c k = (r, u)) := by omega
      simp [this]
  have hS : (∑ k : Fin (numPairs (profList S) c),
      (if 2 ≤ s ∧ pairAt (profList S) c k = (s, v) then
        (Mbig (nOf (profList S)) : ℚ) else 0) * zVal S c k)
      = (Mbig (nOf (profList S)) : ℚ) *
          (if 2 ≤ s then
            (if 0 < Depth5Gen.gbeta S (Bset S) v s then (1 : ℚ) else 0) else 0) := by
    by_cases hs2 : 2 ≤ s
    · rw [if_pos hs2]
      have hzsum := sum_z_indicator_pair S hq hp6 hcell hc (r := s) (u := v) hs2
      have h1 : (∑ k : Fin (numPairs (profList S) c),
          (if 2 ≤ s ∧ pairAt (profList S) c k = (s, v) then
            (Mbig (nOf (profList S)) : ℚ) else 0) * zVal S c k)
          = (Mbig (nOf (profList S)) : ℚ) *
              ∑ k : Fin (numPairs (profList S) c),
                (if pairAt (profList S) c k = (s, v) then zVal S c k else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hke : pairAt (profList S) c k = (s, v)
        · simp [hs2, hke]
        · simp [hke]
      rw [h1, hzsum]
    · rw [if_neg hs2, mul_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have : ¬ (2 ≤ s ∧ pairAt (profList S) c k = (s, v)) := by omega
      simp [this]
  rw [hR, hS]
  ring


end

end Q7Small
end GeneralProfilesD7

import NumericalSemigroup.Q7SmallExtrasB

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt stratumAll repList

noncomputable section

def pairRowExtra (S : NS) (c : Cell) (k : Fin (numPairs (profList S) c)) :
    RowExtra (profList S) c :=
  ⟨Sum.inl k, by simp [extraActive]⟩

def zRowExtra (S : NS) (c : Cell) (k : Fin (numPairs (profList S) c)) :
    RowExtra (profList S) c :=
  ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩

def capRowExtra (S : NS) (c : Cell) (ia ib : Fin (strataOf (profList S) c).length)
    (htag : capRowNonempty (profList S) c ia ib = true) : RowExtra (profList S) c :=
  ⟨Sum.inr (Sum.inr (ia, ib)), by simp [extraActive, htag]⟩

lemma primal_feasibleC_pairRow (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (k : Fin (numPairs (profList S) c)) :
    (∑ col : Col (profList S) c,
        coefExtra (profList S) c
            (pairRowExtra S c k) col * primalCol S c col)
      ≤ rhsExtra (profList S) c (pairRowExtra S c k) := by
  classical
  have hb := pairAt_bounds (profList S) c k
  set r := (pairAt (profList S) c k).1 with hr
  set j := (pairAt (profList S) c k).2 with hj
  have hr2 : 2 ≤ r := hb.1
  have hr7 : r ≤ 7 := hb.2.1
  have hrj : r ≤ j := hb.2.2.1
  have hj7 : j ≤ 7 := hb.2.2.2
  have hmul : primalCol S c = fun col =>
      match col with | Sum.inl x => xVal S c x | Sum.inr z => zVal S c z := rfl
  rw [Fintype.sum_sum_type]
  have hx : (∑ x : XVar (profList S) c,
      coefExtra (profList S) c (pairRowExtra S c k) (Sum.inl x) * primalCol S c (Sum.inl x))
      = (Depth5Gen.gbeta S (Bset S) j r : ℚ) := by
    have hsum := sum_xVal_r_exactLevel S hq hp6 hcell hc (r := r) (j0 := j)
      hr2 hr7 (Finset.mem_Icc.mpr ⟨hrj, hj7⟩)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro x hx
    unfold coefExtra primalCol pairRowExtra
    dsimp only
  have hz : (∑ z : Fin (numPairs (profList S) c),
      coefExtra (profList S) c (pairRowExtra S c k) (Sum.inr z) * primalCol S c (Sum.inr z))
      = -((Br (profList S) r : ℚ)) * zVal S c k := by
    rw [Finset.sum_eq_single k]
    · unfold coefExtra primalCol pairRowExtra
      dsimp only
      rw [if_pos rfl, hr]
    · intro z hz hne
      unfold coefExtra primalCol pairRowExtra
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  have hrhs : rhsExtra (profList S) c (pairRowExtra S c k) = 0 := rfl
  rw [hx, hz, hrhs]
  have hzb : zVal S c k =
      if 0 < Depth5Gen.gbeta S (Bset S) j r then (1 : ℚ) else 0 := by
    rw [zVal_eq_indicator S c k, hr, hj]
  by_cases hpos : 0 < Depth5Gen.gbeta S (Bset S) j r
  · rw [hzb, if_pos hpos]
    have hle : Depth5Gen.gbeta S (Bset S) j r ≤ Br (profList S) r := by
      have hmem : j ∈ Finset.Icc r 7 := Finset.mem_Icc.mpr ⟨hrj, hj7⟩
      have h1 := Finset.single_le_sum
        (f := fun ell => Depth5Gen.gbeta S (Bset S) ell r)
        (fun ell hell => Nat.zero_le _) hmem
      exact h1.trans (sum_gbeta_Bset_le_Br S hq hp6 (by omega) hr7)
    have hQ : (Depth5Gen.gbeta S (Bset S) j r : ℚ) ≤ (Br (profList S) r : ℚ) := by
      exact_mod_cast hle
    linarith
  · rw [hzb, if_neg hpos]
    have hzero : Depth5Gen.gbeta S (Bset S) j r = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hzero]
    norm_num

lemma primal_feasibleC_zRow (S : NS) (c : Cell)
    (k : Fin (numPairs (profList S) c)) :
    (∑ col : Col (profList S) c,
        coefExtra (profList S) c
            (zRowExtra S c k) col * primalCol S c col)
      ≤ rhsExtra (profList S) c (zRowExtra S c k) := by
  classical
  rw [Fintype.sum_sum_type]
  have hx : (∑ x : XVar (profList S) c,
      coefExtra (profList S) c (zRowExtra S c k) (Sum.inl x) *
        primalCol S c (Sum.inl x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    unfold coefExtra primalCol zRowExtra
    dsimp only
    ring
  have hz : (∑ z : Fin (numPairs (profList S) c),
      coefExtra (profList S) c (zRowExtra S c k) (Sum.inr z) *
        primalCol S c (Sum.inr z)) = zVal S c k := by
    rw [Finset.sum_eq_single k]
    · unfold coefExtra primalCol zRowExtra
      dsimp only
      simp
    · intro z hz hne
      unfold coefExtra primalCol zRowExtra
      dsimp only
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  have hrhs : rhsExtra (profList S) c (zRowExtra S c k) = 1 := rfl
  rw [hx, hz, hrhs, zero_add]
  exact zVal_le_one S c k

lemma primal_feasibleC_capRow (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hn5 : S.Pleft.card ≤ 5)
    (ia ib : Fin (strataOf (profList S) c).length)
    (htag : capRowNonempty (profList S) c ia ib = true) :
    (∑ col : Col (profList S) c,
        coefExtra (profList S) c (capRowExtra S c ia ib htag) col * primalCol S c col)
      ≤ rhsExtra (profList S) c (capRowExtra S c ia ib htag) := by
  classical
  unfold rhsExtra
  dsimp only [capRowExtra]
  set u := (strataAt (profList S) c ia).1 with hu
  set r := (strataAt (profList S) c ia).2 with hr
  set v := (strataAt (profList S) c ib).1 with hv
  set s := (strataAt (profList S) c ib).2 with hs
  set t := r + s with ht
  let a := (AStrata S u r).card
  let b := (AStrata S v s).card
  have hmi : ((strataAt (profList S) c ia).1, (strataAt (profList S) c ia).2) ∈
      strataOf (profList S) c := by simpa using strataAt_mem (profList S) c ia
  have hmj : ((strataAt (profList S) c ib).1, (strataAt (profList S) c ib).2) ∈
      strataOf (profList S) c := by simpa using strataAt_mem (profList S) c ib
  have hci := mem_strataOf_cases hmi
  have hcj := mem_strataOf_cases hmj
  rw [← hu, ← hr] at hci
  rw [← hv, ← hs] at hcj
  have hr1 : 1 ≤ r := by rcases hci with ⟨h,_⟩ | ⟨h,_,_,_,_⟩ <;> omega
  have hs1 : 1 ≤ s := by rcases hcj with ⟨h,_⟩ | ⟨h,_,_,_,_⟩ <;> omega
  have hruI : 2 ≤ r → u ∈ Finset.Icc r 7 := by
    intro h2
    rcases hci with ⟨hr1eq, _⟩ | ⟨_, hr7, hru, hu7, _⟩
    · omega
    · exact Finset.mem_Icc.mpr ⟨hru, hu7⟩
  have hsvI : 2 ≤ s → v ∈ Finset.Icc s 7 := by
    intro h2
    rcases hcj with ⟨hs1eq, _⟩ | ⟨_, hs7, hsv, hv7, _⟩
    · omega
    · exact Finset.mem_Icc.mpr ⟨hsv, hv7⟩
  have hu1 : 1 ≤ u := by
    rcases hci with ⟨_,huS⟩ | ⟨_,_,hru,_,_⟩
    · exact (mem_supp_iff _ _).mp huS |>.1
    · omega
  have hv1 : 1 ≤ v := by
    rcases hcj with ⟨_,hvS⟩ | ⟨_,_,hsv,_,_⟩
    · exact (mem_supp_iff _ _).mp hvS |>.1
    · omega
  have hacard : a = if 2 ≤ r then Depth5Gen.gbeta S (Bset S) u r else bCount (profList S) u := by
    dsimp only [a]
    by_cases h2 : 2 ≤ r
    · rw [if_pos h2]
      exact card_AStrata_eq_gbeta (S := S) (u := u) (r := r) (by omega)
    · rw [if_neg h2]
      have hr1eq : r = 1 := by omega
      rw [hr1eq]
      exact AStrata_one_card_eq_bCount S hq hp6 hu1
  have hbcard : b = if 2 ≤ s then Depth5Gen.gbeta S (Bset S) v s else bCount (profList S) v := by
    dsimp only [b]
    by_cases h2 : 2 ≤ s
    · rw [if_pos h2]
      exact card_AStrata_eq_gbeta (S := S) (u := v) (r := s) (by omega)
    · rw [if_neg h2]
      have hs1eq : s = 1 := by omega
      rw [hs1eq]
      exact AStrata_one_card_eq_bCount S hq hp6 hv1
  let zrQ : ℚ := if 2 ≤ r then
      (if 0 < Depth5Gen.gbeta S (Bset S) u r then (1 : ℚ) else 0) else 0
  let zsQ : ℚ := if 2 ≤ s then
      (if 0 < Depth5Gen.gbeta S (Bset S) v s then (1 : ℚ) else 0) else 0
  let zrN : Nat := if 2 ≤ r then (if 0 < a then 1 else 0) else 0
  let zsN : Nat := if 2 ≤ s then (if 0 < b then 1 else 0) else 0
  let nzN : Nat := (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0)
  let cbN : Nat := (if r = 1 then bCount (profList S) u else 0) +
      (if s = 1 then bCount (profList S) v else 0)
  have hxpart := sum_x_capXCoeff_eq S hq hp6 hcell hc (u := u) (r := r) (v := v) (s := s)
    hr1 hs1 hruI hsvI
  have hzpart := sum_z_capZCoeff_eq S hq hp6 hcell hc (u := u) (r := r) (v := v) (s := s)
  have hsplit : (∑ col : Col (profList S) c,
        coefExtra (profList S) c (capRowExtra S c ia ib htag) col * primalCol S c col)
      = (∑ x : XVar (profList S) c, capXCoeff (profList S) c u r v s x * xVal S c x) +
        (∑ k : Fin (numPairs (profList S) c),
          capZCoeff (profList S) c u r v s k * zVal S c k) := by
    rw [Fintype.sum_sum_type]
    congr 1
  change (∑ col : Col (profList S) c,
      coefExtra (profList S) c (capRowExtra S c ia ib htag) col * primalCol S c col)
    ≤ capRhs (profList S) c u r v s
  rw [hsplit, hxpart, hzpart]
  have hMmatchR : zrQ = (zrN : ℚ) := by
    dsimp only [zrQ, zrN]
    by_cases h2 : 2 ≤ r <;> simp [h2, hacard]
  have hMmatchS : zsQ = (zsN : ℚ) := by
    dsimp only [zsQ, zsN]
    by_cases h2 : 2 ≤ s <;> simp [h2, hbcard]
  have hcapNat := capacity_ineq_strata S hq hp6 hcell hc (c := c)
    (by rw [nOf_profList_eq_Pleft_card S hq hp6]; exact hn5) ia ib
  have hcapNat' : (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t) + a + b +
        Mbig (nOf (profList S)) * (zrN + zsN) ≤
      Br (profList S) t + 1 + Mbig (nOf (profList S)) * nzN := by
    simpa [u, r, v, s, t, a, b, zrN, zsN, nzN] using hcapNat
  have hcapQ : ((∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t : Nat) : ℚ) + (a : ℚ) + (b : ℚ) +
        (Mbig (nOf (profList S)) : ℚ) * ((zrN : ℚ) + (zsN : ℚ)) ≤
      (Br (profList S) t : ℚ) + 1 +
        (Mbig (nOf (profList S)) : ℚ) * (nzN : ℚ) := by
    exact_mod_cast hcapNat'
  have hlowCast : ((∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t : Nat) : ℚ) =
      ∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        (Depth5Gen.gbeta S (Bset S) ell t : ℚ) := by
    push_cast
    rfl
  have hcbEq : (cbN : ℚ) = (if r = 1 then (bCount (profList S) u : ℚ) else 0) +
      (if s = 1 then (bCount (profList S) v : ℚ) else 0) := by
    dsimp only [cbN]; push_cast; ring
  have haeq : (a : ℚ) = if 2 ≤ r then (Depth5Gen.gbeta S (Bset S) u r : ℚ) else
      (bCount (profList S) u : ℚ) := by
    rw [hacard]
    by_cases h2 : 2 ≤ r <;> simp [h2]
  have hbeq : (b : ℚ) = if 2 ≤ s then (Depth5Gen.gbeta S (Bset S) v s : ℚ) else
      (bCount (profList S) v : ℚ) := by
    rw [hbcard]
    by_cases h2 : 2 ≤ s <;> simp [h2]
  have hER : (if 2 ≤ r then (Depth5Gen.gbeta S (Bset S) u r : ℚ) else 0) +
      (if r = 1 then (bCount (profList S) u : ℚ) else 0) = (a : ℚ) := by
    by_cases h2 : 2 ≤ r
    · have hrne : r ≠ 1 := by omega
      rw [if_pos h2, if_neg hrne, add_zero, haeq, if_pos h2]
    · have hr1eq : r = 1 := by omega
      rw [if_neg h2, if_pos hr1eq, zero_add, haeq, if_neg h2]
  have hES : (if 2 ≤ s then (Depth5Gen.gbeta S (Bset S) v s : ℚ) else 0) +
      (if s = 1 then (bCount (profList S) v : ℚ) else 0) = (b : ℚ) := by
    by_cases h2 : 2 ≤ s
    · have hsne : s ≠ 1 := by omega
      rw [if_pos h2, if_neg hsne, add_zero, hbeq, if_pos h2]
    · have hs1eq : s = 1 := by omega
      rw [if_neg h2, if_pos hs1eq, zero_add, hbeq, if_neg h2]
  have hLplus :
      ((∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
          (Depth5Gen.gbeta S (Bset S) ell t : ℚ)) +
        (if 2 ≤ r then (Depth5Gen.gbeta S (Bset S) u r : ℚ) else 0) +
        (if 2 ≤ s then (Depth5Gen.gbeta S (Bset S) v s : ℚ) else 0) +
        (Mbig (nOf (profList S)) : ℚ) * (zrQ + zsQ)) + (cbN : ℚ)
      = (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
          (Depth5Gen.gbeta S (Bset S) ell t : ℚ)) + (a : ℚ) + (b : ℚ) +
        (Mbig (nOf (profList S)) : ℚ) * ((zrN : ℚ) + (zsN : ℚ)) := by
    rw [hcbEq, hMmatchR, hMmatchS, add_assoc, add_assoc, add_assoc,
      ← add_assoc (if 2 ≤ s then (Depth5Gen.gbeta S (Bset S) v s : ℚ) else 0),
      ← hER, ← hES]
    ring
  have hrhsEq : capRhs (profList S) c u r v s =
      (Br (profList S) t : ℚ) + 1 - (cbN : ℚ) +
        (Mbig (nOf (profList S)) : ℚ) * (nzN : ℚ) := by
    unfold capRhs
    dsimp only [cbN, nzN, t]
    push_cast
    ring
  have hzrNrew : (zrN : ℚ) = zrQ := hMmatchR.symm
  have hzsNrew : (zsN : ℚ) = zsQ := hMmatchS.symm
  rw [hzrNrew, hzsNrew] at hcapQ
  rw [hlowCast] at hcapQ
  rw [hrhsEq]
  linarith

lemma primal_feasibleC (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hn5 : S.Pleft.card ≤ 5) :
    ∀ row : RowC (profList S) c,
      (∑ col : Col (profList S) c,
          coefC (profList S) c row col * primalCol S c col)
        ≤ rhsC (profList S) c row := by
  classical
  intro row
  rcases row with r0 | re
  · -- base row
    unfold coefC rhsC
    dsimp only
    rw [Fintype.sum_sum_type]
    have hx0 : (∑ x : XVar (profList S) c,
        coef0 (profList S) c r0 x * primalCol S c (Sum.inl x))
        = ∑ x : XVar (profList S) c, coef0 (profList S) c r0 x * xVal S c x := by
      apply Finset.sum_congr rfl
      intro x hx
      rfl
    have hz0 : (∑ k : Fin (numPairs (profList S) c),
        (0 : ℚ) * primalCol S c (Sum.inr k)) = 0 := by simp
    rw [hx0, hz0, add_zero]
    exact primal_feasible0 S hq hp6 hcell hc r0
  · rcases re with ⟨tag, htag⟩
    rcases tag with k | k | ⟨ia, ib⟩
    · -- pair-support row
      have hreEq : (⟨Sum.inl k, htag⟩ : RowExtra (profList S) c) = pairRowExtra S c k :=
        Subtype.ext rfl
      dsimp only [coefC, rhsC]
      rw [hreEq]
      exact primal_feasibleC_pairRow S hq hp6 hcell hc k
    · -- z <= 1 row
      have hreEq : (⟨Sum.inr (Sum.inl k), htag⟩ : RowExtra (profList S) c) = zRowExtra S c k :=
        Subtype.ext rfl
      dsimp only [coefC, rhsC]
      rw [hreEq]
      exact primal_feasibleC_zRow S c k
    · -- capacity row
      have hcap : capRowNonempty (profList S) c ia ib = true := by
        simpa [extraActive] using htag
      have hreEq : (⟨Sum.inr (Sum.inr (ia, ib)), htag⟩ : RowExtra (profList S) c) =
          capRowExtra S c ia ib hcap := Subtype.ext rfl
      dsimp only [coefC, rhsC]
      rw [hreEq]
      exact primal_feasibleC_capRow S hq hp6 hcell hc hn5 ia ib hcap

end

end Q7Small
end GeneralProfilesD7

import NumericalSemigroup.Paper15TypeCapacity
/-! # Canonical semantic feasibility for the Paper 15 LP -/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper15.LP

open NumericalSemigroup
open NumericalSemigroup.Paper12.TypeWindow
open NumericalSemigroup.Paper11.LP.Core

noncomputable section

/-- The canonical shortest representative never uses the multiplicity.
This is the unrestricted-depth form of `Paper11.LP.Core.repSym_mem_Bset`. -/
theorem repSym_mem_Bset_general {S : NS} {j r x : ℕ}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset S := by
  classical
  have hxG' := (Depth5Gen.mem_gStratum).mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft r := hxG'.2.1
  have hxa : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxap : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
  have hamem := repSym_mem S.Pleft hxsum
  have hxsum_eq := repSym_symSum S.Pleft hxsum
  intro a ha
  have haP : a ∈ S.Pleft := (Finset.mem_sym_iff.mp hamem) a ha
  rw [Paper11.LP.Core.mem_Bset]
  refine ⟨haP, ?_⟩
  intro haeq
  subst haeq
  have hmulmem : S.mult ∈ (repSym S.Pleft (r := r) x : Multiset ℕ) := ha
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmulmem
  have htS : ∀ b ∈ t, b ∈ S := by
    intro b hb
    have hb' : b ∈ (repSym S.Pleft (r := r) x : Multiset ℕ) := by
      rw [ht]
      exact Multiset.mem_cons_of_mem hb
    exact Paper11.LP.Core.Pleft_mem_S ((Finset.mem_sym_iff.mp hamem) b hb')
  have hsumS : t.sum ∈ S := Paper11.LP.Core.multiset_sum_mem_S htS
  have hxeq : x = S.mult + t.sum := by
    rw [← hxsum_eq]
    unfold Depth5Bands.symSum
    rw [ht]
    simp [Multiset.sum_cons, Nat.add_comm]
  have hxge : S.mult ≤ x := by omega
  have hsub : x - S.mult = t.sum := by omega
  have hnot : ¬ (x < S.mult ∨ x - S.mult ∉ S) := by
    intro hh
    rcases hh with hlt | hnotmem
    · omega
    · exact hnotmem (by rwa [hsub])
  exact hnot (S.mem_apery.mp hxap).2

/-- Raw canonical type fibre of an exact-length stratum. -/
def RawFibre (S : NS) (r : ℕ) (τ : TypeVec S.q) (j : ℕ) (hr : r ≤ S.q) :
    Finset ℕ := by
  classical
  exact (Depth5Gen.gStratum S S.Pleft j r).filter
    (fun x => idxOfSym15 S hr (repSym S.Pleft (r := r) x) = τ)

/-- Membership in `RawFibre`. -/
theorem mem_RawFibre {S : NS} {r : ℕ} {τ : TypeVec S.q} {j : ℕ} {hr : r ≤ S.q}
    {x : ℕ} :
    x ∈ RawFibre S r τ j hr ↔
      x ∈ Depth5Gen.gStratum S S.Pleft j r ∧
      idxOfSym15 S hr (repSym S.Pleft (r := r) x) = τ := by
  classical
  simp [RawFibre]

/-- The count vector of a raw fibre has total length `r`. -/
theorem tauR_eq_of_mem_RawFibre {S : NS} {r : ℕ} {τ : TypeVec S.q} {j : ℕ}
    {hr : r ≤ S.q} {x : ℕ} (hx : x ∈ RawFibre S r τ j hr) : tauR τ = r := by
  have hxG := (mem_RawFibre.mp hx).1
  have htype := (mem_RawFibre.mp hx).2
  have hmB := repSym_mem_Bset_general hxG
  have hsum := sum_symCount15_eq (repSym S.Pleft (r := r) x) hmB
  calc
    tauR τ = ∑ u : Fin S.q, (τ u : ℕ) := rfl
    _ = ∑ u : Fin S.q, symCount15 S u (repSym S.Pleft (r := r) x) := by
      apply Finset.sum_congr rfl
      intro u _
      have hu := congrArg Fin.val (congrFun htype u)
      exact hu.symm
    _ = r := hsum

/-- Weighted level sum agrees with `tauS` on a raw fibre. -/
theorem levelSum_eq_tauS_of_RawFibre {S : NS} {r : ℕ} {τ : TypeVec S.q} {j : ℕ}
    {hr : r ≤ S.q} {x : ℕ} (hx : x ∈ RawFibre S r τ j hr) :
    (tauS τ : ℤ) = Paper11.levelSum S (repSym S.Pleft (r := r) x : Multiset ℕ) := by
  classical
  have hxG := (mem_RawFibre.mp hx).1
  have htype := (mem_RawFibre.mp hx).2
  let m : Sym ℕ r := repSym S.Pleft (r := r) x
  have hmB : ∀ a ∈ m, a ∈ Bset S := repSym_mem_Bset_general hxG
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.q)) : Set (Fin S.q))
      (fun u => BLevel S u) := by
    intro u _ v _ huv
    change Disjoint (BLevel S u) (BLevel S v)
    rw [Finset.disjoint_left]
    intro a hau hav
    have hlevel := Section5.inLevel_unique (mem_BLevel.mp hau).2 (mem_BLevel.mp hav).2
    apply huv
    exact Fin.ext (by omega)
  have hunion : (Finset.univ : Finset (Fin S.q)).biUnion (fun u => BLevel S u) = Bset S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, -, hau⟩
      exact (mem_BLevel.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_BLevel ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  change (Finset.univ.biUnion (fun u => BLevel S u)) = Paper11.LP.Core.Bset S at hunion
  have hnat : ((m : Multiset ℕ).map (fun a => Paper28Section2.levelOf S a)).sum =
      ∑ u : Fin S.q, (u.1 + 1) * symCount15 S u m := by
    rw [Paper11.LP.Core.map_levelOf_sum_eq_count S m hmB, ← hunion,
      Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro u _
    have hterm : ∀ a ∈ BLevel S u, Paper28Section2.levelOf S a = u.1 + 1 := by
      intro a ha
      exact Paper28Section2.levelOf_eq_of_inLevel S (mem_BLevel.mp ha).2
    rw [Finset.sum_congr rfl (fun a ha => by rw [hterm a ha])]
    rw [symCount15_eq_sum_BLevel m hmB u, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [Nat.mul_comm]
  have hcnt : ∀ u : Fin S.q, (τ u : ℕ) = symCount15 S u m := by
    intro u
    exact (congrArg Fin.val (congrFun htype u)).symm
  have hsumLev : tauS τ = ∑ u : Fin S.q, (u.1 + 1) * symCount15 S u m := by
    change (∑ u : Fin S.q, (u.1 + 1) * (τ u : ℕ)) = _
    apply Finset.sum_congr rfl
    intro u _
    rw [hcnt u]
  unfold Paper11.levelSum
  rw [← Paper11.LP.Core.cast_levelOf_sum]
  exact_mod_cast (hnat.trans hsumLev.symm).symm

/-- Level-one count agrees with `tauN1` on a raw fibre. -/
theorem levelOneCount_eq_tauN1_of_RawFibre {S : NS} {r : ℕ} {τ : TypeVec S.q}
    {j : ℕ} {hr : r ≤ S.q} {x : ℕ} (hr2 : 2 ≤ r)
    (hx : x ∈ RawFibre S r τ j hr) :
    tauN1 τ = Paper11.levelOneCount S (repSym S.Pleft (r := r) x : Multiset ℕ) := by
  classical
  have htype := (mem_RawFibre.mp hx).2
  have hq : 0 < S.q := by omega
  let u : Fin S.q := ⟨0, hq⟩
  have hu : (idxOfSym15 S hr (repSym S.Pleft (r := r) x) u : ℕ) = (τ u : ℕ) :=
    congrArg Fin.val (congrFun htype u)
  have hone : symCount15 S u (repSym S.Pleft (r := r) x) =
      Paper11.levelOneCount S (repSym S.Pleft (r := r) x : Multiset ℕ) := by
    unfold symCount15 Paper11.levelOneCount
    congr 1
    funext a
    simp only [u]
    rw [Paper28Section2.inLevel_iff_levelOf]
  change (if h : 0 < S.q then (τ ⟨0, h⟩ : ℕ) else 0) = _
  rw [dif_pos hq]
  change (τ u : ℕ) = _
  rw [← hu]
  exact hone

/-- Every raw fibre is a realized fibre in the sense of the offset lemmas. -/
theorem rawFibre_subset_RealizedFibre {S : NS} {r : ℕ} {τ : TypeVec S.q} {j : ℕ}
    {hr : r ≤ S.q} (hr2 : 2 ≤ r) :
    RawFibre S r τ j hr ⊆ RealizedFibre S τ j := by
  intro x hx
  have hxG := (mem_RawFibre.mp hx).1
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j (Depth5Gen.mem_gStratum.mp hxG).1
  have hxsum : x ∈ Section5.sumExact S.Pleft r := (Depth5Gen.mem_gStratum.mp hxG).2.1
  let m : Sym ℕ r := repSym S.Pleft (r := r) x
  have hmB : ∀ a ∈ m, a ∈ Bset S := repSym_mem_Bset_general hxG
  apply mem_RealizedFibre.mpr
  refine ⟨hxX, (m : Multiset ℕ), ?_, repSym_symSum S.Pleft hxsum, hmB, ?_, ?_, ?_⟩
  · rw [show (m : Multiset ℕ).card = r from m.property]
    exact hr2
  · exact (tauR_eq_of_mem_RawFibre hx).trans m.property.symm
  · exact levelSum_eq_tauS_of_RawFibre hx
  · exact levelOneCount_eq_tauN1_of_RawFibre hr2 hx

/-- Capacity of a raw canonical fibre. -/
theorem rawFibre_card_le_cap {S : NS} {r : ℕ} (τ : TypeVec S.q) {j : ℕ}
    {hr : r ≤ S.q} (hr2 : 2 ≤ r) :
    (RawFibre S r τ j hr).card ≤ cap (semProfile S) τ := by
  classical
  let f : ℕ → Sym ℕ r := repSym S.Pleft (r := r)
  have hinj : Set.InjOn f ↑(RawFibre S r τ j hr) := by
    intro x hx y hy hxy
    have hxsum : x ∈ Section5.sumExact S.Pleft r :=
      (Depth5Gen.mem_gStratum.mp (mem_RawFibre.mp hx).1).2.1
    have hysum : y ∈ Section5.sumExact S.Pleft r :=
      (Depth5Gen.mem_gStratum.mp (mem_RawFibre.mp hy).1).2.1
    change repSym S.Pleft (r := r) x = repSym S.Pleft (r := r) y at hxy
    calc
      x = Depth5Bands.symSum (repSym S.Pleft (r := r) x) :=
        (repSym_symSum S.Pleft hxsum).symm
      _ = Depth5Bands.symSum (repSym S.Pleft (r := r) y) := by rw [hxy]
      _ = y := repSym_symSum S.Pleft hysum
  have hcard : ((RawFibre S r τ j hr).image f).card = (RawFibre S r τ j hr).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  -- Cast the image to the common length `tauR τ` using a direct empty case.
  by_cases hempty : RawFibre S r τ j hr = ∅
  · simp [hempty]
  · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hrEq : r = tauR τ := (tauR_eq_of_mem_RawFibre hx0).symm
    subst r
    apply cap_card_le15 S τ hr
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      exact repSym_mem_Bset_general (mem_RawFibre.mp hx).1
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      exact (mem_RawFibre.mp hx).2

/-- Full offset-width bound for a raw canonical fibre. -/
theorem rawFibre_card_le_min {S : NS} {r : ℕ} (τ : TypeVec S.q) {j : ℕ}
    {hr : r ≤ S.q} (hr2 : 2 ≤ r) :
    (RawFibre S r τ j hr).card ≤ min (cap (semProfile S) τ) (offsetWidth S τ j) := by
  have hsub := rawFibre_subset_RealizedFibre (S := S) (r := r) (τ := τ) (j := j) (hr := hr) hr2
  have hcap : (RawFibre S r τ j hr).card ≤ cap (semProfile S) τ :=
    rawFibre_card_le_cap τ hr2
  apply lem_offsetwidth_of_injective S (semProfile S) τ j (RawFibre S r τ j hr)
    (fibreOffset S τ) ?_ ?_ hcap
  · intro x hx
    exact fibreOffset_mem_offsetSet (hsub hx)
  · intro x hx y hy hxy
    apply Nat.cast_injective (R := ℤ)
    unfold fibreOffset at hxy
    linarith

/-- A raw fibre has admissible type support. -/
theorem rawFibre_isType {S : NS} {r : ℕ} {τ : TypeVec S.q} {j : ℕ}
    {hr : r ≤ S.q} (hr2 : 2 ≤ r) {x : ℕ} (hx : x ∈ RawFibre S r τ j hr) :
    IsType S.q (semProfile S) τ := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hR : Paper12.TypeWindow.tauR τ = r := tauR_eq_of_mem_RawFibre hx
    rw [hR]
    exact hr2
  · have hR : Paper12.TypeWindow.tauR τ = r := tauR_eq_of_mem_RawFibre hx
    rw [hR]
    exact hr
  · intro u hu
    rw [← BLevel_card]
    by_contra hzero
    have hempty : BLevel S u = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (Nat.le_of_not_gt hzero))
    have htype := (mem_RawFibre.mp hx).2
    have hval : (τ u : ℕ) = symCount15 S u (repSym S.Pleft (r := r) x) :=
      (congrArg Fin.val (congrFun htype u)).symm
    have hmB := repSym_mem_Bset_general (mem_RawFibre.mp hx).1
    rw [hval, symCount15_eq_sum_BLevel _ hmB, hempty] at hu
    simp at hu

/-- Coarse and sharp windows of a raw canonical fibre. -/
theorem rawFibre_windows {S : NS} {r : ℕ} {τ : TypeVec S.q} {j : ℕ}
    {hr : r ≤ S.q} (hr2 : 2 ≤ r) {x : ℕ} (hx : x ∈ RawFibre S r τ j hr) :
    levelOK S.q τ j ∧ sharpLevelOK S τ j := by
  have hxG := (mem_RawFibre.mp hx).1
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j (Depth5Gen.mem_gStratum.mp hxG).1
  have hb := Paper11.LP.Core.gStratum_level_bounds (S := S) (by omega : 1 ≤ r) hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft r := (Depth5Gen.mem_gStratum.mp hxG).2.1
  let m : Sym ℕ r := repSym S.Pleft (r := r) x
  have hmB : ∀ a ∈ m, a ∈ Bset S := repSym_mem_Bset_general hxG
  have hR : tauR τ = (m : Multiset ℕ).card := by
    rw [show (m : Multiset ℕ).card = r from m.property]
    exact tauR_eq_of_mem_RawFibre hx
  have hS := levelSum_eq_tauS_of_RawFibre hx
  have hN := levelOneCount_eq_tauN1_of_RawFibre hr2 hx
  have hmcard : 2 ≤ (m : Multiset ℕ).card := by
    rw [show (m : Multiset ℕ).card = r from m.property]
    exact hr2
  exact ⟨realized_coarseWindow S τ (m : Multiset ℕ) hxX hb.2 hmB hmcard
      (repSym_symSum S.Pleft hxsum) hR hS hN,
    lem_sharpwindowtype S τ (m : Multiset ℕ) hxX hb.2 hmB hmcard
      (repSym_symSum S.Pleft hxsum) hR hS hN⟩

/-- Exact partition of every stratum into raw type fibres. -/
theorem sum_rawFibre_card (S : NS) {r j : ℕ} (hr : r ≤ S.q) :
    (∑ τ : TypeVec S.q, (RawFibre S r τ j hr).card) =
      Depth5Gen.gbeta S S.Pleft j r := by
  classical
  have hunion : Depth5Gen.gStratum S S.Pleft j r =
      (Finset.univ : Finset (TypeVec S.q)).biUnion (fun τ => RawFibre S r τ j hr) := by
    ext x
    constructor
    · intro hxG
      let τ := idxOfSym15 S hr (repSym S.Pleft (r := r) x)
      exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, mem_RawFibre.mpr ⟨hxG, rfl⟩⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨τ, -, hxτ⟩
      exact (mem_RawFibre.mp hxτ).1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (TypeVec S.q)) :
      Set (TypeVec S.q)) (fun τ => RawFibre S r τ j hr) := by
    intro τ _ τ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hne ((mem_RawFibre.mp hx).2.symm.trans (mem_RawFibre.mp hx').2)
  rw [← Finset.card_biUnion hdisj, ← hunion]
  rfl

/-- Canonical semantic LP variable. -/
def xOf (S : NS) (τ : TypeVec S.q) (j : ℕ) : ℚ := by
  classical
  exact if h : tauR τ ∈ Finset.Icc 2 S.q ∧ j ∈ Finset.Icc 2 S.q then
    ((RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp h.1).2).card : ℚ) else 0

/-- Evaluate `xOf` on its support. -/
theorem xOf_eq_raw {S : NS} {τ : TypeVec S.q} {j : ℕ}
    (hR : tauR τ ∈ Finset.Icc 2 S.q) (hj : j ∈ Finset.Icc 2 S.q) :
    xOf S τ j = ((RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hR).2).card : ℚ) := by
  classical
  unfold xOf
  rw [dif_pos ⟨hR, hj⟩]

/-- Fixed-length sums recover `gbeta`. -/
theorem sum_xOf_eq_gbeta (S : NS) {j r : ℕ}
    (hj : j ∈ Finset.Icc 2 S.q) (hr : r ∈ Finset.Icc 2 S.q) :
    (∑ τ : TypeVec S.q, if tauR τ = r then xOf S τ j else 0) =
      (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← sum_rawFibre_card S (Finset.mem_Icc.mp hr).2, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hτ : tauR τ = r
  · subst r
    rw [if_pos rfl, xOf_eq_raw (by simpa using hr) hj]
  · rw [if_neg hτ]
    have hempty : RawFibre S r τ j (Finset.mem_Icc.mp hr).2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hτ (tauR_eq_of_mem_RawFibre hx)
    simp [hempty]


/-- Nonnegativity of the canonical variables. -/
theorem xOf_nonneg (S : NS) (τ : TypeVec S.q) (j : ℕ) : 0 ≤ xOf S τ j := by
  classical
  unfold xOf
  split_ifs <;> positivity

/-- Vanishing outside the coarse window. -/
theorem xOf_eq_zero_of_not_coarse {S : NS} {τ : TypeVec S.q} {j : ℕ}
    (h : ¬(IsType S.q (semProfile S) τ ∧ levelOK S.q τ j)) : xOf S τ j = 0 := by
  classical
  by_cases hs : tauR τ ∈ Finset.Icc 2 S.q ∧ j ∈ Finset.Icc 2 S.q
  · rw [xOf_eq_raw hs.1 hs.2]
    have hempty : RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hs.1).2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply h
      exact ⟨rawFibre_isType (Finset.mem_Icc.mp hs.1).1 hx,
        (rawFibre_windows (Finset.mem_Icc.mp hs.1).1 hx).1⟩
    simp [hempty]
  · unfold xOf
    rw [dif_neg hs]

/-- Vanishing outside the sharp window. -/
theorem xOf_eq_zero_of_not_sharp {S : NS} {τ : TypeVec S.q} {j : ℕ}
    (h : ¬(IsType S.q (semProfile S) τ ∧ sharpLevelOK S τ j)) : xOf S τ j = 0 := by
  classical
  by_cases hs : tauR τ ∈ Finset.Icc 2 S.q ∧ j ∈ Finset.Icc 2 S.q
  · rw [xOf_eq_raw hs.1 hs.2]
    have hempty : RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hs.1).2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply h
      exact ⟨rawFibre_isType (Finset.mem_Icc.mp hs.1).1 hx,
        (rawFibre_windows (Finset.mem_Icc.mp hs.1).1 hx).2⟩
    simp [hempty]
  · unfold xOf
    rw [dif_neg hs]

/-- Distinct levels give disjoint raw fibres of one type. -/
theorem rawFibre_disjoint_level (S : NS) (τ : TypeVec S.q)
    (hR : tauR τ ∈ Finset.Icc 2 S.q) {j j' : ℕ} (hne : j ≠ j') :
    Disjoint (RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hR).2)
      (RawFibre S (tauR τ) τ j' (Finset.mem_Icc.mp hR).2) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxG := (mem_RawFibre.mp hx).1
  have hxG' := (mem_RawFibre.mp hx').1
  have hlev1 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.mem_gStratum.mp hxG).1)).2
  have hlev2 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j'
    (Depth5Gen.mem_gStratum.mp hxG').1)).2
  exact hne (Section5.inLevel_unique hlev1 hlev2)

/-- All level fibres of a fixed type. -/
def Xall (S : NS) (τ : TypeVec S.q) (hR : tauR τ ∈ Finset.Icc 2 S.q) : Finset ℕ :=
  (Finset.Icc 2 S.q).biUnion
    (fun j => RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hR).2)

/-- Cardinality of `Xall` is the sum of its level fibres. -/
theorem Xall_card (S : NS) (τ : TypeVec S.q) (hR : tauR τ ∈ Finset.Icc 2 S.q) :
    (Xall S τ hR).card = ∑ j ∈ Finset.Icc 2 S.q,
      (RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hR).2).card := by
  classical
  unfold Xall
  exact Finset.card_biUnion (by
    intro j _ j' _ hne
    exact rawFibre_disjoint_level S τ hR hne)

/-- Capacity of all canonical representatives of one type. -/
theorem Xall_card_le_cap (S : NS) (τ : TypeVec S.q)
    (hR : tauR τ ∈ Finset.Icc 2 S.q) :
    (Xall S τ hR).card ≤ cap (semProfile S) τ := by
  classical
  let f : ℕ → Sym ℕ (tauR τ) := repSym S.Pleft (r := tauR τ)
  have hinj : Set.InjOn f ↑(Xall S τ hR) := by
    intro x hx y hy hxy
    unfold Xall at hx hy
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases Finset.mem_biUnion.mp hy with ⟨j', hj', hyj⟩
    have hxsum : x ∈ Section5.sumExact S.Pleft (tauR τ) :=
      (Depth5Gen.mem_gStratum.mp (mem_RawFibre.mp hxj).1).2.1
    have hysum : y ∈ Section5.sumExact S.Pleft (tauR τ) :=
      (Depth5Gen.mem_gStratum.mp (mem_RawFibre.mp hyj).1).2.1
    change repSym S.Pleft (r := tauR τ) x = repSym S.Pleft (r := tauR τ) y at hxy
    calc
      x = Depth5Bands.symSum (repSym S.Pleft (r := tauR τ) x) :=
        (repSym_symSum S.Pleft hxsum).symm
      _ = Depth5Bands.symSum (repSym S.Pleft (r := tauR τ) y) := by rw [hxy]
      _ = y := repSym_symSum S.Pleft hysum
  have hcard : ((Xall S τ hR).image f).card = (Xall S τ hR).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply cap_card_le15 S τ (Finset.mem_Icc.mp hR).2
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    unfold Xall at hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    exact repSym_mem_Bset_general (mem_RawFibre.mp hxj).1
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    unfold Xall at hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    exact (mem_RawFibre.mp hxj).2

/-- Type-capacity inequality summed over all levels. -/
theorem xOf_cap (S : NS) (τ : TypeVec S.q) (htype : IsType S.q (semProfile S) τ) :
    (∑ j ∈ Finset.Icc 2 S.q, xOf S τ j) ≤ (cap (semProfile S) τ : ℚ) := by
  classical
  have hR : tauR τ ∈ Finset.Icc 2 S.q := Finset.mem_Icc.mpr ⟨htype.1, htype.2.1⟩
  have hsum : (∑ j ∈ Finset.Icc 2 S.q, xOf S τ j) = ((Xall S τ hR).card : ℚ) := by
    calc
      (∑ j ∈ Finset.Icc 2 S.q, xOf S τ j) =
          ∑ j ∈ Finset.Icc 2 S.q,
            ((RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hR).2).card : ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact xOf_eq_raw hR hj
      _ = ((∑ j ∈ Finset.Icc 2 S.q,
          (RawFibre S (tauR τ) τ j (Finset.mem_Icc.mp hR).2).card : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
      _ = ((Xall S τ hR).card : ℚ) := by rw [Xall_card]
  rw [hsum, Nat.cast_le]
  exact Xall_card_le_cap S τ hR


/-- Degree capacity of all types of a fixed length. -/
theorem xOf_rsum (S : NS) {r : ℕ} (hr : r ∈ Finset.Icc 2 S.q) :
    (∑ τ : TypeVec S.q, if tauR τ = r then
      (∑ j ∈ Finset.Icc 2 S.q, xOf S τ j) else 0) ≤
      (Nat.choose (S.Pleft.card + r - 2) r : ℚ) := by
  classical
  have hq2 : 2 ≤ S.q := (Finset.mem_Icc.mp hr).1.trans (Finset.mem_Icc.mp hr).2
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  have hswap : (∑ τ : TypeVec S.q, if tauR τ = r then
      (∑ j ∈ Finset.Icc 2 S.q, xOf S τ j) else 0) =
      ∑ j ∈ Finset.Icc 2 S.q, ∑ τ : TypeVec S.q,
        if tauR τ = r then xOf S τ j else 0 := by
    calc
      _ = ∑ τ : TypeVec S.q, ∑ j ∈ Finset.Icc 2 S.q,
          if tauR τ = r then xOf S τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hτ : tauR τ = r <;> simp [hτ]
      _ = _ := Finset.sum_comm
  rw [hswap]
  have hgb : (∑ j ∈ Finset.Icc 2 S.q, ∑ τ : TypeVec S.q,
      if tauR τ = r then xOf S τ j else 0) =
      ∑ j ∈ Finset.Icc 2 S.q, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_eq_gbeta S hj hr
  rw [hgb]
  have hsumg : (∑ j ∈ Finset.Icc 2 S.q, Depth5Gen.gbeta S S.Pleft j r) =
      GeneralProfileBands.gT S r := by
    unfold GeneralProfileBands.gT
    symm
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨(Finset.mem_Icc.mp hr).1.trans hj.1, hj.2⟩
    · intro j hj2 hjnot
      rw [Finset.mem_Icc] at hj2
      have hjr : j < r := by
        by_contra hge
        apply hjnot
        rw [Finset.mem_Icc]
        exact ⟨by omega, hj2.2⟩
      exact Paper11.LP.Core.gbeta_eq_zero_of_lt_level_sem hr1 hjr
  rw [← Nat.cast_sum, hsumg]
  exact_mod_cast GeneralProfileBands.sum_gbeta_le_choose_gen S hq2 hr1

/-- Summing all types at one level recovers the decomposable `bLevel`. -/
theorem sum_xOf_level (S : NS) {j : ℕ} (hj : j ∈ Finset.Icc 2 S.q) :
    (∑ τ : TypeVec S.q, xOf S τ j) = (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  have h1 : (∑ τ : TypeVec S.q, xOf S τ j) =
      ∑ τ : TypeVec S.q, ∑ r ∈ Finset.Icc 2 S.q,
        if tauR τ = r then xOf S τ j else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hvalid : tauR τ ∈ Finset.Icc 2 S.q
    · rw [Finset.sum_eq_single (tauR τ)]
      · simp
      · intro r _ hne
        rw [if_neg (Ne.symm hne)]
      · intro hnot
        exact False.elim (hnot hvalid)
    · have hz : xOf S τ j = 0 := by
        unfold xOf
        rw [dif_neg (fun h => hvalid h.1)]
      simp [hz, hvalid]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ Finset.Icc 2 S.q, ∑ τ : TypeVec S.q,
      if tauR τ = r then xOf S τ j else 0) =
      ∑ r ∈ Finset.Icc 2 S.q, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact sum_xOf_eq_gbeta S hj hr
  rw [h2, ← Nat.cast_sum]
  congr 1
  unfold GeneralProfileBands.bLevel
  symm
  apply Finset.sum_subset
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (Finset.mem_Icc.mp hj).2⟩
  · intro r hrq hrnot
    rw [Finset.mem_Icc] at hrq
    have hnotj : ¬ r ≤ j := by
      intro hle
      apply hrnot
      exact Finset.mem_Icc.mpr ⟨hrq.1, hle⟩
    have hjr : j < r := by omega
    exact Paper11.LP.Core.gbeta_eq_zero_of_lt_level_sem (by omega) hjr

/-- Correct decomposable-count RHS: `α_j-p_j` below the top and `α_q` at
level `q`.  The supply vector used in `cap` remains separate. -/
def semanticDecomp (S : NS) (u : Fin (S.q - 1)) : ℕ :=
  if u.1 + 2 = S.q then S.alpha S.q else S.alpha (u.1 + 2) - S.p (u.1 + 2)

/-- Exact level equations for the canonical variables. -/
theorem sum_xOf_level_eq_semanticDecomp (S : NS) (u : Fin (S.q - 1)) :
    (∑ τ : TypeVec S.q, xOf S τ (u.1 + 2)) = (semanticDecomp S u : ℚ) := by
  have hj : u.1 + 2 ∈ Finset.Icc 2 S.q := by
    rw [Finset.mem_Icc]
    omega
  rw [sum_xOf_level S hj]
  unfold semanticDecomp
  split_ifs with hq
  · rw [hq, GeneralProfileBands.alpha_q_eq_bLevel (S := S) (by omega : 2 ≤ S.q)]
  · have hlt : u.1 + 2 < S.q := by omega
    have hα := GeneralProfileBands.alpha_eq_p_add_bLevel (S := S) (by omega : 2 ≤ S.q)
      (by omega : 2 ≤ u.1 + 2) hlt
    exact_mod_cast (by omega : GeneralProfileBands.bLevel S (u.1 + 2) =
      S.alpha (u.1 + 2) - S.p (u.1 + 2))


/-- The degree-one profile band equals the general semantic band. -/
theorem bandOne_semProfile (S : NS) {w : ℕ} (hq : 2 ≤ S.q) (hw : 1 ≤ w) :
    bandOne S.q (semProfile S) w = (GeneralProfileBands.gBand S w 1 : ℚ) := by
  classical
  let M := min w (S.q - 1)
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMq : M ≤ S.q - 1 := min_le_right _ _
  have hsum : (∑ u : Fin S.q, if u.1 + 1 ≤ M then (semProfile S u : ℚ) else 0) =
      ∑ j ∈ Finset.Icc 1 M, (S.p j : ℚ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun u _ => u.1 + 1)
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_Icc]
      exact ⟨by omega, hu.2⟩
    · intro u _ v _ huv
      apply Fin.ext
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hjq : j < S.q := by omega
      let u : Fin S.q := ⟨j - 1, by omega⟩
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp [u]; omega⟩
      · dsimp [u]
        omega
    · intro u hu
      rw [Finset.mem_filter] at hu
      have huq : u.1 + 1 < S.q := by omega
      simp [semProfile, Paper12.TypeWindow.pOf, huq]
  rw [GeneralProfileBands.gBand_one_eq S hq hw]
  have hpos : 1 ≤ ∑ j ∈ Finset.Icc 1 M, S.p j := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 M := by rw [Finset.mem_Icc]; omega
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (S.p j)) hmem
    exact (GeneralProfileBands.p_one_pos (S := S)).trans hle
  rw [show min (S.q - 1) w = M from min_comm _ _]
  rw [Nat.cast_sub hpos, Nat.cast_sum, Nat.cast_one]
  change (∑ u : Fin S.q, if u.1 + 1 ≤ M then (semProfile S u : ℚ) else 0) - 1 = _
  exact congrArg (fun z : ℚ => z - 1) hsum

/-- Every condensed band of the canonical vector is the semantic `gBand`. -/
theorem bandWindow_eq_gBand (S : NS) (window : TypeVec S.q → ℕ → Prop)
    (hzero : ∀ τ j, ¬(IsType S.q (semProfile S) τ ∧ window τ j) → xOf S τ j = 0)
    (hq : 2 ≤ S.q) {r w : ℕ} (hr : r = 1 ∨ r ∈ Finset.Icc 2 S.q) (hw : 1 ≤ w) :
    bandWindow S.q (semProfile S) window (xOf S) r w =
      (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  by_cases hr1 : r = 1
  · subst r
    simp only [bandWindow, if_pos rfl]
    exact bandOne_semProfile S hq hw
  · have hrIcc : r ∈ Finset.Icc 2 S.q := hr.resolve_left hr1
    simp only [bandWindow, if_neg hr1]
    rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by have := (Finset.mem_Icc.mp hrIcc).1; omega) hw]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjIcc : j ∈ Finset.Icc 2 S.q := by
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨(Finset.mem_Icc.mp hrIcc).1.trans hj.1,
        le_trans hj.2 (min_le_left _ _)⟩
    unfold betaWindow
    calc
      (∑ τ : TypeVec S.q, if tauR τ = r ∧ window τ j then xOf S τ j else 0) =
          ∑ τ : TypeVec S.q, if tauR τ = r then xOf S τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hcond : tauR τ = r ∧ window τ j
        · simp [hcond]
        · by_cases hτ : tauR τ = r
          · have hwin : ¬window τ j := by
              intro hw'
              exact hcond ⟨hτ, hw'⟩
            have hz := hzero τ j (by
              intro h
              exact hwin h.2)
            simp [hcond, hτ, hz]
          · simp [hτ]
      _ = (Depth5Gen.gbeta S S.Pleft j r : ℚ) := sum_xOf_eq_gbeta S hjIcc hrIcc

/-- `lem:lpmacaulay` for any window sound for the canonical vector. -/
theorem lem_lpmacaulay (S : NS) (window : TypeVec S.q → ℕ → Prop)
    (hzero : ∀ τ j, ¬(IsType S.q (semProfile S) τ ∧ window τ j) → xOf S τ j = 0) :
    MacaulayFeasible S.q (semProfile S) window (xOf S) := by
  intro w hw r hr
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  have hrI := Finset.mem_Icc.mp hr
  have hq2 : 2 ≤ S.q := by omega
  have hmac := GeneralProfileBands.gBandMacaulay S hq2 (w := w) (r := r) hr1 hw1
  have hprev : r - 1 = 1 ∨ r - 1 ∈ Finset.Icc 2 S.q := by
    by_cases hr2 : r = 2
    · exact Or.inl (by omega)
    · exact Or.inr (by rw [Finset.mem_Icc] at hr ⊢; omega)
  rw [bandWindow_eq_gBand S window hzero hq2 (Or.inr hr) hw1,
    bandWindow_eq_gBand S window hzero hq2 hprev hw1,
    bandOne_semProfile S hq2 hw1]
  have hcast : (r : ℚ) * (GeneralProfileBands.gBand S w r : ℚ) ≤
      ((GeneralProfileBands.gBand S w 1 + r - 1 : ℕ) : ℚ) *
        (GeneralProfileBands.gBand S w (r - 1) : ℚ) := by
    exact_mod_cast hmac
  have hpos : 1 ≤ GeneralProfileBands.gBand S w 1 + r := by omega
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one] using hcast

/-- `lem:lpfeasible` for any window sound for the canonical vector. -/
theorem lem_lpfeasible (S : NS) (window : TypeVec S.q → ℕ → Prop)
    (hzero : ∀ τ j, ¬(IsType S.q (semProfile S) τ ∧ window τ j) → xOf S τ j = 0) :
    PrimalFeasible S.q (semProfile S) S.Pleft.card (semanticDecomp S) window (xOf S) := by
  refine ⟨xOf_nonneg S, hzero, xOf_cap S, sum_xOf_level_eq_semanticDecomp S, ?_⟩
  intro r hr
  exact xOf_rsum S hr

/-- Full coarse-window semantic feasibility. -/
theorem coarse_LPFeasible (S : NS) :
    LPFeasible S.q (semProfile S) S.Pleft.card (semanticDecomp S)
      (levelOK S.q) (xOf S) := by
  refine ⟨?_, ?_⟩
  · apply lem_lpfeasible
    intro τ j h
    exact xOf_eq_zero_of_not_coarse h
  · apply lem_lpmacaulay
    intro τ j h
    exact xOf_eq_zero_of_not_coarse h

/-- Full sharp-window semantic feasibility, the general soundness part of
`prop:sharpLP`. -/
theorem sharp_LPFeasible (S : NS) :
    LPFeasible S.q (semProfile S) S.Pleft.card (semanticDecomp S)
      (sharpLevelOK S) (xOf S) := by
  refine ⟨?_, ?_⟩
  · apply lem_lpfeasible
    intro τ j h
    exact xOf_eq_zero_of_not_sharp h
  · apply lem_lpmacaulay
    intro τ j h
    exact xOf_eq_zero_of_not_sharp h

/-- Per-variable offset-width inequality for the canonical vector. -/
theorem xOf_le_width (S : NS) (τ : TypeVec S.q) (j : ℕ)
    (htype : IsType S.q (semProfile S) τ) (hj : j ∈ Finset.Icc 2 S.q) :
    xOf S τ j ≤ (min (cap (semProfile S) τ) (offsetWidth S τ j) : ℕ) := by
  have hR : tauR τ ∈ Finset.Icc 2 S.q := Finset.mem_Icc.mpr ⟨htype.1, htype.2.1⟩
  rw [xOf_eq_raw hR hj]
  exact_mod_cast rawFibre_card_le_min τ (Finset.mem_Icc.mp hR).1

/-- Sharp feasibility together with every offset-width row, the general
soundness part of `prop:widthLP`. -/
theorem width_LPFeasible (S : NS) :
    LPFeasible S.q (semProfile S) S.Pleft.card (semanticDecomp S)
      (sharpLevelOK S) (xOf S) ∧
    ∀ τ j, IsType S.q (semProfile S) τ → j ∈ Finset.Icc 2 S.q →
      xOf S τ j ≤ (min (cap (semProfile S) τ) (offsetWidth S τ j) : ℕ) :=
  ⟨sharp_LPFeasible S, xOf_le_width S⟩

end

end NumericalSemigroup.Paper15.LP

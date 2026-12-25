import NSFormal.Core

/-!
# Pseudo-Frobenius numbers and the `[0, F]` duality

On top of the shared `NSFormal.Core` definitions this module develops the
pseudo-Frobenius and `[0, F]` duality facts.

Main results:

* `mem_PF_iff`, `PF_subset_range_cond`, `cond_sub_one_mem_PF`,
  `frob_toNat_mem_PF`, `ptype_pos`;
* `mem_Dset_iff`, `not_mem_Dset_cond_sub_one`;
* `card_Dset_add_two_card_L` and `card_Dset_eq_d` (`|D_set| = d`);
* `cond_eq_two_card_L_add_d` (`c = 2|L| + d`);
* `PF_diff_cond_sub_one_subset_Dset`;
* `card_Dset_diff_PF_eq_delta`, `delta_nonneg`, `delta_eq_card_Dset_diff_PF`;
* `d_eq_ptype_sub_one_add_delta` (`d = t - 1 + δ`);
* `W_eq_embDim_sub_two_mul_card_L_sub_d` (`W = (e - 2)|L| - d`).
-/

namespace NSFormal

open AddSubmonoid

variable (S : AddSubmonoid ℕ)

/-! ## Pseudo-Frobenius numbers -/

theorem mem_PF_iff (x : ℕ) :
    x ∈ PF S ↔ x < cond S ∧ IsPseudoFrobenius S x := by
  classical
  simp only [PF, Finset.mem_filter, Finset.mem_range]

theorem PF_subset_range_cond : PF S ⊆ Finset.range (cond S) := by
  intro x hx
  exact Finset.mem_range.mpr ((mem_PF_iff S x).mp hx).1

theorem mem_PF_imp_lt_cond {x : ℕ} (hx : x ∈ PF S) : x < cond S :=
  (mem_PF_iff S x).mp hx |>.1

theorem mem_PF_imp_notMem {x : ℕ} (hx : x ∈ PF S) : x ∉ S :=
  ((mem_PF_iff S x).mp hx).2.1

theorem mem_PF_imp_mem_gaps {x : ℕ} (hx : x ∈ PF S) : x ∈ gaps S :=
  mem_PF_imp_notMem S hx

private theorem mem_L_iff_aux (x : ℕ) : x ∈ L S ↔ x < cond S ∧ x ∈ S := by
  classical
  simp only [L, Finset.mem_filter, Finset.mem_range]

private theorem cond_pos_aux (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) : 0 < cond S := by
  unfold cond
  exact Nat.pos_of_ne_zero fun h =>
    hproper ((AddSubmonoid.numericalConductor_eq_zero_iff hS).mp h)

/-! Elementary `ℕ` arithmetic helpers for the reflection `x ↦ c - 1 - x`; kept private. -/

private theorem nat_sub_one_add_one {c : ℕ} (hc : 0 < c) : c - 1 + 1 = c :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt hc)

private theorem nat_sub_one_lt {c : ℕ} (hc : 0 < c) : c - 1 < c :=
  Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hc)

private theorem nat_sub_one_sub_lt {c x : ℕ} (hx : x < c) : c - 1 - x < c :=
  Nat.lt_of_le_of_lt (Nat.sub_le (c - 1) x) (Nat.sub_one_lt_of_lt hx)

private theorem nat_sub_one_reflect {c x : ℕ} (hx : x < c) :
    c - 1 - (c - 1 - x) = x :=
  Nat.sub_sub_self (Nat.le_sub_one_of_lt hx)

private theorem nat_add_sub_one_cancel {c x : ℕ} (hx : x < c) :
    x + (c - 1 - x) = c - 1 :=
  Nat.add_sub_cancel' (Nat.le_sub_one_of_lt hx)

theorem cond_sub_one_notMem (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    cond S - 1 ∉ S := by
  change S.numericalConductor - 1 ∉ S
  intro hmem
  have hpos : 0 < S.numericalConductor := cond_pos_aux S hS hproper
  have hle : S.numericalConductor ≤ S.numericalConductor - 1 := by
    apply (AddSubmonoid.numericalConductor_le_iff hS).mpr
    intro n hn
    by_cases h : n = S.numericalConductor - 1
    · rw [h]
      exact hmem
    · have hnlt : S.numericalConductor - 1 < n :=
        Nat.lt_of_le_of_ne hn (Ne.symm h)
      have hsucc : S.numericalConductor - 1 + 1 ≤ n := Nat.succ_le_of_lt hnlt
      rw [nat_sub_one_add_one hpos] at hsucc
      exact AddSubmonoid.mem_of_numericalConductor_le hS hsucc
  exact (Nat.not_le_of_gt (nat_sub_one_lt hpos)) hle

theorem cond_sub_one_mem_PF (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    cond S - 1 ∈ PF S := by
  rw [mem_PF_iff]
  have hpos : 0 < cond S := cond_pos_aux S hS hproper
  refine ⟨nat_sub_one_lt hpos, cond_sub_one_notMem S hS hproper, ?_⟩
  intro s hs hsPos
  apply AddSubmonoid.mem_of_numericalConductor_le hS
  unfold cond at hpos ⊢
  have hc : S.numericalConductor - 1 + 1 = S.numericalConductor :=
    nat_sub_one_add_one hpos
  have hs1 : 1 ≤ s := hsPos
  have hle : S.numericalConductor - 1 + 1 ≤ S.numericalConductor - 1 + s :=
    Nat.add_le_add_left hs1 (S.numericalConductor - 1)
  rw [hc] at hle
  exact hle

theorem frob_toNat_eq_cond_sub_one (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    (frob S).toNat = cond S - 1 := by
  unfold frob
  change (((S.numericalConductor : ℤ) - 1).toNat) = S.numericalConductor - 1
  have hpos : 0 < S.numericalConductor := cond_pos_aux S hS hproper
  have hcNat : S.numericalConductor - 1 + 1 = S.numericalConductor :=
    nat_sub_one_add_one hpos
  have hcZ : ((S.numericalConductor - 1 : ℕ) : ℤ) + 1 =
      (S.numericalConductor : ℤ) := by
    exact_mod_cast hcNat
  have hcast : ((S.numericalConductor : ℤ) - 1) =
      ((S.numericalConductor - 1 : ℕ) : ℤ) := by
    rw [← hcZ, add_sub_cancel_right]
  rw [hcast, Int.toNat_natCast]

theorem frob_toNat_mem_PF (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    (frob S).toNat ∈ PF S := by
  rw [frob_toNat_eq_cond_sub_one S hS hproper]
  exact cond_sub_one_mem_PF S hS hproper

theorem ptype_eq_card : ptype S = (PF S).card := rfl

theorem ptype_pos (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) : 0 < ptype S := by
  rw [ptype_eq_card]
  exact Finset.card_pos.mpr ⟨cond S - 1, cond_sub_one_mem_PF S hS hproper⟩

theorem ptype_le_genus (hS : S.IsNumericalSemigroup) : ptype S ≤ genus S := by
  classical
  let G : Finset ℕ := (Finset.range (cond S)).filter (fun x => ¬ x ∈ S)
  have hG : G.card = genus S := by
    have hfin : (gaps S).Finite := hS
    have heq : G = hfin.toFinset := by
      ext x
      dsimp only [G]
      rw [Finset.mem_filter, Finset.mem_range, Set.Finite.mem_toFinset]
      constructor
      · intro hx
        exact hx.2
      · intro hxns
        refine ⟨?_, hxns⟩
        by_contra hnotlt
        have hge : cond S ≤ x := Nat.le_of_not_lt hnotlt
        exact hxns (AddSubmonoid.mem_of_numericalConductor_le hS hge)
    rw [heq]
    unfold genus gaps at hfin ⊢
    exact (Set.ncard_eq_toFinset_card (S.numericalGaps) hfin).symm
  have hsub : PF S ⊆ G := by
    intro x hx
    rcases (mem_PF_iff S x).mp hx with ⟨hxlt, hxns, _⟩
    dsimp only [G]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hxns⟩
  have hcard := Finset.card_le_card hsub
  rw [hG] at hcard
  rw [ptype_eq_card]
  exact hcard

/-! ## The both-gap set `D_set` -/

theorem mem_Dset_iff (x : ℕ) :
    x ∈ Dset S ↔ x < cond S ∧ x ∉ S ∧ cond S - 1 - x ∉ S := by
  classical
  simp only [Dset, Finset.mem_filter, Finset.mem_range]

theorem Dset_subset_range_cond : Dset S ⊆ Finset.range (cond S) := by
  intro x hx
  exact Finset.mem_range.mpr ((mem_Dset_iff S x).mp hx).1

theorem mem_Dset_imp_lt_cond {x : ℕ} (hx : x ∈ Dset S) : x < cond S :=
  (mem_Dset_iff S x).mp hx |>.1

theorem mem_Dset_imp_notMem {x : ℕ} (hx : x ∈ Dset S) : x ∉ S :=
  ((mem_Dset_iff S x).mp hx).2.1

theorem not_mem_Dset_cond_sub_one : cond S - 1 ∉ Dset S := by
  intro hx
  have hzero := ((mem_Dset_iff S (cond S - 1)).mp hx).2.2
  rw [Nat.sub_self] at hzero
  exact hzero S.zero_mem

/-- The reflection `x ↦ c - 1 - x` sends the left part `L` injectively into the
finite gap set below the conductor, and `D_set` is its complement there. -/
theorem card_Dset_add_two_card_L (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    (Dset S).card + 2 * (L S).card = cond S := by
  classical
  let B : Finset ℕ := (Finset.range (cond S)).filter (fun x => ¬ x ∈ S)
  let f : ℕ → ℕ := fun x => cond S - 1 - x
  let I : Finset ℕ := (L S).image f

  have hLfilter : (Finset.range (cond S)).filter (fun x => x ∈ S) = L S := by
    unfold L
    rfl

  have hsplit : (L S).card + B.card = cond S := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (cond S))
      (p := fun x => x ∈ S)
    rw [hLfilter, Finset.card_range] at h
    exact h

  have hIcard : I.card = (L S).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxlt : x < cond S := ((mem_L_iff_aux S x).mp hx).1
    have hylt : y < cond S := ((mem_L_iff_aux S y).mp hy).1
    dsimp [f] at hxy
    calc
      x = cond S - 1 - (cond S - 1 - x) := (nat_sub_one_reflect hxlt).symm
      _ = cond S - 1 - (cond S - 1 - y) := by rw [hxy]
      _ = y := nat_sub_one_reflect hylt

  have hI_subset_B : I ⊆ B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxL, rfl⟩
    have hxinfo := (mem_L_iff_aux S x).mp hxL
    rcases hxinfo with ⟨hxlt, hxmem⟩
    have hfxlt : cond S - 1 - x < cond S := nat_sub_one_sub_lt hxlt
    have hfxnotMem : cond S - 1 - x ∉ S := by
      intro hfxmem
      have hsum : x + (cond S - 1 - x) = cond S - 1 := nat_add_sub_one_cancel hxlt
      have hFmem : cond S - 1 ∈ S := by
        rw [← hsum]
        exact S.add_mem hxmem hfxmem
      exact cond_sub_one_notMem S hS hproper hFmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfxlt, hfxnotMem⟩

  have hDset : Dset S = B \ I := by
    ext x
    constructor
    · intro hx
      have hxinfo := (mem_Dset_iff S x).mp hx
      rcases hxinfo with ⟨hxlt, hxns, hfxns⟩
      have hxB : x ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hxns⟩
      refine Finset.mem_sdiff.mpr ⟨hxB, ?_⟩
      intro hxI
      rcases Finset.mem_image.mp hxI with ⟨y, hyL, hy_eq⟩
      have hylt : y < cond S := ((mem_L_iff_aux S y).mp hyL).1
      have hy_mem : y ∈ S := ((mem_L_iff_aux S y).mp hyL).2
      have hfx : f x = y := by
        dsimp [f]
        rw [← hy_eq]
        exact nat_sub_one_reflect hylt
      exact hfxns (by
        rw [show cond S - 1 - x = y from hfx]
        exact hy_mem)
    · intro hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxnotI⟩
      rcases Finset.mem_filter.mp hxB with ⟨hxR, hxns⟩
      have hxlt : x < cond S := Finset.mem_range.mp hxR
      refine (mem_Dset_iff S x).mpr ⟨hxlt, hxns, ?_⟩
      intro hfxmem
      have hfxlt : cond S - 1 - x < cond S := nat_sub_one_sub_lt hxlt
      have hfxL : cond S - 1 - x ∈ L S :=
        (mem_L_iff_aux S (cond S - 1 - x)).mpr ⟨hfxlt, hfxmem⟩
      have hxI : x ∈ I := by
        apply Finset.mem_image.mpr
        refine ⟨cond S - 1 - x, hfxL, ?_⟩
        dsimp [f]
        exact nat_sub_one_reflect hxlt
      exact hxnotI hxI

  have hI_le_B : (L S).card ≤ B.card := by
    rw [← hIcard]
    exact Finset.card_le_card hI_subset_B

  have hDstep1 : (Dset S).card + (L S).card = B.card := by
    rw [hDset, Finset.card_sdiff_of_subset hI_subset_B, hIcard]
    exact Nat.sub_add_cancel hI_le_B

  calc
    (Dset S).card + 2 * (L S).card
        = ((Dset S).card + (L S).card) + (L S).card := by
          rw [two_mul, ← Nat.add_assoc]
    _ = B.card + (L S).card := by rw [hDstep1]
    _ = (L S).card + B.card := Nat.add_comm _ _
    _ = cond S := hsplit

theorem card_Dset_eq_d (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    ((Dset S).card : ℤ) = d S := by
  have h := card_Dset_add_two_card_L S hS hproper
  have hcast : ((Dset S).card : ℤ) + 2 * ((L S).card : ℤ) = (cond S : ℤ) := by
    exact_mod_cast h
  unfold d
  calc
    ((Dset S).card : ℤ)
        = ((Dset S).card : ℤ) + 2 * ((L S).card : ℤ) -
            2 * ((L S).card : ℤ) := by
          rw [add_sub_cancel_right]
    _ = (cond S : ℤ) - 2 * ((L S).card : ℤ) := by rw [hcast]

theorem d_eq_card_Dset (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    d S = ((Dset S).card : ℤ) :=
  (card_Dset_eq_d S hS hproper).symm

theorem d_add_two_card_L (S : AddSubmonoid ℕ) :
    d S + 2 * ((L S).card : ℤ) = (cond S : ℤ) := by
  unfold d
  ring

theorem cond_eq_two_card_L_add_d (S : AddSubmonoid ℕ) :
    (cond S : ℤ) = 2 * ((L S).card : ℤ) + d S := by
  unfold d
  ring

/-! ## Pseudo-Frobenius numbers inside `D_set` and the defect `δ` -/

theorem mem_Dset_of_mem_PF_of_ne (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    {x : ℕ} (hxPF : x ∈ PF S) (hxne : x ≠ cond S - 1) : x ∈ Dset S := by
  have hxinfo := (mem_PF_iff S x).mp hxPF
  rcases hxinfo with ⟨hxlt, hxns, hxadd⟩
  refine (mem_Dset_iff S x).mpr ⟨hxlt, hxns, ?_⟩
  intro hfxmem
  have hxle : x ≤ cond S - 1 := Nat.le_sub_one_of_lt hxlt
  have hxltF : x < cond S - 1 := Nat.lt_of_le_of_ne hxle hxne
  have hfxpos : 0 < cond S - 1 - x := Nat.sub_pos_of_lt hxltF
  have hsum : x + (cond S - 1 - x) = cond S - 1 :=
    Nat.add_sub_cancel' (Nat.le_of_lt hxltF)
  have hFmem : cond S - 1 ∈ S := by
    rw [← hsum]
    exact hxadd (cond S - 1 - x) hfxmem hfxpos
  exact cond_sub_one_notMem S hS hproper hFmem

theorem PF_diff_cond_sub_one_subset_Dset (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : PF S \ {cond S - 1} ⊆ Dset S := by
  intro x hx
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
  exact mem_Dset_of_mem_PF_of_ne S hS hproper hx.1 hx.2

theorem PF_diff_frob_toNat_subset_Dset (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : PF S \ {(frob S).toNat} ⊆ Dset S := by
  rw [frob_toNat_eq_cond_sub_one S hS hproper]
  exact PF_diff_cond_sub_one_subset_Dset S hS hproper

theorem inter_Dset_PF_eq (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    Dset S ∩ PF S = PF S \ {cond S - 1} := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_inter] at hx
    refine Finset.mem_sdiff.mpr ⟨hx.2, ?_⟩
    intro hxsing
    rw [Finset.mem_singleton] at hxsing
    rw [hxsing] at hx
    exact not_mem_Dset_cond_sub_one S hx.1
  · intro hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    exact Finset.mem_inter.mpr ⟨
      mem_Dset_of_mem_PF_of_ne S hS hproper hx.1 hx.2, hx.1⟩

theorem card_Dset_diff_PF_eq_delta (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    ((Dset S \ PF S).card : ℤ) = delta S := by
  have hFmem : cond S - 1 ∈ PF S := cond_sub_one_mem_PF S hS hproper
  have hPpos : 0 < (PF S).card := Finset.card_pos.mpr ⟨cond S - 1, hFmem⟩
  have hPle : 1 ≤ (PF S).card := hPpos
  have hcardinter : (Dset S ∩ PF S).card = (PF S).card - 1 := by
    rw [inter_Dset_PF_eq S hS hproper, Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_of_mem hFmem
  have hsplit : (Dset S \ PF S).card + (Dset S ∩ PF S).card = (Dset S).card :=
    Finset.card_sdiff_add_card_inter (Dset S) (PF S)
  rw [hcardinter] at hsplit
  have hsplitZ :
      ((Dset S \ PF S).card : ℤ) + (((PF S).card - 1 : ℕ) : ℤ) = ((Dset S).card : ℤ) := by
    exact_mod_cast hsplit
  have hsubcast : (((PF S).card - 1 : ℕ) : ℤ) = ((PF S).card : ℤ) - 1 := by
    exact Nat.cast_sub hPle
  rw [hsubcast] at hsplitZ
  rw [card_Dset_eq_d S hS hproper] at hsplitZ
  have hptype : ((PF S).card : ℤ) = (ptype S : ℤ) := by
    rw [ptype_eq_card]
  rw [hptype] at hsplitZ
  unfold delta
  calc
    ((Dset S \ PF S).card : ℤ)
        = ((Dset S \ PF S).card : ℤ) + ((ptype S : ℤ) - 1) -
            ((ptype S : ℤ) - 1) := by
          rw [add_sub_cancel_right]
    _ = d S - ((ptype S : ℤ) - 1) := by rw [hsplitZ]

theorem delta_eq_card_Dset_diff_PF (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    delta S = ((Dset S \ PF S).card : ℤ) :=
  (card_Dset_diff_PF_eq_delta S hS hproper).symm

theorem delta_nonneg (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) : 0 ≤ delta S := by
  rw [delta_eq_card_Dset_diff_PF S hS hproper]
  exact Int.natCast_nonneg _

theorem d_eq_ptype_sub_one_add_delta (S : AddSubmonoid ℕ) :
    d S = (ptype S : ℤ) - 1 + delta S := by
  unfold delta
  ring

theorem W_eq_embDim_sub_two_mul_card_L_sub_d (S : AddSubmonoid ℕ) :
    W S = ((embDim S : ℤ) - 2) * ((L S).card : ℤ) - d S := by
  unfold W d
  ring

end NSFormal

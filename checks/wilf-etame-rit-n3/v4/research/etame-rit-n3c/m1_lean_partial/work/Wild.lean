import RITBase

set_option linter.all false
noncomputable section

/-! # Minimal-wild deletion lemma (Lemma 5.1 of the n3b report), formalized -/

def pdeg (u : P3) : ℕ := u.x + u.y + u.z

lemma pdeg_pos_of_ne_zero {u : P3} (hu : u ≠ pzero) : 1 ≤ pdeg u := by
  by_contra h
  apply hu
  unfold pdeg at h
  apply P3.ext' <;> (simp [pzero]; omega)

lemma pdeg_padd (u v : P3) : pdeg (padd u v) = pdeg u + pdeg v := by
  simp [pdeg, padd]; omega

def Wild (X : Finset P3) : Prop := margin X < 0

def MinimalWild (X : Finset P3) : Prop :=
  IsDivset X ∧ Wild X ∧
    ∀ Y : Finset P3, IsDivset Y → Y ⊂ X → ¬ Wild Y

/-! ## Monotonicity of `vm` under subsets -/

def LoopyMatching.mono {Y X : Finset P3} (hYX : Y ⊆ X) (M : LoopyMatching Y) :
    LoopyMatching X where
  S := M.S
  partner := M.partner
  hS := fun u hu => hYX (M.hS u hu)
  hS0 := M.hS0
  hpartner := M.hpartner
  hinvol := M.hinvol
  hsum := fun u hu => hYX (M.hsum u hu)

lemma vm_mono {Y X : Finset P3} (hYX : Y ⊆ X) : vm Y ≤ vm X := by
  apply vm_le_of_forall
  intro M
  exact le_vm (M.mono hYX)

lemma isDivset_erase_corner {X : Finset P3} (hX : IsDivset X) {w : P3}
    (hw : w ∈ corners X) : IsDivset (X.erase w) := by
  obtain ⟨hwX, hw0, hwmax⟩ := mem_corners.mp hw
  refine ⟨Finset.mem_erase.mpr ⟨fun h => hw0 h.symm, hX.1⟩, ?_⟩
  intro u hu v hle
  obtain ⟨huw, huX⟩ := Finset.mem_erase.mp hu
  refine Finset.mem_erase.mpr ⟨?_, hX.2 u huX v hle⟩
  intro hvw
  subst hvw
  exact huw (hwmax u huX hle)

lemma erase_ssubset {X : Finset P3} {w : P3} (hw : w ∈ X) : X.erase w ⊂ X := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.erase_subset w X, ?_⟩
  intro hEq
  rw [← hEq] at hw
  exact (Finset.mem_erase.mp hw).1 rfl

/-! ## Filter cardinalities on erasing a point -/

lemma filter_erase_of_not {s : Finset P3} {p : P3 → Prop} [DecidablePred p] {w : P3}
    (hw : ¬ p w) : (s.erase w).filter p = s.filter p := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hu⟩, hp⟩; exact ⟨hu, hp⟩
  · rintro ⟨hu, hp⟩; exact ⟨⟨fun h => hw (h ▸ hp), hu⟩, hp⟩

lemma filter_erase_of_mem {s : Finset P3} {p : P3 → Prop} [DecidablePred p] {w : P3}
    (hw : p w) : (s.erase w).filter p = (s.filter p).erase w := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

lemma n1_erase_of_ne_one {X : Finset P3} {w : P3} (hw : pdeg w ≠ 1) :
    n1 (X.erase w) = n1 X := by
  have h := filter_erase_of_not (s := X) (p := fun u : P3 => u.x + u.y + u.z = 1)
    (w := w) (by simpa [pdeg] using hw)
  simpa [n1] using congrArg Finset.card h

lemma Dcount_erase_of_not_ge_two {X : Finset P3} {w : P3} (hw : ¬ 2 ≤ pdeg w) :
    Dcount (X.erase w) = Dcount X := by
  have h := filter_erase_of_not (s := X) (p := fun u : P3 => 2 ≤ u.x + u.y + u.z)
    (w := w) (by simpa [pdeg] using hw)
  simpa [Dcount] using congrArg Finset.card h

lemma Dcount_erase_of_ge_two {X : Finset P3} {w : P3} (hwX : w ∈ X) (hw : 2 ≤ pdeg w) :
    Dcount (X.erase w) = Dcount X - 1 := by
  have hpred : (fun u : P3 => 2 ≤ u.x + u.y + u.z) w := by simpa [pdeg] using hw
  have h := filter_erase_of_mem (s := X) (p := fun u : P3 => 2 ≤ u.x + u.y + u.z)
    (w := w) hpred
  have hc : ((X.erase w).filter (fun u : P3 => 2 ≤ u.x + u.y + u.z)).card =
      (X.filter (fun u : P3 => 2 ≤ u.x + u.y + u.z)).card - 1 := by
    rw [h, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hwX, hpred⟩)]
  simpa [Dcount] using hc

lemma n1_erase_of_eq_one {X : Finset P3} {w : P3} (hwX : w ∈ X) (hw : pdeg w = 1) :
    n1 (X.erase w) = n1 X - 1 := by
  have hpred : (fun u : P3 => u.x + u.y + u.z = 1) w := by simpa [pdeg] using hw
  have h := filter_erase_of_mem (s := X) (p := fun u : P3 => u.x + u.y + u.z = 1)
    (w := w) hpred
  have hc : ((X.erase w).filter (fun u : P3 => u.x + u.y + u.z = 1)).card =
      (X.filter (fun u : P3 => u.x + u.y + u.z = 1)).card - 1 := by
    rw [h, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hwX, hpred⟩)]
  simpa [n1] using hc

/-! ## A corner is never used by a `LoopyMatching` -/

lemma corner_not_mem_matching {X : Finset P3} {w : P3} (hw : w ∈ corners X)
    (M : LoopyMatching X) : w ∉ M.S := by
  intro hwS
  have hwmax := (mem_corners.mp hw).2.2
  have hpS : M.partner w ∈ M.S := M.hpartner w hwS
  have hp0 : M.partner w ≠ pzero := M.hS0 _ hpS
  have hsum : padd w (M.partner w) ∈ X := M.hsum w hwS
  have hle : ple w (padd w (M.partner w)) := by
    simp [ple, padd]
  have heq := hwmax _ hsum hle
  have hx : (M.partner w).x = 0 := by
    have := congrArg P3.x heq; simp [padd] at this; omega
  have hy : (M.partner w).y = 0 := by
    have := congrArg P3.y heq; simp [padd] at this; omega
  have hz : (M.partner w).z = 0 := by
    have := congrArg P3.z heq; simp [padd] at this; omega
  exact hp0 (P3.ext' hx hy hz)

lemma corner_sum_ne_of_deg_one {X : Finset P3} {w : P3} (hw : pdeg w = 1)
    (M : LoopyMatching X) {u : P3} (hu : u ∈ M.S) :
    padd u (M.partner u) ≠ w := by
  intro hEq
  have hw' : pdeg (padd u (M.partner u)) = 1 := by rw [hEq]; exact hw
  have h1 : 1 ≤ pdeg u := pdeg_pos_of_ne_zero (M.hS0 u hu)
  have h2 : 1 ≤ pdeg (M.partner u) :=
    pdeg_pos_of_ne_zero (M.hS0 _ (M.hpartner u hu))
  have h3 : pdeg (padd u (M.partner u)) = pdeg u + pdeg (M.partner u) := pdeg_padd _ _
  omega

/-- Restriction of a matching of `X` to `X.erase w`, when `w` is unused as a vertex
and never appears as a sum of partners. -/
def LoopyMatching.restrictErase {X : Finset P3} {w : P3}
    (M : LoopyMatching X)
    (hnoS : w ∉ M.S)
    (hnoSum : ∀ u ∈ M.S, padd u (M.partner u) ≠ w) :
    LoopyMatching (X.erase w) where
  S := M.S
  partner := M.partner
  hS := fun u hu => Finset.mem_erase.mpr ⟨fun h => hnoS (h ▸ hu), M.hS u hu⟩
  hS0 := M.hS0
  hpartner := M.hpartner
  hinvol := M.hinvol
  hsum := fun u hu => Finset.mem_erase.mpr ⟨hnoSum u hu, M.hsum u hu⟩

lemma vm_erase_equal {X : Finset P3} {w : P3}
    (hnoS : ∀ M : LoopyMatching X, w ∉ M.S)
    (hnoSum : ∀ (M : LoopyMatching X) (u : P3), u ∈ M.S → padd u (M.partner u) ≠ w) :
    vm (X.erase w) = vm X := by
  apply le_antisymm
  · exact vm_mono (Finset.erase_subset w X)
  · obtain ⟨M, hM⟩ := exists_vm_matching X
    have hM' : M.S.card ≤ vm (X.erase w) := le_vm (M.restrictErase (hnoS M) (hnoSum M))
    rwa [hM] at hM'

/-! ## Wild divsets have `Dcount ≥ 1` and `n1 ≥ 1` -/

lemma Dcount_zero_imp_margin_zero {X : Finset P3} (hX : IsDivset X)
    (hD : Dcount X = 0) : margin X = 0 := by
  have hDz : Dcount X = 0 := hD
  have hno : ∀ u ∈ X, ¬ 2 ≤ pdeg u := by
    intro u hu hge
    have hmem : u ∈ X.filter (fun u : P3 => 2 ≤ u.x + u.y + u.z) :=
      Finset.mem_filter.mpr ⟨hu, by simpa [pdeg] using hge⟩
    have hpos : 0 < (X.filter (fun u : P3 => 2 ≤ u.x + u.y + u.z)).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    unfold Dcount at hDz
    omega
  have hvm0 : vm X = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    apply vm_le_of_forall
    intro M
    have hS : M.S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      have huX : u ∈ X := M.hS u hu
      have hu0 : u ≠ pzero := M.hS0 u hu
      have hu1 : 1 ≤ pdeg u := pdeg_pos_of_ne_zero hu0
      have hule : ¬ 2 ≤ pdeg u := hno u huX
      have hup : 1 ≤ pdeg (M.partner u) :=
        pdeg_pos_of_ne_zero (M.hS0 _ (M.hpartner u hu))
      have hsum := M.hsum u hu
      have hge2 : 2 ≤ pdeg (padd u (M.partner u)) := by
        rw [pdeg_padd]; omega
      exact hno _ hsum hge2
    simp [hS]
  unfold margin
  rw [hvm0, hD]
  simp

lemma wild_Dcount_pos {X : Finset P3} (hX : IsDivset X) (hW : Wild X) :
    1 ≤ Dcount X := by
  by_contra h
  have h0 : Dcount X = 0 := by omega
  have hm := Dcount_zero_imp_margin_zero hX h0
  unfold Wild at hW
  omega

lemma unit_mem_of_pos_coord {X : Finset P3} (hX : IsDivset X) {u : P3} (hu : u ∈ X)
    (h : 0 < u.x) : (⟨1, 0, 0⟩ : P3) ∈ X := by
  apply hX.2 u hu
  simp [ple]; omega

lemma wild_n1_pos {X : Finset P3} (hX : IsDivset X) (hW : Wild X) : 1 ≤ n1 X := by
  have hD := wild_Dcount_pos hX hW
  unfold Dcount at hD
  have hpos : 0 < (X.filter (fun u : P3 => 2 ≤ u.x + u.y + u.z)).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have huX : u ∈ X := (Finset.mem_filter.mp hu).1
  have hge : 2 ≤ pdeg u := by
    have := (Finset.mem_filter.mp hu).2; simpa [pdeg] using this
  have hunit : ∃ e : P3, e ∈ X ∧ pdeg e = 1 := by
    by_cases hx : 0 < u.x
    · refine ⟨⟨1, 0, 0⟩, unit_mem_of_pos_coord hX huX hx, ?_⟩
      simp [pdeg]
    · by_cases hy : 0 < u.y
      · refine ⟨⟨0, 1, 0⟩, ?_, ?_⟩
        · apply hX.2 u huX; simp [ple]; unfold pdeg at hge; omega
        · simp [pdeg]
      · have hz : 0 < u.z := by unfold pdeg at hge; omega
        refine ⟨⟨0, 0, 1⟩, ?_, ?_⟩
        · apply hX.2 u huX; simp [ple]; unfold pdeg at hge; omega
        · simp [pdeg]
  obtain ⟨e, heX, he1⟩ := hunit
  unfold n1
  apply Finset.card_pos.mpr
  exact ⟨e, Finset.mem_filter.mpr ⟨heX, by simpa [pdeg] using he1⟩⟩

/-! ## Degree-one corners cannot occur in a minimal wild divset -/

lemma minWild_corner_deg_ge_two {X : Finset P3} (hX : IsDivset X) (hW : Wild X)
    (hmin : ∀ Y : Finset P3, IsDivset Y → Y ⊂ X → ¬ Wild Y)
    {w : P3} (hw : w ∈ corners X) : 2 ≤ pdeg w := by
  by_contra hlt
  have hwX : w ∈ X := (mem_corners.mp hw).1
  have hw0 : w ≠ pzero := (mem_corners.mp hw).2.1
  have hw1 : pdeg w = 1 := by
    have := pdeg_pos_of_ne_zero hw0
    omega
  have hYdiv : IsDivset (X.erase w) := isDivset_erase_corner hX hw
  have hYsub : X.erase w ⊂ X := erase_ssubset hwX
  have hn1 := n1_erase_of_eq_one hwX hw1
  have hD := Dcount_erase_of_not_ge_two (X := X) (w := w) (by omega)
  have hnoS : ∀ M : LoopyMatching X, w ∉ M.S := fun M => corner_not_mem_matching hw M
  have hnoSum : ∀ (M : LoopyMatching X) (u : P3), u ∈ M.S →
      padd u (M.partner u) ≠ w := fun M u hu => corner_sum_ne_of_deg_one hw1 M hu
  have hvm := vm_erase_equal hnoS hnoSum
  have hnot : ¬ Wild (X.erase w) := hmin _ hYdiv hYsub
  unfold Wild at hW hnot
  unfold margin at hW hnot
  rw [hn1, hD, hvm] at hnot
  have hn1pos : 1 ≤ n1 X := wild_n1_pos hX hW
  have hA : ((n1 X - 1 : ℕ) : ℤ) + 1 = (n1 X : ℤ) := by
    rw [Nat.cast_sub hn1pos]; ring
  rw [hA] at hnot
  have hW' : ((n1 X : ℤ) + 1) * (vm X : ℤ) - 2 * (Dcount X : ℤ) < 0 := hW
  have h2 : (n1 X : ℤ) * (vm X : ℤ) - 2 * (Dcount X : ℤ) < 0 := by nlinarith
  have h3 : ¬ ((n1 X : ℤ) * (vm X : ℤ) - 2 * (Dcount X : ℤ) < 0) := hnot
  exact h3 h2

/-! ## Main deletion lemma -/

lemma margin_erase_ge_two {X : Finset P3} (hX : IsDivset X) {w : P3}
    (hw : w ∈ corners X) (hw2 : 2 ≤ pdeg w) :
    margin (X.erase w) =
      margin X + 2 - ((n1 X : ℤ) + 1) * ((vm X - vm (X.erase w) : ℕ) : ℤ) := by
  have hwX : w ∈ X := (mem_corners.mp hw).1
  have hn1 := n1_erase_of_ne_one (X := X) (w := w) (by omega)
  have hD := Dcount_erase_of_ge_two (X := X) (w := w) hwX hw2
  have hD1 : 1 ≤ Dcount X := by
    unfold Dcount
    apply Finset.card_pos.mpr
    exact ⟨w, Finset.mem_filter.mpr ⟨hwX, by simpa [pdeg] using hw2⟩⟩
  have hle : vm (X.erase w) ≤ vm X := vm_mono (Finset.erase_subset w X)
  have hcastD : ((Dcount X - 1 : ℕ) : ℤ) = (Dcount X : ℤ) - 1 := by
    rw [Nat.cast_sub hD1]; ring
  have hcastv : (vm (X.erase w) : ℤ) =
      (vm X : ℤ) - ((vm X - vm (X.erase w) : ℕ) : ℤ) := by
    have h := Nat.cast_sub (R := ℤ) hle
    -- h : ↑(vm X - vm (X.erase w)) = ↑(vm X) - ↑(vm (X.erase w))
    omega
  unfold margin
  rw [hn1, hD, hcastD, hcastv]
  ring

lemma minWild_deletion {X : Finset P3} (hX : IsDivset X) (hW : Wild X)
    (hmin : ∀ Y : Finset P3, IsDivset Y → Y ⊂ X → ¬ Wild Y)
    {w : P3} (hw : w ∈ corners X) :
    vm (X.erase w) = vm X ∧ margin (X.erase w) = margin X + 2 := by
  have hwX : w ∈ X := (mem_corners.mp hw).1
  have hw2 : 2 ≤ pdeg w := minWild_corner_deg_ge_two hX hW hmin hw
  have hYdiv : IsDivset (X.erase w) := isDivset_erase_corner hX hw
  have hYsub : X.erase w ⊂ X := erase_ssubset hwX
  have hnotW : ¬ Wild (X.erase w) := hmin _ hYdiv hYsub
  have hle : vm (X.erase w) ≤ vm X := vm_mono (Finset.erase_subset w X)
  have hn1pos : 1 ≤ n1 X := wild_n1_pos hX hW
  have hmarg := margin_erase_ge_two hX hw hw2
  have hmY : 0 ≤ margin (X.erase w) := by
    unfold Wild at hnotW; omega
  have hmX : margin X < 0 := hW
  have hh : vm X - vm (X.erase w) = 0 := by
    by_contra hhne
    have hhpos : 1 ≤ vm X - vm (X.erase w) := by omega
    have hcoef : (2 : ℤ) ≤ (n1 X : ℤ) + 1 := by omega
    have hprod : (2 : ℤ) ≤ ((n1 X : ℤ) + 1) * ((vm X - vm (X.erase w) : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((vm X - vm (X.erase w) : ℕ) : ℤ) := by exact_mod_cast hhpos
      nlinarith
    have : margin X + 2 - ((n1 X : ℤ) + 1) * ((vm X - vm (X.erase w) : ℕ) : ℤ) < 0 := by
      have : margin X ≤ -1 := by omega
      nlinarith
    omega
  have hvm : vm (X.erase w) = vm X := by omega
  refine ⟨hvm, ?_⟩
  rw [hmarg, hvm]
  simp

/-! ## Corollaries for minimal wild divsets -/

theorem minimalWild_deletion {X : Finset P3} (hmin : MinimalWild X) {w : P3}
    (hw : w ∈ corners X) :
    2 ≤ pdeg w ∧ IsDivset (X.erase w) ∧ vm (X.erase w) = vm X ∧
      margin (X.erase w) = margin X + 2 := by
  obtain ⟨hX, hW, hmin'⟩ := hmin
  have hdeg := minWild_corner_deg_ge_two hX hW hmin' hw
  have hdiv := isDivset_erase_corner hX hw
  have hdel := minWild_deletion hX hW hmin' hw
  exact ⟨hdeg, hdiv, hdel.1, hdel.2⟩

theorem minimalWild_has_corner {X : Finset P3} (hmin : MinimalWild X) :
    (corners X).Nonempty := by
  obtain ⟨hX, hW, _⟩ := hmin
  have hD := wild_Dcount_pos hX hW
  unfold Dcount at hD
  have hpos : 0 < (X.filter (fun u : P3 => 2 ≤ u.x + u.y + u.z)).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have huX : u ∈ X := (Finset.mem_filter.mp hu).1
  have hge : 2 ≤ pdeg u := by
    have := (Finset.mem_filter.mp hu).2; simpa [pdeg] using this
  have hu0 : u ≠ pzero := by
    intro h
    rw [h] at hge
    simp [pdeg, pzero] at hge
  obtain ⟨w, hwC, _⟩ := exists_corner_ge hX huX hu0
  exact ⟨w, hwC⟩

theorem minimalWild_margin_ge_neg_two {X : Finset P3} (hmin : MinimalWild X) :
    -2 ≤ margin X := by
  obtain ⟨hX, hW, hmin'⟩ := hmin
  obtain ⟨w, hw⟩ := minimalWild_has_corner ⟨hX, hW, hmin'⟩
  have hdel := minWild_deletion hX hW hmin' hw
  have hYnot : ¬ Wild (X.erase w) :=
    hmin' _ (isDivset_erase_corner hX hw) (erase_ssubset (mem_corners.mp hw).1)
  unfold Wild at hYnot
  omega

theorem minimalWild_margin_eq_neg_two {X : Finset P3} (hmin : MinimalWild X)
    (h3 : n1 X = 3) : margin X = -2 := by
  have hX := hmin.1
  have hW := hmin.2.1
  have hge := minimalWild_margin_ge_neg_two hmin
  have hmarg_even : ∃ k : ℤ, margin X = 2 * k := by
    unfold margin
    rw [h3]
    refine ⟨2 * (vm X : ℤ) - (Dcount X : ℤ), ?_⟩
    push_cast
    ring
  obtain ⟨k, hk⟩ := hmarg_even
  have hlt : margin X < 0 := hW
  have : k = -1 := by omega
  rw [hk, this]; norm_num

#print axioms minimalWild_deletion
#print axioms minimalWild_margin_ge_neg_two
#print axioms minimalWild_margin_eq_neg_two
#print axioms minWild_corner_deg_ge_two

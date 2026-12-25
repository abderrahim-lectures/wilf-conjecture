import NSFormal.Core

/-!
# Basic API for numerical semigroups

This module builds the elementary API on top of `NSFormal.Core` and TauCeti's
`AddSubmonoid.IsNumericalSemigroup`, `numericalMultiplicity`,
`numericalConductor`, `numericalFrobenius`, `numericalGenus` and
`numericalGaps`.

Main results:
* `NSFormal.mult_mem`, `NSFormal.mult_pos`, `NSFormal.mult_le`;
* `NSFormal.cond_mem`, `NSFormal.mem_of_cond_le`, `NSFormal.lt_cond_of_not_mem`,
  `NSFormal.cond_pos_of_ne_top`, `NSFormal.mult_le_cond`;
* `NSFormal.mem_L_iff`, `NSFormal.card_L_le_cond`,
  `NSFormal.genus_eq_card_filter_gaps`,
  `NSFormal.card_L_add_genus` (genus–conductor identity);
* `NSFormal.mem_primitives_iff`, `NSFormal.isPrimitive_lt`,
  `NSFormal.isPrimitive_mem_primitives`.
-/

namespace NSFormal

open AddSubmonoid

-- Make propositional predicates decidable in statements mentioning `Finset.filter`.
attribute [local instance] Classical.propDecidable

variable {S : AddSubmonoid ℕ}

/-! ### Definitional unfolding lemmas -/

theorem mult_eq (S : AddSubmonoid ℕ) : mult S = S.numericalMultiplicity := rfl

theorem cond_eq (S : AddSubmonoid ℕ) : cond S = S.numericalConductor := rfl

theorem frob_eq (S : AddSubmonoid ℕ) : frob S = (cond S : ℤ) - 1 := rfl

theorem genus_eq_ncard_gaps (S : AddSubmonoid ℕ) : genus S = (gaps S).ncard := rfl

theorem mem_gaps_iff {n : ℕ} : n ∈ gaps S ↔ n ∉ S := Iff.rfl

/-! ### Multiplicity -/

theorem mult_mem (hS : S.IsNumericalSemigroup) : mult S ∈ S :=
  S.numericalMultiplicity_mem hS

theorem mult_pos (hS : S.IsNumericalSemigroup) : 0 < mult S :=
  S.numericalMultiplicity_pos hS

theorem mult_ne_zero (hS : S.IsNumericalSemigroup) : mult S ≠ 0 :=
  Nat.ne_of_gt (mult_pos hS)

theorem mult_le {n : ℕ} (hn : n ∈ S) (hpos : 0 < n) : mult S ≤ n :=
  S.numericalMultiplicity_le hn hpos

theorem mult_top : mult (⊤ : AddSubmonoid ℕ) = 1 :=
  AddSubmonoid.numericalMultiplicity_top

/-! ### Conductor -/

theorem mem_of_cond_le (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : cond S ≤ n) : n ∈ S :=
  S.mem_of_numericalConductor_le hS hn

theorem mem_of_cond_lt (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : cond S < n) : n ∈ S :=
  S.mem_of_numericalConductor_le hS (Nat.le_of_lt hn)

theorem cond_mem (hS : S.IsNumericalSemigroup) : cond S ∈ S :=
  mem_of_cond_le hS le_rfl

theorem cond_le_of_forall_mem (hS : S.IsNumericalSemigroup) {c : ℕ}
    (h : ∀ n, c ≤ n → n ∈ S) : cond S ≤ c :=
  (S.numericalConductor_le_iff hS).mpr h

theorem cond_le_iff (hS : S.IsNumericalSemigroup) {c : ℕ} :
    cond S ≤ c ↔ ∀ n, c ≤ n → n ∈ S :=
  S.numericalConductor_le_iff hS

theorem lt_cond_of_not_mem (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : n ∉ S) :
    n < cond S :=
  Nat.lt_of_not_ge fun hle => hn (mem_of_cond_le hS hle)

theorem cond_eq_zero_iff (hS : S.IsNumericalSemigroup) : cond S = 0 ↔ S = ⊤ :=
  S.numericalConductor_eq_zero_iff hS

theorem cond_pos_of_ne_top (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    0 < cond S :=
  Nat.pos_of_ne_zero fun h => hSne ((cond_eq_zero_iff hS).mp h)

theorem cond_top : cond (⊤ : AddSubmonoid ℕ) = 0 :=
  AddSubmonoid.numericalConductor_top

theorem mult_le_cond (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    mult S ≤ cond S :=
  mult_le (cond_mem hS) (cond_pos_of_ne_top hS hSne)

/-! ### Frobenius number and genus -/

theorem frob_nonneg (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) : 0 ≤ frob S :=
  S.numericalFrobenius_nonneg hS hSne

theorem mem_of_frob_lt (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : frob S < n) : n ∈ S :=
  S.mem_of_numericalFrobenius_lt hS hn

theorem frob_toNat_notMem (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    (frob S).toNat ∉ S :=
  S.numericalFrobenius_toNat_notMem hS hSne

theorem gaps_finite (hS : S.IsNumericalSemigroup) : (gaps S).Finite :=
  hS.finite_numericalGaps

theorem genus_eq_zero_iff (hS : S.IsNumericalSemigroup) : genus S = 0 ↔ S = ⊤ :=
  S.numericalGenus_eq_zero_iff hS

theorem genus_pos_of_ne_top (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    0 < genus S :=
  Nat.pos_of_ne_zero fun h => hSne ((genus_eq_zero_iff hS).mp h)

theorem genus_top : genus (⊤ : AddSubmonoid ℕ) = 0 :=
  AddSubmonoid.numericalGenus_top

/-! ### The left part `L` -/

theorem mem_L_iff {n : ℕ} : n ∈ L S ↔ n < cond S ∧ n ∈ S := by
  classical
  unfold L
  rw [Finset.mem_filter, Finset.mem_range]

theorem L_eq_filter_range : L S = (Finset.range (cond S)).filter (fun n => n ∈ S) := by
  classical
  apply Finset.ext
  intro n
  rw [mem_L_iff, Finset.mem_filter, Finset.mem_range]

theorem mem_L_of_lt {n : ℕ} (hn : n < cond S) (hmem : n ∈ S) : n ∈ L S :=
  mem_L_iff.mpr ⟨hn, hmem⟩

theorem mem_of_mem_L {n : ℕ} (hn : n ∈ L S) : n ∈ S :=
  (mem_L_iff.mp hn).2

theorem lt_cond_of_mem_L {n : ℕ} (hn : n ∈ L S) : n < cond S :=
  (mem_L_iff.mp hn).1

theorem not_mem_L_of_cond_le {n : ℕ} (hn : cond S ≤ n) : n ∉ L S :=
  fun h => Nat.not_lt_of_ge hn (lt_cond_of_mem_L h)

theorem zero_mem_L_iff : 0 ∈ L S ↔ 0 < cond S := by
  rw [mem_L_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, S.zero_mem⟩⟩

theorem card_L_le_cond : (L S).card ≤ cond S := by
  calc
    (L S).card ≤ (Finset.range (cond S)).card :=
      Finset.card_le_card (by
        intro n hn
        exact Finset.mem_range.mpr (lt_cond_of_mem_L hn))
    _ = cond S := Finset.card_range (cond S)

theorem gaps_toFinset_eq (hS : S.IsNumericalSemigroup) :
    (gaps_finite hS).toFinset =
      (Finset.range (cond S)).filter (fun n => n ∉ S) := by
  classical
  apply Finset.ext
  intro n
  rw [Set.Finite.mem_toFinset, mem_gaps_iff, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hn
    exact ⟨lt_cond_of_not_mem hS hn, hn⟩
  · intro h
    exact h.2

theorem genus_eq_card_filter_gaps (hS : S.IsNumericalSemigroup) :
    genus S = ((Finset.range (cond S)).filter (fun n => n ∉ S)).card := by
  rw [genus_eq_ncard_gaps]
  rw [Set.ncard_eq_toFinset_card (gaps S) (gaps_finite hS)]
  rw [gaps_toFinset_eq hS]

/-- The genus–conductor identity `|L| + g = c`. -/
theorem card_L_add_genus (hS : S.IsNumericalSemigroup) :
    (L S).card + genus S = cond S := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (cond S))
    (p := fun n => n ∈ S)
  have hL : (Finset.range (cond S)).filter (fun n => n ∈ S) = L S := by
    apply Finset.ext
    intro n
    rw [Finset.mem_filter, Finset.mem_range, mem_L_iff]
  have hG : ((Finset.range (cond S)).filter (fun n => ¬ n ∈ S)).card = genus S := by
    rw [genus_eq_card_filter_gaps hS]
  rw [hL, hG, Finset.card_range] at hsplit
  exact hsplit

theorem card_L_add_genus' (hS : S.IsNumericalSemigroup) :
    genus S + (L S).card = cond S := by
  rw [Nat.add_comm, card_L_add_genus hS]

theorem genus_eq_cond_sub_card_L (hS : S.IsNumericalSemigroup) :
    genus S = cond S - (L S).card := by
  have h : cond S = genus S + (L S).card := (card_L_add_genus' hS).symm
  exact (Nat.sub_eq_of_eq_add h).symm

theorem L_top : L (⊤ : AddSubmonoid ℕ) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have hlt : n < cond (⊤ : AddSubmonoid ℕ) := lt_cond_of_mem_L hn
  rw [cond_top] at hlt
  exact Nat.not_lt_zero n hlt

/-! ### Primitive elements -/

theorem isPrimitive_iff (x : ℕ) :
    IsPrimitive S x ↔
      x ∈ S ∧ 0 < x ∧ ∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z :=
  Iff.rfl

theorem IsPrimitive.mem {x : ℕ} (hx : IsPrimitive S x) : x ∈ S := hx.1

theorem IsPrimitive.pos {x : ℕ} (hx : IsPrimitive S x) : 0 < x := hx.2.1

theorem IsPrimitive.not_decomp {x : ℕ} (hx : IsPrimitive S x) {y z : ℕ}
    (hy : y ∈ S) (hz : z ∈ S) (hypos : 0 < y) (hzpos : 0 < z) : x ≠ y + z :=
  hx.2.2 y z hy hz hypos hzpos

theorem mem_primitives_iff {x : ℕ} :
    x ∈ primitives S ↔ IsPrimitive S x ∧ x < cond S + mult S := by
  classical
  unfold primitives
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem primitives_eq_filter_range :
    primitives S = (Finset.range (cond S + mult S)).filter (IsPrimitive S) := by
  classical
  apply Finset.ext
  intro n
  rw [mem_primitives_iff, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem primitives_spec {x : ℕ} (hx : x ∈ primitives S) : IsPrimitive S x :=
  (mem_primitives_iff.mp hx).1

theorem primitives_lt {x : ℕ} (hx : x ∈ primitives S) : x < cond S + mult S :=
  (mem_primitives_iff.mp hx).2

theorem primitives_mem {x : ℕ} (hx : x ∈ primitives S) : x ∈ S :=
  (primitives_spec hx).1

theorem primitives_pos {x : ℕ} (hx : x ∈ primitives S) : 0 < x :=
  (primitives_spec hx).2.1

theorem primitives_subset_S : (primitives S : Set ℕ) ⊆ (S : Set ℕ) := by
  intro x hx
  exact primitives_mem hx

theorem isPrimitive_lt (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤)
    {x : ℕ} (hx : IsPrimitive S x) : x < cond S + mult S := by
  by_contra hge
  have hle : cond S + mult S ≤ x := Nat.le_of_not_gt hge
  have hms : mult S ≤ x :=
    Nat.le_trans (Nat.le_add_left (mult S) (cond S)) hle
  have hsub : cond S ≤ x - mult S := Nat.le_sub_of_add_le hle
  have hmem : x - mult S ∈ S := mem_of_cond_le hS hsub
  have hpos : 0 < x - mult S :=
    Nat.lt_of_lt_of_le (cond_pos_of_ne_top hS hSne) hsub
  have hsum : x = (x - mult S) + mult S :=
    (Nat.sub_add_cancel hms).symm
  have hne : x ≠ (x - mult S) + mult S :=
    hx.2.2 (x - mult S) (mult S) hmem (mult_mem hS) hpos (mult_pos hS)
  exact hne hsum

theorem isPrimitive_mem_primitives (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤)
    {x : ℕ} (hx : IsPrimitive S x) : x ∈ primitives S :=
  mem_primitives_iff.mpr ⟨hx, isPrimitive_lt hS hSne hx⟩

theorem mem_primitives_of_isPrimitive (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤)
    {x : ℕ} (hx : IsPrimitive S x) : x ∈ primitives S :=
  isPrimitive_mem_primitives hS hSne hx

theorem isPrimitive_of_mem_primitives {x : ℕ} (hx : x ∈ primitives S) : IsPrimitive S x :=
  primitives_spec hx

/-! ### Closure consequences and further elementary facts -/

theorem cond_add_mem (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : n ∈ S) :
    cond S + n ∈ S :=
  S.add_mem (cond_mem hS) hn

theorem add_cond_mem (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : n ∈ S) :
    n + cond S ∈ S :=
  S.add_mem hn (cond_mem hS)

theorem cond_add_cond_mem (hS : S.IsNumericalSemigroup) :
    cond S + cond S ∈ S :=
  cond_add_mem hS (cond_mem hS)

theorem add_mem_of_cond_le (hS : S.IsNumericalSemigroup) {a b : ℕ}
    (ha : cond S ≤ a) (hb : b ∈ S) : a + b ∈ S :=
  S.add_mem (mem_of_cond_le hS ha) hb

theorem mem_L_of_mem_of_lt_cond {n : ℕ} (hn : n ∈ S) (hlt : n < cond S) : n ∈ L S :=
  mem_L_iff.mpr ⟨hlt, hn⟩

theorem card_L_eq_cond_sub_genus (hS : S.IsNumericalSemigroup) :
    (L S).card = cond S - genus S := by
  have h : cond S = (L S).card + genus S := (card_L_add_genus hS).symm
  exact (Nat.sub_eq_of_eq_add h).symm

theorem card_L_add_numericalGenus (hS : S.IsNumericalSemigroup) :
    (L S).card + S.numericalGenus = S.numericalConductor :=
  card_L_add_genus hS

theorem zero_mem_L (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) : 0 ∈ L S :=
  mem_L_iff.mpr ⟨cond_pos_of_ne_top hS hSne, S.zero_mem⟩

theorem card_L_pos_of_ne_top (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    0 < (L S).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_L hS hSne⟩

theorem genus_lt_cond (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    genus S < cond S := by
  rw [genus_eq_cond_sub_card_L hS]
  exact Nat.sub_lt (cond_pos_of_ne_top hS hSne) (card_L_pos_of_ne_top hS hSne)

theorem mem_primitives_iff_isPrimitive (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤)
    {x : ℕ} : x ∈ primitives S ↔ IsPrimitive S x :=
  ⟨primitives_spec, isPrimitive_mem_primitives hS hSne⟩

end NSFormal

import NumericalSemigroup.Paper16Recalled
import NumericalSemigroup.Paper16MobiusCore

/-!
# Paper 16, Sections 3--5: convexity, interval isomorphism, incidence algebra

This module formalizes `prop:convex`, `prop:intervaliso`, `thm:interval`,
`thm:mobius`, `thm:submatrix`, `thm:adjoined`, `thm:factorization`,
`cor:saturated`, `prop:level`, `thm:height`, `prop:levelsum`, `prop:chain`,
and the Hilbert-series identity `thm:hilbert` (in `Paper16Hilbert.lean`).
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The semigroup-order type and the Apéry-order type -/

/-- The semigroup `S` as a partially ordered type under `≤_S`. -/
def SType (S : NS) : Type := {n : ℕ // n ∈ S}

instance STypeLE (S : NS) : LE (SType S) := ⟨fun x y => SLe S x.1 y.1⟩

instance STypePartialOrder (S : NS) : PartialOrder (SType S) where
  le := fun x y => SLe S x.1 y.1
  le_refl x := SLe_refl S x.1
  le_trans _ _ _ := SLe_trans
  le_antisymm _ _ := fun h1 h2 => Subtype.ext (SLe_antisymm h1 h2)

/-- The full Apéry set as a partially ordered type under `≤_S`. -/
def AType (S : NS) : Type := {w : ℕ // w ∈ S.apery}

instance ATypeLE (S : NS) : LE (AType S) := ⟨fun x y => SLe S x.1 y.1⟩

instance ATypePartialOrder (S : NS) : PartialOrder (AType S) where
  le := fun x y => SLe S x.1 y.1
  le_refl x := SLe_refl S x.1
  le_trans _ _ _ := SLe_trans
  le_antisymm _ _ := fun h1 h2 => Subtype.ext (SLe_antisymm h1 h2)

/-- The interval `[0,d]` in `(S,≤_S)`. -/
abbrev sIcc (S : NS) (d : ℕ) (hd : d ∈ S) : Type :=
  {s : SType S // s ≤ ⟨d, hd⟩}

/-- The interval `[x,y]` in the full Apéry poset. -/
abbrev aIcc (S : NS) (x y : AType S) : Type :=
  {t : AType S // x ≤ t ∧ t ≤ y}

/-- The interval `[x,y]` in `Q(S)`. -/
abbrev qIcc (S : NS) (x y : QType S) : Type :=
  {t : QType S // x ≤ t ∧ t ≤ y}

lemma SLe_add_left_iff (S : NS) (c a b : ℕ) :
    SLe S (c + a) (c + b) ↔ SLe S a b := by
  constructor
  · rintro ⟨d, hd, hd'⟩
    refine ⟨d, hd, ?_⟩
    omega
  · rintro ⟨d, hd, hd'⟩
    exact ⟨d, hd, by omega⟩

lemma SLe_add_right_iff (S : NS) (c a b : ℕ) :
    SLe S (a + c) (b + c) ↔ SLe S a b := by
  constructor
  · rintro ⟨d, hd, hd'⟩
    refine ⟨d, hd, ?_⟩
    omega
  · rintro ⟨d, hd, hd'⟩
    exact ⟨d, hd, by omega⟩

/-! ## Convexity of the Apéry set (`prop:convex`) -/

/-- **Paper 16, `prop:convex`**: the Apéry set is order-convex in `(S,≤_S)`. -/
theorem prop_convex (S : NS) {x y z : ℕ} (hx : x ∈ S.apery) (hy : y ∈ S.apery)
    (hzS : z ∈ S) (hxz : SLe S x z) (hzy : SLe S z y) : z ∈ S.apery := by
  by_cases hz0 : z = 0
  · subst z
    exact (S.mem_apery).2 S.isApery_zero
  · have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
    have hzle : z ≤ y := SLe_le hzy
    have hym : S.mult ≤ y := by
      have hxm : S.mult ≤ z := S.mult_le hzS hzpos
      omega
    refine (S.mem_apery).2 ⟨hzS, Or.inr ?_⟩
    intro hsub
    have hzy' : y - z ∈ S := (SLe_iff_sub_mem hzle).mp hzy
    have hyge : S.mult ≤ z := S.mult_le hzS hzpos
    have hsuby : y - S.mult ∈ S := by
      have heq : y - S.mult = (z - S.mult) + (y - z) := by omega
      rw [heq]
      exact S.add_mem hsub hzy'
    have hyap := (S.mem_apery).1 hy
    rcases hyap.2 with hlt | hnot
    · omega
    · exact hnot hsuby

/-! ## Interval isomorphisms (`prop:intervaliso`, `thm:interval`) -/

/-- **Paper 16, `prop:intervaliso`**: translation by `x` identifies
`[0,d]_{(S,≤_S)}` with `[x,x+d]` in the Apéry order. -/
theorem prop_intervaliso (S : NS) (x : AType S) (d : ℕ) (hd : d ∈ S)
    (hxd : x.1 + d ∈ S.apery) :
    ∃ iso : sIcc S d hd ≃o aIcc S x ⟨x.1 + d, hxd⟩,
      ∀ s : sIcc S d hd, (iso s).1.1 = x.1 + s.1.1 := by
  classical
  let toFun : sIcc S d hd → aIcc S x ⟨x.1 + d, hxd⟩ := fun s => by
    have hsS : s.1.1 ∈ S := s.1.2
    have hsd : SLe S s.1.1 d := s.2
    have hsle : s.1.1 ≤ d := SLe_le hsd
    have hdsub : d - s.1.1 ∈ S := (SLe_iff_sub_mem hsle).mp hsd
    have hzS : x.1 + s.1.1 ∈ S := S.add_mem ((S.mem_apery).1 x.2).1 hsS
    have hxz : SLe S x.1 (x.1 + s.1.1) := ⟨s.1.1, hsS, rfl⟩
    have hsz : SLe S (x.1 + s.1.1) (x.1 + d) := by
      refine ⟨d - s.1.1, hdsub, ?_⟩
      omega
    have hzap : x.1 + s.1.1 ∈ S.apery :=
      prop_convex S x.2 hxd hzS hxz hsz
    exact ⟨⟨x.1 + s.1.1, hzap⟩, hxz, hsz⟩
  let invFun : aIcc S x ⟨x.1 + d, hxd⟩ → sIcc S d hd := fun t => by
    have hxt : SLe S x.1 t.1.1 := t.2.1
    have hxle : x.1 ≤ t.1.1 := SLe_le hxt
    have hsS : t.1.1 - x.1 ∈ S := (SLe_iff_sub_mem hxle).mp hxt
    have hty : SLe S t.1.1 (x.1 + d) := t.2.2
    have hsd : SLe S (t.1.1 - x.1) d := by
      have ht_eq : t.1.1 = x.1 + (t.1.1 - x.1) :=
        (Nat.add_sub_cancel' hxle).symm
      have hty' : SLe S (x.1 + (t.1.1 - x.1)) (x.1 + d) := by
        rw [← ht_eq]
        exact hty
      exact (SLe_add_left_iff S x.1 (t.1.1 - x.1) d).mp hty'
    exact ⟨⟨t.1.1 - x.1, hsS⟩, hsd⟩
  have left_inv : Function.LeftInverse invFun toFun := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [toFun, invFun]
    have hxle : x.1 ≤ x.1 + s.1.1 := Nat.le_add_right _ _
    omega
  have right_inv : Function.RightInverse invFun toFun := by
    intro t
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [toFun, invFun]
    have hxle : x.1 ≤ t.1.1 := SLe_le t.2.1
    omega
  let iso : sIcc S d hd ≃o aIcc S x ⟨x.1 + d, hxd⟩ :=
    { toEquiv :=
        { toFun := toFun, invFun := invFun,
          left_inv := left_inv, right_inv := right_inv }
      map_rel_iff' := by
        intro a b
        change SLe S (toFun a).1.1 (toFun b).1.1 ↔ SLe S a.1.1 b.1.1
        dsimp only [toFun]
        exact SLe_add_left_iff S x.1 a.1.1 b.1.1 }
  exact ⟨iso, fun s => rfl⟩

/-- **Paper 16, `thm:interval`**: for `x ≼_Q y`, translation by `x` is a
poset isomorphism `[0,y-x]_{(S,≤_S)} → [x,y]_{Q(S)}`. -/
theorem thm_interval (S : NS) (x y : QType S) (hxy : x ≤ y) :
    ∃ iso : sIcc S (y.1 - x.1)
        ((SLe_iff_sub_mem (SLe_le hxy)).mp hxy) ≃o qIcc S x y,
      ∀ s, (iso s).1.1 = x.1 + s.1.1 := by
  classical
  have hxle : x.1 ≤ y.1 := SLe_le hxy
  have hdS : y.1 - x.1 ∈ S := (SLe_iff_sub_mem hxle).mp hxy
  let toFun : sIcc S (y.1 - x.1) hdS → qIcc S x y := fun s => by
    have hsS : s.1.1 ∈ S := s.1.2
    have hsd : SLe S s.1.1 (y.1 - x.1) := s.2
    have hsle : s.1.1 ≤ y.1 - x.1 := SLe_le hsd
    have hsub : y.1 - x.1 - s.1.1 ∈ S := (SLe_iff_sub_mem hsle).mp hsd
    have hzS : x.1 + s.1.1 ∈ S := S.add_mem ((S.mem_apery).1 x.2.1).1 hsS
    have hxz : SLe S x.1 (x.1 + s.1.1) := ⟨s.1.1, hsS, rfl⟩
    have hzy : SLe S (x.1 + s.1.1) y.1 := by
      refine ⟨y.1 - x.1 - s.1.1, hsub, ?_⟩
      omega
    have hzap : x.1 + s.1.1 ∈ S.apery :=
      prop_convex S x.2.1 y.2.1 hzS hxz hzy
    have hzpos : 0 < x.1 + s.1.1 := by
      have := Q_val_pos x; omega
    exact ⟨⟨x.1 + s.1.1, hzap, ne_of_gt hzpos⟩, hxz, hzy⟩
  let invFun : qIcc S x y → sIcc S (y.1 - x.1) hdS := fun t => by
    have hxt : SLe S x.1 t.1.1 := t.2.1
    have hxle' : x.1 ≤ t.1.1 := SLe_le hxt
    have hsS : t.1.1 - x.1 ∈ S := (SLe_iff_sub_mem hxle').mp hxt
    have tyy : SLe S t.1.1 y.1 := t.2.2
    have hsd : SLe S (t.1.1 - x.1) (y.1 - x.1) := by
      have ht_eq : t.1.1 = x.1 + (t.1.1 - x.1) :=
        (Nat.add_sub_cancel' hxle').symm
      have hty' : SLe S (x.1 + (t.1.1 - x.1)) (x.1 + (y.1 - x.1)) := by
        rw [Nat.add_sub_cancel' hxle]
        rw [ht_eq] at tyy
        exact tyy
      exact (SLe_add_left_iff S x.1 (t.1.1 - x.1) (y.1 - x.1)).mp hty'
    exact ⟨⟨t.1.1 - x.1, hsS⟩, hsd⟩
  have left_inv : Function.LeftInverse invFun toFun := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [toFun, invFun]
    have hxle' : x.1 ≤ x.1 + s.1.1 := Nat.le_add_right _ _
    omega
  have right_inv : Function.RightInverse invFun toFun := by
    intro t
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [toFun, invFun]
    have hxle' : x.1 ≤ t.1.1 := SLe_le t.2.1
    omega
  let iso : sIcc S (y.1 - x.1) hdS ≃o qIcc S x y :=
    { toEquiv :=
        { toFun := toFun, invFun := invFun,
          left_inv := left_inv, right_inv := right_inv }
      map_rel_iff' := by
        intro a b
        change SLe S (toFun a).1.1 (toFun b).1.1 ↔ SLe S a.1.1 b.1.1
        dsimp only [toFun]
        exact SLe_add_left_iff S x.1 a.1.1 b.1.1 }
  exact ⟨iso, fun s => rfl⟩

/-! ## The Möbius identity (`thm:mobius`) -/

/-- **Paper 16, `thm:mobius`**: for `x ≼_Q y`, `μ_{Q(S)}(x,y) = μ_S(y-x)`. -/
theorem thm_mobius (S : NS) (x y : QType S) (hxy : x ≤ y) :
    muQ S x y = muS S (y.1 - x.1) := by
  classical
  let motive : ℕ → Prop := fun n =>
    ∀ (x y : QType S), x ≤ y → y.1 - x.1 = n →
      muQ S x y = muS S (y.1 - x.1)
  have hmain : ∀ n, motive n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hxy hdiff
      by_cases hxy_eq : x = y
      · subst y
        rw [muQ_self]
        have h0 : x.1 - x.1 = 0 := Nat.sub_self _
        rw [h0, muS_zero]
      · have hxle : x.1 ≤ y.1 := SLe_le hxy
        have hd : y.1 - x.1 ∈ S := (SLe_iff_sub_mem hxle).mp hxy
        have hd0 : y.1 - x.1 ≠ 0 := by
          intro h
          have : x.1 = y.1 := by omega
          exact hxy_eq (Subtype.ext this)
        have hxlt : x < y := lt_of_le_of_ne hxy hxy_eq
        rw [muQ_eq_neg_sum_Ico hxy_eq]
        have hne_ho : x ≠ y := hxy_eq
        let T : Finset ℕ :=
          (Finset.range (y.1 - x.1)).filter
            (fun u => u ∈ S ∧ (y.1 - x.1) - u ∈ S)
        let toNat : QType S → ℕ := fun z => z.1 - x.1
        have exists_fromNat : ∀ u : ℕ, ∃ z : QType S,
            (u ∈ T → z.1 = x.1 + u) ∧ (u ∉ T → z = x) := by
          intro u
          by_cases hu : u ∈ T
          · refine ⟨⟨x.1 + u, ?_⟩, ?_, ?_⟩
            · have hu' := Finset.mem_filter.mp hu
              have huS : u ∈ S := hu'.2.1
              have hduS : (y.1 - x.1) - u ∈ S := hu'.2.2
              have hult : u < y.1 - x.1 := Finset.mem_range.mp hu'.1
              have hzS : x.1 + u ∈ S :=
                S.add_mem ((S.mem_apery).1 x.2.1).1 huS
              have hxz : SLe S x.1 (x.1 + u) := ⟨u, huS, rfl⟩
              have hzy : SLe S (x.1 + u) y.1 := by
                refine ⟨(y.1 - x.1) - u, hduS, ?_⟩
                omega
              have hzap : x.1 + u ∈ S.apery :=
                prop_convex S x.2.1 y.2.1 hzS hxz hzy
              have hzpos : 0 < x.1 + u := by
                have := Q_val_pos x; omega
              exact ⟨hzap, ne_of_gt hzpos⟩
            · intro _; rfl
            · intro h; exact False.elim (h hu)
          · exact ⟨x, fun h => False.elim (hu h), fun _ => rfl⟩
        let fromNat : ℕ → QType S := fun u => Classical.choose (exists_fromNat u)
        have fromNat_val : ∀ u, u ∈ T → (fromNat u).1 = x.1 + u :=
          fun u hu => (Classical.choose_spec (exists_fromNat u)).1 hu
        have hto_mem : ∀ z ∈ Finset.Ico x y, toNat z ∈ T := by
          intro z hz
          have hz' := Finset.mem_Ico.mp hz
          have hxz : x ≤ z := hz'.1
          have hzy : z < y := hz'.2
          have hzle : z ≤ y := le_of_lt hzy
          have hxle_z : x.1 ≤ z.1 := SLe_le hxz
          have hzle_y : z.1 ≤ y.1 := SLe_le hzle
          have hz_ne_y : z.1 ≠ y.1 := by
            intro h
            exact (ne_of_lt hzy) (Subtype.ext h)
          have hxlt_y : x.1 < y.1 := lt_of_le_of_lt hxle_z (lt_of_le_of_ne hzle_y hz_ne_y)
          have huS : z.1 - x.1 ∈ S := (SLe_iff_sub_mem hxle_z).mp hxz
          have hduS : (y.1 - x.1) - (z.1 - x.1) ∈ S := by
            have hsub : y.1 - z.1 ∈ S := (SLe_iff_sub_mem hzle_y).mp hzle
            have heq : (y.1 - x.1) - (z.1 - x.1) = y.1 - z.1 := by omega
            rw [heq]; exact hsub
          have hult : z.1 - x.1 < y.1 - x.1 := by omega
          simp only [T, Finset.mem_filter, Finset.mem_range]
          exact ⟨hult, huS, hduS⟩
        have hfrom_mem : ∀ u ∈ T, fromNat u ∈ Finset.Ico x y := by
          intro u hu
          have hu' := Finset.mem_filter.mp hu
          have huS : u ∈ S := hu'.2.1
          have hduS : (y.1 - x.1) - u ∈ S := hu'.2.2
          have hult : u < y.1 - x.1 := Finset.mem_range.mp hu'.1
          have hval : (fromNat u).1 = x.1 + u := fromNat_val u hu
          rw [Finset.mem_Ico]
          constructor
          · -- x ≤ fromNat u
            refine (Qle_iff_sub_mem ?_).2 ?_
            · rw [hval]; exact Nat.le_add_right _ _
            · rw [hval]
              have : x.1 + u - x.1 = u := by omega
              rw [this]; exact huS
          · -- fromNat u < y
            refine lt_of_le_of_ne ?_ ?_
            · refine (Qle_iff_sub_mem ?_).2 ?_
              · rw [hval]; omega
              · rw [hval]
                have heq : y.1 - (x.1 + u) = (y.1 - x.1) - u := by omega
                rw [heq]; exact hduS
            · intro h
              have hvaly : (fromNat u).1 = y.1 := congrArg Subtype.val h
              omega
        have hleft : ∀ z ∈ Finset.Ico x y, fromNat (toNat z) = z := by
          intro z hz
          have hmem := hto_mem z hz
          apply Subtype.ext
          show (fromNat (z.1 - x.1)).1 = z.1
          rw [fromNat_val (z.1 - x.1) hmem]
          have hxle_z : x.1 ≤ z.1 := SLe_le (Finset.mem_Ico.mp hz).1
          omega
        have hright : ∀ u ∈ T, toNat (fromNat u) = u := by
          intro u hu
          have hmem := hfrom_mem u hu
          have hval : (fromNat u).1 = x.1 + u := fromNat_val u hu
          show (fromNat u).1 - x.1 = u
          omega
        have hsum_bij :
            ∑ z ∈ Finset.Ico x y, muQ S x z =
              ∑ u ∈ T, muQ S x (fromNat u) := by
          apply Finset.sum_nbij'
            (f := fun z : QType S => muQ S x z)
            (g := fun u : ℕ => muQ S x (fromNat u))
            toNat fromNat
          · intro z hz; exact hto_mem z hz
          · intro u hu; exact hfrom_mem u hu
          · intro z hz
            exact hleft z hz
          · intro u hu
            exact hright u hu
          · intro z hz
            exact congrArg (fun w : QType S => muQ S x w) (hleft z hz).symm
        rw [hsum_bij]
        have hterm : ∀ u ∈ T, muQ S x (fromNat u) = muS S u := by
          intro u hu
          have hmem := hfrom_mem u hu
          have hult : u < y.1 - x.1 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
          have hdiff_u : (fromNat u).1 - x.1 = u := hright u hu
          have hin := ih u (by omega) x (fromNat u) (Finset.mem_Ico.mp hmem).1 hdiff_u
          simpa [hdiff_u] using hin
        rw [Finset.sum_congr rfl hterm]
        rw [muS_eq_neg_sum_range hd hd0]
  exact hmain (y.1 - x.1) x y hxy rfl

/-! ## Levels (`prop:level`, `prop:levelsum`) -/

/-- The level `ν(x) = ⌊(x+ρ)/m⌋` of `x ∈ Q(S)`. -/
def Qlevel (S : NS) (x : QType S) : ℕ := Paper28Section2.levelOf S x.1

lemma Qlevel_eq (S : NS) (x : QType S) :
    Qlevel S x = (x.1 + S.rho) / S.mult := rfl

lemma Qlevel_ge_one (S : NS) (x : QType S) : 1 ≤ Qlevel S x := by
  rw [Qlevel_eq]
  have hm := S.mult_pos
  have hxgt : S.mult < x.1 := Q_val_gt_mult x
  have hle : S.mult ≤ x.1 + S.rho := by omega
  exact (Nat.le_div_iff_mul_le hm).2 (by simpa using hle)

lemma Qlevel_le_q (S : NS) (x : QType S) : Qlevel S x ≤ S.q := by
  obtain ⟨j, hj, hlev⟩ := Paper28Section2.exists_level_of_apery x.2.1
  have hj_eq : Qlevel S x = j :=
    (Paper28Section2.inLevel_iff_levelOf S j x.1).mp hlev
  omega

/-- **Paper 16, `prop:level`**: the level map strictly increases along the
Apéry order. -/
theorem prop_level (S : NS) {x y : QType S} (hxy : x < y) :
    Qlevel S y ≥ Qlevel S x + 1 := by
  have hxy_le : x ≤ y := le_of_lt hxy
  have hxle : x.1 ≤ y.1 := SLe_le hxy_le
  have hxy_ne : x ≠ y := ne_of_lt hxy
  have hxne : x.1 ≠ y.1 := by intro h; exact hxy_ne (Subtype.ext h)
  have hxlt : x.1 < y.1 := lt_of_le_of_ne hxle hxne
  have hdS : y.1 - x.1 ∈ S := (SLe_iff_sub_mem hxle).mp hxy_le
  have hdpos : 0 < y.1 - x.1 := Nat.sub_pos_of_lt hxlt
  have hd_ge_m : S.mult ≤ y.1 - x.1 := S.mult_le hdS hdpos
  have hd_ne_m : y.1 - x.1 ≠ S.mult := by
    intro hdm
    have hy_eq : y.1 - S.mult = x.1 := by omega
    have hnot : y.1 - S.mult ∉ S := by
      have hyap := (S.mem_apery).1 y.2.1
      rcases hyap.2 with hlt | hnot
      · have := Q_val_gt_mult y; omega
      · exact hnot
    exact hnot (by rw [hy_eq]; exact Q_val_mem x)
  have hd_gt_m : S.mult < y.1 - x.1 :=
    lt_of_le_of_ne hd_ge_m (Ne.symm hd_ne_m)
  have hm := S.mult_pos
  have hy_add : y.1 + S.rho = (x.1 + S.rho) + (y.1 - x.1) := by omega
  calc
    Qlevel S x + 1 = (x.1 + S.rho) / S.mult + 1 := rfl
    _ = ((x.1 + S.rho) + S.mult) / S.mult :=
      (Nat.add_div_right (x.1 + S.rho) hm).symm
    _ ≤ ((x.1 + S.rho) + (y.1 - x.1)) / S.mult :=
      Nat.div_le_div_right (by omega)
    _ = (y.1 + S.rho) / S.mult := by rw [← hy_add]
    _ = Qlevel S y := rfl

lemma tauX_eq_sum_Qlevel (S : NS) :
    tauX S = ∑ x : QType S, (S.q - Qlevel S x) := by
  classical
  unfold tauX Paper32.tau Paper28MatchingBound.depth
  have hX : Paper32.Xap S = S.apery.erase 0 := rfl
  rw [hX]
  let s : Finset ℕ := S.apery.erase 0
  let e : QType S ≃ {n : ℕ // n ∈ s} :=
    { toFun := fun x =>
        ⟨x.1, by
          change x.1 ∈ S.apery.erase 0
          rw [Finset.mem_erase]
          exact ⟨x.2.2, x.2.1⟩⟩
      invFun := fun n =>
        ⟨n.1, by
          have hn := n.2
          change n.1 ∈ S.apery.erase 0 at hn
          rw [Finset.mem_erase] at hn
          exact ⟨hn.2, hn.1⟩⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun n => by apply Subtype.ext; rfl }
  have hsum := Fintype.sum_equiv e
    (fun x : QType S => S.q - Qlevel S x)
    (fun n : {n : ℕ // n ∈ s} => S.q - Paper28Section2.levelOf S n.1)
    (by intro x; rfl)
  rw [hsum]
  rw [Finset.sum_coe_sort s (fun n : ℕ => S.q - Paper28Section2.levelOf S n)]

/-- **Paper 16, `prop:levelsum`**: `|L| = q m - ∑_Q ν(x)`,
`τ(X) = ∑_Q (q - ν(x))`, and `τ(X) = |L| - q`. -/
theorem prop_levelsum (S : NS) :
    S.L.card = S.q * S.mult - ∑ x : QType S, Qlevel S x ∧
    tauX S = ∑ x : QType S, (S.q - Qlevel S x) ∧
    tauX S = S.L.card - S.q := by
  classical
  have htau := tauX_eq_sum_Qlevel S
  have hLq : S.L.card = S.q + tauX S :=
    (prop_eliahou10 S).1
  -- sum identity: ∑(q - ν) + ∑ν = q*(m-1)
  have hsum_add :
      (∑ x : QType S, (S.q - Qlevel S x)) + (∑ x : QType S, Qlevel S x) =
        S.q * (S.mult - 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x : QType S, ((S.q - Qlevel S x) + Qlevel S x)
          = ∑ _x : QType S, S.q := by
            apply Finset.sum_congr rfl
            intro x _
            exact Nat.sub_add_cancel (Qlevel_le_q S x)
      _ = (S.mult - 1) * S.q := by
            rw [Finset.sum_const, Finset.card_univ, Q_card]
            simp [Nat.mul_comm]
      _ = S.q * (S.mult - 1) := Nat.mul_comm _ _
  have hsum_le : ∑ x : QType S, Qlevel S x ≤ S.q * (S.mult - 1) := by
    have := hsum_add
    omega
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hqm : S.q * S.mult = S.q + S.q * (S.mult - 1) := by
    have hm : S.mult = (S.mult - 1) + 1 := by omega
    conv_lhs => rw [hm]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hL1 : S.L.card = S.q * S.mult - ∑ x : QType S, Qlevel S x := by
    rw [hLq, htau]
    omega
  have hL2 : tauX S = S.L.card - S.q := by
    have hqL : S.q ≤ S.L.card := Paper28Section2.q_le_L_card S
    omega
  exact ⟨hL1, htau, hL2⟩

/-! ## Adjoining a bottom and a top (`thm:adjoined`) -/

lemma sum_Q_le_muS (S : NS) (x : QType S) :
    (∑ y ∈ Finset.univ.filter (fun y : QType S => y ≤ x), muS S (x.1 - y.1)) =
      ∑ u ∈ (Finset.range x.1).filter (fun u => u ∈ S ∧ x.1 - u ∈ S), muS S u := by
  classical
  let T : Finset ℕ := (Finset.range x.1).filter (fun u => u ∈ S ∧ x.1 - u ∈ S)
  apply Finset.sum_bij
    (f := fun y : QType S => muS S (x.1 - y.1))
    (g := fun u : ℕ => muS S u)
    (i := fun y _ => x.1 - y.1)
  · intro y hy
    have hle : y ≤ x := (Finset.mem_filter.mp hy).2
    have hyx : y.1 ≤ x.1 := SLe_le hle
    have hsub : x.1 - y.1 ∈ S := (Qle_iff_sub_mem hyx).mp hle
    have hyS : y.1 ∈ S := Q_val_mem y
    have hypos : 0 < y.1 := Q_val_pos y
    have hlt : x.1 - y.1 < x.1 := by omega
    have hdiffS : x.1 - (x.1 - y.1) ∈ S := by
      have : x.1 - (x.1 - y.1) = y.1 := by omega
      rw [this]; exact hyS
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, hsub, hdiffS⟩
  · intro y1 hy1 y2 hy2 h
    have hle1 : y1.1 ≤ x.1 := SLe_le (Finset.mem_filter.mp hy1).2
    have hle2 : y2.1 ≤ x.1 := SLe_le (Finset.mem_filter.mp hy2).2
    apply Subtype.ext
    omega
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hult : u < x.1 := Finset.mem_range.mp hu'.1
    have huS : u ∈ S := hu'.2.1
    have hxuS : x.1 - u ∈ S := hu'.2.2
    have hypos : 0 < x.1 - u := by omega
    have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
    have hyap : x.1 - u ∈ S.apery := by
      refine prop_convex S h0 x.2.1 hxuS ?_ ?_
      · exact (SLe_zero_iff).2 hxuS
      · refine (SLe_iff_sub_mem (by omega)).2 ?_
        have : x.1 - (x.1 - u) = u := by omega
        rw [this]; exact huS
    let y : QType S := ⟨x.1 - u, hyap, ne_of_gt hypos⟩
    refine ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (Qle_iff_sub_mem ?_).2 ?_
      · change x.1 - u ≤ x.1
        omega
      · have hdiff : x.1 - y.1 = u := by
          change x.1 - (x.1 - u) = u
          omega
        rw [hdiff]; exact huS
    · show x.1 - y.1 = u
      change x.1 - (x.1 - u) = u
      omega
  · intro y hy
    rfl

lemma adjoined_Ico_bot_top_Q (S : NS) :
    Finset.Ico (⊥ : Adjoined (QType S)) (⊤ : Adjoined (QType S)) =
      insert (⊥ : Adjoined (QType S))
        (Finset.univ.image (Adjoined.mid : QType S → Adjoined (QType S))) := by
  classical
  ext w
  cases w with
  | bot =>
      simp [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image,
        Adjoined.bot_le_any, Adjoined.any_le_top, lt_of_le_of_ne]
      rfl
  | mid x =>
      simp [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image,
        Adjoined.bot_le_any, Adjoined.any_le_top, lt_of_le_of_ne]
  | top =>
      simp [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
      rfl

/-- **Paper 16, `thm:adjoined`**: for `x ∈ Q(S)`,
`μ_{Q∪{0hat}}(0hat,x) = μ_S(x)`, and
`μhat(Q(S)) = -1 - ∑_{x∈Q(S)} μ_S(x)`. -/
theorem thm_adjoined (S : NS) :
    (∀ x : QType S,
      muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S))
        (Adjoined.mid x) = muS S x.1) ∧
    muHat (P := QType S) = -1 - ∑ x : QType S, muS S x.1 := by
  classical
  have hbot : ∀ x : QType S,
      muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S))
        (Adjoined.mid x) = muS S x.1 := by
    intro x
    rw [MobiusCore.muP_adjoined_bot_mid (P := QType S) x]
    have hsum1 :
        ∑ y ∈ Finset.univ.filter (fun y : QType S => y ≤ x), muP (P := QType S) y x =
        ∑ y ∈ Finset.univ.filter (fun y : QType S => y ≤ x), muS S (x.1 - y.1) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact thm_mobius S y x (Finset.mem_filter.mp hy).2
    rw [hsum1, sum_Q_le_muS S x]
    rw [muS_eq_neg_sum_range (Q_val_mem x) (ne_of_gt (Q_val_pos x))]
  refine ⟨hbot, ?_⟩
  have hne : (⊥ : Adjoined (QType S)) ≠ (⊤ : Adjoined (QType S)) := by
    intro h; cases h
  have hmu : muHat (P := QType S) =
      -∑ z ∈ Finset.Ico (⊥ : Adjoined (QType S)) (⊤ : Adjoined (QType S)),
        muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S)) z := by
    unfold muHat
    exact muP_eq_neg_sum_Ico (P := Adjoined (QType S)) hne
  rw [hmu, adjoined_Ico_bot_top_Q S]
  have hbot_not_mem : (⊥ : Adjoined (QType S)) ∉
      Finset.univ.image (Adjoined.mid : QType S → Adjoined (QType S)) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨x, -, hx⟩
    cases hx
  rw [Finset.sum_insert hbot_not_mem]
  have hsum_image :
      ∑ w ∈ Finset.univ.image (Adjoined.mid : QType S → Adjoined (QType S)),
        muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S)) w =
      ∑ x : QType S,
        muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S)) (Adjoined.mid x) := by
    rw [Finset.sum_image]
    intro x _ y _ h
    exact Adjoined.mid.inj h
  rw [hsum_image]
  rw [Finset.sum_congr rfl (fun x _ => hbot x)]
  rw [muP_self (P := Adjoined (QType S))]
  ring

/-- **Paper 16, `thm:mobiusum`**: the Möbius sum over comparable pairs of
`Q(S)` equals `1 + μhat(Q(S)) = Z_Q(0) = -∑_{x∈Q(S)} μ_S(x)`. -/
theorem thm_mobiusum (S : NS) :
    (∑ x : QType S, ∑ y : QType S, if x ≤ y then muQ S x y else 0) =
        1 + muHat (P := QType S) ∧
    (1 + muHat (P := QType S)) = zetaPolyZero (P := QType S) ∧
    (1 + muHat (P := QType S)) = -∑ x : QType S, muS S x.1 := by
  classical
  have h := MobiusCore.lem_zeta0 (P := QType S)
  have ha := thm_adjoined S
  have hmuQ : ∀ x y : QType S, muQ S x y = muP (P := QType S) x y := by
    intro x y
    unfold muQ muP
    rfl
  have hsumEq :
      (∑ x : QType S, ∑ y : QType S, if x ≤ y then muQ S x y else 0) =
      ∑ x : QType S, ∑ y : QType S,
        if x ≤ y then muP (P := QType S) x y else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : x ≤ y
    · rw [if_pos hxy, if_pos hxy, hmuQ x y]
    · rw [if_neg hxy, if_neg hxy]
  refine ⟨?_, h.2, ?_⟩
  · rw [hsumEq]
    exact h.1
  · rw [ha.2]
    ring

end

end Paper16
end NumericalSemigroup

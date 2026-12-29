import NumericalSemigroup.Paper16Hall

/-!
# Paper 16: general Möbius-sum identities

This module proves Lemma `lem:zeta0` for every finite nonempty poset:
`∑_{x≤y} μ_P(x,y) = 1 + μhat(P) = Z_P(0)`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16
namespace MobiusCore

noncomputable section

section FinitePoset

variable {P : Type*} [PartialOrder P] [Fintype P]
attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma adjoined_bot_lt_mid (x : P) : (⊥ : Adjoined P) < Adjoined.mid x :=
  lt_of_le_of_ne Adjoined.bot_le_any (by intro h; cases h)

lemma adjoined_mid_lt_mid_iff {a b : P} :
    (Adjoined.mid a : Adjoined P) < Adjoined.mid b ↔ a < b := by
  constructor
  · intro h
    have hle : a ≤ b := Adjoined.mid_le_mid.mp (le_of_lt h)
    have hne : a ≠ b := by
      intro hab
      subst hab
      exact (lt_irrefl _ h)
    exact lt_of_le_of_ne hle hne
  · intro h
    refine lt_of_le_of_ne (Adjoined.mid_le_mid.mpr (le_of_lt h)) ?_
    intro hh
    cases hh
    exact (lt_irrefl _ h)

lemma adjoined_not_top_le_mid (x : P) : ¬ ((⊤ : Adjoined P) ≤ Adjoined.mid x) := by
  intro h
  exact (by
    -- `top ≤ mid x` unfolds to false
    change False at h
    exact h)

lemma adjoined_not_top_lt_mid (x : P) : ¬ ((⊤ : Adjoined P) < Adjoined.mid x) := by
  intro h
  exact adjoined_not_top_le_mid x (le_of_lt h)

/-- The interval `[⊥, mid x]` in `P^∧` decomposes as `{⊥}` plus the images of
the strict lower cone `{z < x}` of `P`. -/
lemma adjoined_Ico_bot_mid (x : P) :
    Finset.Ico (⊥ : Adjoined P) (Adjoined.mid x) =
      insert (⊥ : Adjoined P)
        ((Finset.univ.filter (fun z : P => z < x)).image Adjoined.mid) := by
  ext w
  rw [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hle, hlt⟩
    cases w with
    | bot => exact Or.inl rfl
    | mid z =>
        right
        refine ⟨z, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, adjoined_mid_lt_mid_iff.mp hlt⟩
    | top => exact False.elim (adjoined_not_top_lt_mid x hlt)
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨Adjoined.bot_le_any, adjoined_bot_lt_mid x⟩
    · have hzlt : z < x := (Finset.mem_filter.mp hz).2
      exact ⟨Adjoined.bot_le_any, adjoined_mid_lt_mid_iff.mpr hzlt⟩

/-- The interval `[⊥,⊤]` in `P^∧` is the whole adjointed poset. -/
lemma adjoined_Icc_bot_top :
    Finset.Icc (⊥ : Adjoined P) (⊤ : Adjoined P) = Finset.univ := by
  ext w
  simp only [Finset.mem_Icc, Finset.mem_univ, iff_true]
  exact ⟨Adjoined.bot_le_any, Adjoined.any_le_top⟩

/-- Möbius value from the adjoined bottom:
`μ_{P^∧}(⊥, x) = -∑_{y≤x} μ_P(y,x)`. -/
lemma muP_adjoined_bot_mid (x : P) :
    muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid x) =
      -∑ y ∈ Finset.univ.filter (fun y : P => y ≤ x), muP (P := P) y x := by
  classical
  -- strong induction on the size of the lower cone of `x`
  let cone (z : P) : Finset P := Finset.univ.filter (fun y : P => y ≤ z)
  let motive : ℕ → Prop := fun n =>
    ∀ x : P, (cone x).card = n →
      muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid x) =
        -∑ y ∈ cone x, muP (P := P) y x
  have hmain : ∀ n, motive n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcard
      have hne : (⊥ : Adjoined P) ≠ Adjoined.mid x := by intro h; cases h
      rw [muP_eq_neg_sum_Ico (P := Adjoined P) hne]
      rw [adjoined_Ico_bot_mid x]
      have hbot_not_mem : (⊥ : Adjoined P) ∉
          (Finset.univ.filter (fun z : P => z < x)).image Adjoined.mid := by
        intro h
        rcases Finset.mem_image.mp h with ⟨z, -, hz⟩
        cases hz
      rw [Finset.sum_insert hbot_not_mem]
      have hsum_image :
          ∑ w ∈ (Finset.univ.filter (fun z : P => z < x)).image Adjoined.mid,
            muP (P := Adjoined P) (⊥ : Adjoined P) w =
          ∑ z ∈ Finset.univ.filter (fun z : P => z < x),
            muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid z) := by
        rw [Finset.sum_image]
        intro z₁ _ z₂ _ h
        exact Adjoined.mid.inj h
      rw [hsum_image]
      rw [muP_self]
      have hlower : ∀ z ∈ Finset.univ.filter (fun z : P => z < x),
          muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid z) =
            -∑ y ∈ cone z, muP (P := P) y z := by
        intro z hz
        have hzlt : z < x := (Finset.mem_filter.mp hz).2
        have hssub : cone z ⊂ cone x := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, by simp [cone], ?_⟩
            intro hx
            have hle : x ≤ z := (Finset.mem_filter.mp hx).2
            exact (not_le_of_gt hzlt) hle
          · intro a ha
            simp only [cone, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha.trans (le_of_lt hzlt)
        have hltcard : (cone z).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hssub
        exact ih (cone z).card hltcard z rfl
      rw [Finset.sum_congr rfl hlower]
      let S : Finset P := Finset.univ.filter (fun z : P => z < x)
      have hconex : cone x = insert x S := by
        ext y
        simp only [cone, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · intro hy
          rcases eq_or_lt_of_le hy with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr hlt
        · rintro (rfl | hlt)
          · exact le_rfl
          · exact le_of_lt hlt
      have hx_not_mem : x ∉ S := by
        intro h; exact (lt_irrefl x) (Finset.mem_filter.mp h).2
      have hrec : ∀ y ∈ S, muP (P := P) y x = -∑ z ∈ Finset.Ico y x, muP (P := P) y z := by
        intro y hy
        have hyx : y ≠ x := ne_of_lt (Finset.mem_filter.mp hy).2
        exact muP_eq_neg_sum_Ico (P := P) hyx
      have hdouble :
          ∑ z ∈ S, ∑ y ∈ cone z, muP (P := P) y z =
          ∑ y ∈ S, ∑ z ∈ Finset.Ico y x, muP (P := P) y z := by
        calc
          ∑ z ∈ S, ∑ y ∈ cone z, muP (P := P) y z
              = ∑ p ∈ S.sigma (fun z => cone z), muP (P := P) p.2 p.1 :=
                (Finset.sum_sigma' S (fun z => cone z) (fun z y => muP (P := P) y z))
          _ = ∑ p ∈ S.sigma (fun y => Finset.Ico y x), muP (P := P) p.1 p.2 := by
                apply Finset.sum_nbij'
                  (fun p : Σ z : P, P => (⟨p.2, p.1⟩ : Σ y : P, P))
                  (fun p : Σ y : P, P => (⟨p.2, p.1⟩ : Σ z : P, P))
                · intro p hp
                  rw [Finset.mem_sigma] at hp ⊢
                  have hp1 : p.1 ∈ S := hp.1
                  have hp2 : p.2 ∈ cone p.1 := hp.2
                  have hp1x : p.1 < x := (Finset.mem_filter.mp hp1).2
                  have hp2le : p.2 ≤ p.1 := (Finset.mem_filter.mp hp2).2
                  refine ⟨?_, ?_⟩
                  · exact Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, lt_of_le_of_lt hp2le hp1x⟩
                  · rw [Finset.mem_Ico]
                    exact ⟨hp2le, hp1x⟩
                · intro p hp
                  rw [Finset.mem_sigma] at hp ⊢
                  have hp1 : p.1 ∈ S := hp.1
                  have hp2 : p.2 ∈ Finset.Ico p.1 x := hp.2
                  have hp2' := Finset.mem_Ico.mp hp2
                  change p.2 ∈ S ∧ p.1 ∈ cone p.2
                  refine ⟨?_, ?_⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2'.2⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2'.1⟩
                · intro p hp; rfl
                · intro p hp; rfl
                · intro p hp; rfl
          _ = ∑ y ∈ S, ∑ z ∈ Finset.Ico y x, muP (P := P) y z :=
                (Finset.sum_sigma' S (fun y => Finset.Ico y x) (fun y z => muP (P := P) y z)).symm
      -- expand the right-hand side and identify it with the left-hand side
      rw [hconex, Finset.sum_insert hx_not_mem]
      rw [muP_self (P := P)]
      rw [Finset.sum_congr rfl hrec]
      rw [Finset.sum_neg_distrib]
      rw [Finset.sum_neg_distrib]
      rw [hdouble]

  exact hmain (cone x).card x rfl

/-- Sum of a function over `Adjoined P` splits into bottom, middle and top. -/
lemma sum_adjoined (f : Adjoined P → ℤ) :
    ∑ z : Adjoined P, f z =
      f ⊥ + (∑ x : P, f (Adjoined.mid x)) + f ⊤ := by
  classical
  let e : Adjoined P ≃ Option (Option P) :=
    { toFun := fun z =>
        match z with
        | Adjoined.bot => some none
        | Adjoined.mid x => some (some x)
        | Adjoined.top => none
      invFun := fun o =>
        match o with
        | none => Adjoined.top
        | some none => Adjoined.bot
        | some (some x) => Adjoined.mid x
      left_inv := by intro z; cases z <;> rfl
      right_inv := by
        intro o
        cases o with
        | none => rfl
        | some o => cases o <;> rfl }
  let g : Option (Option P) → ℤ := fun o =>
    match o with
    | none => f Adjoined.top
    | some none => f Adjoined.bot
    | some (some x) => f (Adjoined.mid x)
  calc
    ∑ z : Adjoined P, f z = ∑ o : Option (Option P), g o := by
      apply Fintype.sum_equiv e f g
      intro z
      cases z <;> rfl
    _ = g none + ∑ o : Option P, g (some o) := Fintype.sum_option g
    _ = g none + (g (some none) + ∑ x : P, g (some (some x))) := by
      rw [Fintype.sum_option (fun o : Option P => g (some o))]
    _ = f Adjoined.top + (f Adjoined.bot +
          ∑ x : P, f (Adjoined.mid x)) := by
      simp only [g]
    _ = f Adjoined.bot + (∑ x : P, f (Adjoined.mid x)) + f Adjoined.top := by
      abel

/-- The general Möbius-sum identity for a finite nonempty poset:
`∑_{x≤y} μ_P(x,y) = 1 + μhat(P)`. -/
theorem sum_muP_eq_one_add_muHat :
    (∑ x : P, ∑ y : P, if x ≤ y then muP (P := P) x y else 0) =
      1 + muHat (P := P) := by
  classical
  -- swap the two sums so the inner sum is over the lower cone
  have hswap :
      (∑ x : P, ∑ y : P, if x ≤ y then muP (P := P) x y else 0) =
      ∑ y : P, ∑ x : P, if x ≤ y then muP (P := P) x y else 0 :=
    Finset.sum_comm
  rw [hswap]
  have hcone : ∀ y : P,
      (∑ x : P, if x ≤ y then muP (P := P) x y else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : P => x ≤ y), muP (P := P) x y := by
    intro y
    rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun y _ => hcone y)]
  have hbot : ∀ y : P,
      muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid y) =
        -∑ x ∈ Finset.univ.filter (fun x : P => x ≤ y), muP (P := P) x y :=
    fun y => muP_adjoined_bot_mid y
  have hstep : ∀ y : P,
      (∑ x ∈ Finset.univ.filter (fun x : P => x ≤ y), muP (P := P) x y) =
        - muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid y) := by
    intro y
    linarith [hbot y]
  rw [Finset.sum_congr rfl (fun y _ => hstep y)]
  rw [Finset.sum_neg_distrib]
  -- the Möbius sum in `Adjoined P` over the interval `[⊥,⊤]` is zero
  have hsum0 : ∑ z : Adjoined P, muP (P := Adjoined P) (⊥ : Adjoined P) z = 0 := by
    have h := muP_sum_Icc_right (P := Adjoined P) (⊥ : Adjoined P) (⊤ : Adjoined P)
    rw [adjoined_Icc_bot_top] at h
    have hne : (⊥ : Adjoined P) ≠ (⊤ : Adjoined P) := by intro heq; cases heq
    rw [if_neg hne] at h
    exact h
  have hsplit := sum_adjoined (fun z : Adjoined P =>
    muP (P := Adjoined P) (⊥ : Adjoined P) z)
  rw [hsum0] at hsplit
  have hbot_val : muP (P := Adjoined P) (⊥ : Adjoined P) (⊥ : Adjoined P) = 1 :=
    muP_self (P := Adjoined P) (⊥ : Adjoined P)
  have htop_val : muP (P := Adjoined P) (⊥ : Adjoined P) (⊤ : Adjoined P) =
      muHat (P := P) := rfl
  rw [hbot_val, htop_val] at hsplit
  -- hsplit : 0 = 1 + ∑ x, μ(⊥, mid x) + μhat
  linear_combination hsplit

/-- **Paper 16, Lemma `lem:zeta0`**: for a finite nonempty poset `P`,
`∑_{x≤y} μ_P(x,y) = 1 + μhat(P) = Z_P(0)`. -/
theorem lem_zeta0 :
    (∑ x : P, ∑ y : P, if x ≤ y then muP (P := P) x y else 0) =
      1 + muHat (P := P) ∧
    (1 + muHat (P := P)) = zetaPolyZero (P := P) := by
  refine ⟨sum_muP_eq_one_add_muHat, ?_⟩
  have h := NumericalSemigroup.Paper16.Hall.muHat_eq_neg_one_add_zetaPolyZero (P := P)
  linarith

end FinitePoset

end

end MobiusCore
end Paper16
end NumericalSemigroup

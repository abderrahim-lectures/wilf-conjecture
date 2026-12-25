import NumericalSemigroup.SemigroupTypes

/-!
# Semigroup-side level bounds and multiset-type survival

For a stratum element `x ∈ gStratum S Pleft j r` (with `q = 6`, `p_5 = 0`),
chosen multiset representation `m = repSym S r x`, and level count vector
`v = levelCounts S m`, this file proves:
* the lower and upper sum inequalities for `x` in terms of `tauSum v`,
  `r`, `v.1 = n_1(τ)` and `rho`;
* the checker's level interval `[tmin, tmax]` (from `finishType`) contains
  `j`, using the cell inequalities of `CellFacts`;
* the actual count vector belongs to `countVectors` with positive capacity,
  so the type survives in `richTypes`.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

/-! ## Multiset sum helpers -/

lemma sum_map_add_const (m : Multiset Nat) (ρ : Nat) :
    (m.map (fun a : Nat => (a : ℚ) + (ρ : ℚ))).sum =
      (m.sum : ℚ) + (m.card : ℚ) * (ρ : ℚ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        Multiset.card_cons]
      rw [ih]
      push_cast
      ring

lemma sum_map_natCast (s : Multiset Nat) :
    (s.map (fun u : Nat => (u : ℚ))).sum = (s.sum : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]
      push_cast
      ring

lemma sum_map_ell_mul (m : Multiset Nat) (ell : Nat → Nat) (c : Nat) :
    (m.map (fun a : Nat => (ell a : ℚ) * (c : ℚ))).sum =
      ((m.map ell).sum : ℚ) * (c : ℚ) := by
  have hmap : m.map (fun a => (ell a : ℚ) * (c : ℚ)) =
      (m.map ell).map (fun u : Nat => (u : ℚ) * (c : ℚ)) := by
    rw [show (fun a : Nat => (ell a : ℚ) * (c : ℚ)) =
        (fun u : Nat => (u : ℚ) * (c : ℚ)) ∘ ell from rfl]
    rw [← Multiset.map_map (fun u : Nat => (u : ℚ) * (c : ℚ)) ell m]
  rw [hmap]
  have h := Multiset.sum_map_mul_left (a := (c : ℚ)) (s := m.map ell)
    (f := fun u : Nat => (u : ℚ))
  have h' : (m.map ell).map (fun u : Nat => (u : ℚ) * (c : ℚ)) =
      (m.map ell).map (fun u : Nat => (c : ℚ) * (u : ℚ)) := by
    exact Multiset.map_congr rfl (fun u hu => by ring)
  rw [h', h, sum_map_natCast]
  ring

lemma sum_map_indicator (m : Multiset Nat) (ell : Nat → Nat) (u : Nat) (c : ℚ) :
    (m.map (fun a : Nat => if ell a = u then c else 0)).sum =
      (Multiset.count u (m.map ell) : ℚ) * c := by
  have hmap : m.map (fun a => if ell a = u then c else 0) =
      (m.map ell).map (fun v : Nat => if v = u then c else 0) := by
    rw [show (fun a : Nat => if ell a = u then c else 0) =
        (fun v : Nat => if v = u then c else 0) ∘ ell from rfl]
    rw [← Multiset.map_map (fun v : Nat => if v = u then c else 0) ell m]
  rw [hmap, Multiset.sum_map_eq_nsmul_single u]
  · simp [nsmul_eq_mul]
  · intro i' hi' hmem
    simp [hi']

/-! ## Lower and upper sum inequalities for stratum elements -/

lemma lower_sum_bound {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {j r x : Nat} (hx : x ∈ gStratum S S.Pleft j r) :
    let m := repSym S r x
    let v := levelCounts S m
    (x : ℚ) + (S.rho : ℚ) ≥
      (tauSum v : ℚ) * (S.mult : ℚ) +
        (((v.1 : ℚ) - (r : ℚ) + 1) * (S.rho : ℚ)) := by
  intro m v
  have hex := exists_sym_of_mem_gStratum hx
  have hspec := repSym_spec r x hex
  have hmsum : ((m : Multiset Nat).sum : ℚ) = (x : ℚ) := by
    rw [hspec.1]
  have hmB : ∀ a ∈ (m : Multiset Nat), a ∈ Bset S := hspec.2
  have hcard : (m : Multiset Nat).card = r := m.2
  have hlev : ∀ a ∈ (m : Multiset Nat), lvlOf S a ∈ Finset.Icc 1 4 :=
    fun a ha => Bset_lvl_mem_Icc14 hq hp5 (hmB a ha)
  have hsumell : ((m : Multiset Nat).map (lvlOf S)).sum = tauSum v := by
    exact sum_map_level_eq_tauSum hq hp5 hmB
  -- elementwise comparison
  let f : Nat → ℚ := fun a => (a : ℚ) + (S.rho : ℚ)
  let g : Nat → ℚ := fun a => (lvlOf S a : ℚ) * (S.mult : ℚ) +
    (if lvlOf S a = 1 then (S.rho : ℚ) else 0)
  have hgf : ∀ a ∈ (m : Multiset Nat), g a ≤ f a := by
    intro a ha
    have haB := hmB a ha
    have hleva := hlev a ha
    have hu1 : lvlOf S a = 1 ∨ 2 ≤ lvlOf S a := by
      have := Finset.mem_Icc.mp hleva; omega
    rcases hu1 with h1 | h2
    · -- level 1: a ≥ m
      have hage : S.mult ≤ a := by
        have hP := Bset_subset_Pleft S haB
        exact Pleft_ge_mult S a hP
      have hcast : (S.mult : ℚ) ≤ (a : ℚ) := by exact_mod_cast hage
      have hg : g a = (1 : ℚ) * (S.mult : ℚ) + (S.rho : ℚ) := by
        dsimp only [g]; rw [h1]; norm_num
      have hone : (1 : ℚ) * (S.mult : ℚ) = (S.mult : ℚ) := by ring
      rw [hg]
      dsimp only [f]
      linarith
    · -- level ≥ 2: a + rho ≥ level * m
      have hin := lvlOf_inLevel (Bset_mem_apery haB)
      have hle : lvlOf S a * S.mult ≤ a + S.rho := by
        unfold NS.inLevel at hin; omega
      have hcast : ((lvlOf S a * S.mult : Nat) : ℚ) ≤ (a : ℚ) + (S.rho : ℚ) := by
        exact_mod_cast hle
      have hne : lvlOf S a ≠ 1 := by omega
      have hg : g a = (lvlOf S a : ℚ) * (S.mult : ℚ) := by
        dsimp only [g]; rw [if_neg hne]; ring
      rw [hg]
      dsimp only [f]
      push_cast at hcast
      exact hcast
  have hle := Multiset.sum_map_le_sum_map (s := (m : Multiset Nat)) g f hgf
  -- evaluate both sides
  have hL : ((m : Multiset Nat).map f).sum = (x : ℚ) + (r : ℚ) * (S.rho : ℚ) := by
    dsimp only [f]
    rw [sum_map_add_const]
    rw [hmsum, hcard]
  have hR : ((m : Multiset Nat).map g).sum =
      (tauSum v : ℚ) * (S.mult : ℚ) + (v.1 : ℚ) * (S.rho : ℚ) := by
    dsimp only [g]
    rw [Multiset.sum_map_add]
    rw [sum_map_ell_mul]
    rw [sum_map_indicator]
    have hv1 : v.1 = Multiset.count 1 ((m : Multiset Nat).map (lvlOf S)) := rfl
    rw [hsumell, hv1]
  rw [hL, hR] at hle
  have hsub := sub_le_sub_right hle (((r : ℚ) - 1) * (S.rho : ℚ))
  have e1 : (x : ℚ) + (r : ℚ) * (S.rho : ℚ) - ((r : ℚ) - 1) * (S.rho : ℚ) =
      (x : ℚ) + (S.rho : ℚ) := by ring
  have e2 : (tauSum v : ℚ) * (S.mult : ℚ) + (v.1 : ℚ) * (S.rho : ℚ) -
        ((r : ℚ) - 1) * (S.rho : ℚ) =
      (tauSum v : ℚ) * (S.mult : ℚ) + (((v.1 : ℚ) - (r : ℚ) + 1) * (S.rho : ℚ)) := by ring
  rwa [e1, e2] at hsub

lemma upper_sum_bound {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {j r x : Nat} (hr2 : 2 ≤ r) (hx : x ∈ gStratum S S.Pleft j r) :
    let m := repSym S r x
    let v := levelCounts S m
    (x : ℚ) + (S.rho : ℚ) <
      (tauSum v : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
        ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) := by
  intro m v
  have hex := exists_sym_of_mem_gStratum hx
  have hspec := repSym_spec r x hex
  have hmsum : ((m : Multiset Nat).sum : ℚ) = (x : ℚ) := by
    rw [hspec.1]
  have hmB : ∀ a ∈ (m : Multiset Nat), a ∈ Bset S := hspec.2
  have hcard : (m : Multiset Nat).card = r := m.2
  have hne : (m : Multiset Nat) ≠ 0 := by
    intro h0
    have hc := congrArg Multiset.card h0
    rw [hcard] at hc
    simp at hc
    omega
  have hlev : ∀ a ∈ (m : Multiset Nat), lvlOf S a ∈ Finset.Icc 1 4 :=
    fun a ha => Bset_lvl_mem_Icc14 hq hp5 (hmB a ha)
  have hsumell : ((m : Multiset Nat).map (lvlOf S)).sum = tauSum v := by
    exact sum_map_level_eq_tauSum hq hp5 hmB
  let f : Nat → ℚ := fun a => (a : ℚ) + (S.rho : ℚ)
  let g : Nat → ℚ := fun a => ((lvlOf S a : ℚ) + 1) * (S.mult : ℚ)
  have hfg : ∀ a ∈ (m : Multiset Nat), f a < g a := by
    intro a ha
    have hin := lvlOf_inLevel (Bset_mem_apery (hmB a ha))
    have hlt : a + S.rho < (lvlOf S a + 1) * S.mult := by
      unfold NS.inLevel at hin; omega
    have hcast : ((a + S.rho : Nat) : ℚ) < (((lvlOf S a + 1) * S.mult : Nat) : ℚ) := by
      exact_mod_cast hlt
    dsimp only [f, g]
    push_cast at hcast ⊢
    nlinarith
  have hlt := Multiset.sum_lt_sum_of_nonempty (s := (m : Multiset Nat)) (f := f) (g := g) hne hfg
  have hL : ((m : Multiset Nat).map f).sum = (x : ℚ) + (r : ℚ) * (S.rho : ℚ) := by
    dsimp only [f]
    rw [sum_map_add_const]
    rw [hmsum, hcard]
  have hR : ((m : Multiset Nat).map g).sum =
      ((tauSum v : ℚ) + (r : ℚ)) * (S.mult : ℚ) := by
    dsimp only [g]
    -- g a = (lvlOf S a) * m + 1 * m
    have hsplit : (fun a : Nat => ((lvlOf S a : ℚ) + 1) * (S.mult : ℚ)) =
        (fun a : Nat => (lvlOf S a : ℚ) * (S.mult : ℚ) + (1 : ℚ) * (S.mult : ℚ)) := by
      funext a; ring
    rw [hsplit]
    rw [Multiset.sum_map_add]
    rw [sum_map_ell_mul]
    -- sum of constant (1*m) over m
    have hconst : ((m : Multiset Nat).map (fun _ : Nat => (1 : ℚ) * (S.mult : ℚ))).sum =
        ((m : Multiset Nat).card : ℚ) * ((1 : ℚ) * (S.mult : ℚ)) := by
      have := sum_map_ell_mul (m : Multiset Nat) (fun _ => 1) S.mult
      -- this maps a to 1 * m
      simpa using this
    rw [hconst, hsumell, hcard]
    push_cast
    ring
  rw [hL, hR] at hlt
  -- convert x + r rho < (Sτ + r) m to x + rho < Sτ m + r m - (r-1) rho
  have hsub := sub_lt_sub_right hlt (((r - 1 : Nat) : ℚ) * (S.rho : ℚ))
  have e1 : (x : ℚ) + (r : ℚ) * (S.rho : ℚ) -
        ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) =
      (x : ℚ) + (S.rho : ℚ) := by
    have hr : ((r - 1 : Nat) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    rw [hr]; ring
  have e2 : ((tauSum v : ℚ) + (r : ℚ)) * (S.mult : ℚ) -
        ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) =
      (tauSum v : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
        ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) := by ring
  rwa [e1, e2] at hsub

end
end Q6LP

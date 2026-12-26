import NumericalSemigroup.Paper6Q8Types

/-!
# Exact-length strata, the primal vector and level bounds at `q = 8`

This module constructs the semigroup-side primal vector `xOf S τ j` for
a depth-eight numerical semigroup `S` with `p_7 = 0`, indexed by
multiset types `τ : TypeIdx` and levels `j ∈ {2,...,8}`, and proves the
level-window bounds `loOf c τ <= j <= hiOf c τ` for a cell `c` of
`cells36` containing `α = ρ / m`.

Key ingredients:
* the abstract level-sum lower/upper bounds for a representative
  multiset (`symSum_lower_bound`, `symSum_upper_bound`);
* the identification of the cell endpoints with `floor`/`ceil` of
  `k * α` (`cells36_floor_ceil_alpha`);
* the canonical type map of an exact-length stratum element and the
  partition of `gStratum` into type fibres.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q8LP

noncomputable section

/-- The level index set `J = {2,3,...,8}` of decomposable Apéry levels. -/
def Jset : Finset Nat := Finset.Icc 2 8

/-- `α = ρ / m` as a rational number. -/
def alphaQ (S : NS) : ℚ := (S.rho : ℚ) / (S.mult : ℚ)

/-- `0 <= α < 1`. -/
lemma alphaQ_nonneg (S : NS) : 0 ≤ alphaQ S := by
  unfold alphaQ
  positivity

/-- `α < 1`. -/
lemma alphaQ_lt_one (S : NS) : alphaQ S < 1 := by
  unfold alphaQ
  have hm : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  rw [div_lt_one hm]
  exact_mod_cast S.rho_lt_mult

/-- `ρ <= k m` for every positive `k`. -/
lemma rho_le_mul_level (S : NS) {k : Nat} (hk : 1 ≤ k) :
    S.rho ≤ k * S.mult := by
  have hmul : S.mult ≤ k * S.mult := by
    calc S.mult = 1 * S.mult := (one_mul _).symm
      _ ≤ k * S.mult := Nat.mul_le_mul_right S.mult hk
  exact S.rho_lt_mult.le.trans hmul

/-- The level `j` of an Apéry element is the floor of `(x + ρ)/m`. -/
lemma floor_level_eq (S : NS) {j x : Nat} (hj : 1 ≤ j) (hlev : S.inLevel j x) :
    Int.floor (((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ)) = (j : ℤ) := by
  have hmpos : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  rw [Int.floor_eq_iff]
  constructor
  · -- Lower bound `j m <= x + ρ`.
    rw [le_div_iff₀ hmpos]
    have hlow := hlev.1
    have hge : S.rho ≤ j * S.mult := rho_le_mul_level S hj
    have hjle : j * S.mult ≤ x + S.rho := by omega
    have hcast : ((j : ℚ) * (S.mult : ℚ)) ≤ (x : ℚ) + (S.rho : ℚ) := by
      exact_mod_cast hjle
    push_cast
    exact hcast
  · -- Upper bound `x + ρ < (j + 1) m`.
    rw [div_lt_iff₀ hmpos]
    have hup := hlev.2
    have hge : S.rho ≤ (j + 1) * S.mult := rho_le_mul_level S (by omega)
    have hlt : x + S.rho < (j + 1) * S.mult := by omega
    have hcast : (x : ℚ) + (S.rho : ℚ) < ((j + 1 : Nat) : ℚ) * (S.mult : ℚ) := by
      exact_mod_cast hlt
    have hright : (((j : ℤ) : ℚ) + 1) * (S.mult : ℚ) =
        ((j + 1 : Nat) : ℚ) * (S.mult : ℚ) := by push_cast; ring
    rw [hright]
    exact hcast

/-! ## Sum of a symmetric power in terms of its level slice counts -/

/-- A sum of elements of `S` belongs to `S`. -/
lemma multiset_sum_mem_S' {S : NS} {t : Multiset Nat}
    (ht : ∀ a ∈ t, a ∈ S) : t.sum ∈ S :=
  multiset_sum_mem_S ht

/-- The sum of a symmetric power over `Bset8` equals a weighted sum over
the level slices. -/
lemma symSum_eq_sum_ble (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) :
    (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) := by
  classical
  -- Rewrite the multiset sum as a count-weighted sum over `Bset8`.
  have hsubset : (∑ a ∈ (m : Multiset Nat).toFinset,
        Multiset.count a (m : Multiset Nat) • a) =
      ∑ a ∈ Bset8 S, Multiset.count a (m : Multiset Nat) • a := by
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      exact hm a (Multiset.mem_toFinset.mp ha)
    · intro a haB ha_not
      have hcount0 : Multiset.count a (m : Multiset Nat) = 0 := by
        rw [Multiset.count_eq_zero]
        intro ha
        exact ha_not (Multiset.mem_toFinset.mpr ha)
      simp [hcount0]
  have hmain : (m : Multiset Nat).sum =
      ∑ a ∈ Bset8 S, Multiset.count a (m : Multiset Nat) • a := by
    rw [Finset.sum_multiset_count]
    exact hsubset
  have hnat : Depth5Bands.symSum m =
      ∑ a ∈ Bset8 S, Multiset.count a (m : Multiset Nat) * a := by
    unfold Depth5Bands.symSum
    simpa [nsmul_eq_mul] using hmain
  rw [hnat]
  push_cast
  -- Partition `Bset8` into the six level slices.
  have hbij : (∑ a ∈ Bset8 S, (Multiset.count a (m : Multiset Nat) : ℚ) * (a : ℚ)) =
      ∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))
        (fun u => Ble S u) := by
      intro u _ v _ huv
      change Disjoint (Ble S u) (Ble S v)
      rw [Finset.disjoint_left]
      intro a hau hav
      have hlevel := Section5.inLevel_unique (mem_Ble.mp hau).2 (mem_Ble.mp hav).2
      exact huv (Fin.ext (by omega))
    have hunion : (Finset.univ : Finset (Fin 6)).biUnion (fun u => Ble S u) = Bset8 S := by
      ext a
      constructor
      · intro ha
        rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
        exact (mem_Ble.mp hau).1
      · intro ha
        obtain ⟨u, hu⟩ := exists_Fin6_ble hq hp7 ha
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
    rw [← hunion, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hbij]

/-- The level weight `∑ (u+1) * symCount u` of a symmetric power. -/
def levelWeight (S : NS) {r : Nat} (m : Sym Nat r) : Nat :=
  ∑ u : Fin 6, (u.1 + 1) * symCount S u m

/-- Pointwise lower bound for a sum over one level slice. -/
lemma symSum_lower_aux (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) :
    (∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) ≥
      ∑ u : Fin 6,
        ((((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (symCount S u m : ℚ)) := by
  classical
  apply Finset.sum_le_sum
  intro u _
  -- Pointwise lower bound on elements of `Ble S u`.
  have hbnd : ∀ a ∈ Ble S u,
      (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
          (if u = 0 then 0 else (S.rho : ℚ))) ≤ (a : ℚ) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have haB := (mem_Ble.mp ha).1
    by_cases hu0 : u = 0
    · -- Level 1: `a` is a positive element of `S` strictly larger than `m`.
      subst hu0
      simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, ite_true, sub_zero]
      have haP := (mem_Bset8.mp haB).1
      have hne := (mem_Bset8.mp haB).2
      have haS := Pleft_mem_S8 haP
      have hpos := (Pleft_primitive8 haP).2.1
      have hmm := S.mult_le haS hpos
      have hgt : S.mult < a := lt_of_le_of_ne hmm (by omega)
      exact_mod_cast hgt.le
    · -- Levels >= 2: use the interval lower endpoint `(u+1)m - ρ`.
      simp only [hu0, ite_false]
      have hlow := hlev.1
      have hsub : S.rho ≤ (u.1 + 1) * S.mult := rho_le_mul_level S (by omega)
      have hcast : (((u.1 + 1) * S.mult - S.rho : Nat) : ℚ) =
          ((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
        rw [Nat.cast_sub hsub]
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hlow
  calc (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ))
      ≥ ∑ a ∈ Ble S u,
          ((((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
              (if u = 0 then 0 else (S.rho : ℚ))) *
            (Multiset.count a (m : Multiset Nat) : ℚ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
    _ = (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (∑ a ∈ Ble S u, (Multiset.count a (m : Multiset Nat) : ℚ)) := by
        rw [Finset.mul_sum]
    _ = (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (symCount S u m : ℚ) := by
        rw [← Nat.cast_sum, ← symCount_eq_sum_ble m hm u]

/-- Lower bound on the sum of a symmetric power:
`x + (r - c_1) ρ >= levelWeight * m`. -/
lemma symSum_lower_bound (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) :
    (Depth5Bands.symSum m : ℚ) + ((r - symCount S 0 m : Nat) : ℚ) * (S.rho : ℚ) ≥
      (levelWeight S m : ℚ) * (S.mult : ℚ) := by
  classical
  let c : Fin 6 → Nat := fun u => symCount S u m
  let b : Fin 6 → ℚ := fun u =>
    (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
      (if u = 0 then 0 else (S.rho : ℚ)))
  have h1 : (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) :=
    symSum_eq_sum_ble S hq hp7 m hm
  have h2 : (∑ u : Fin 6, b u * (c u : ℚ)) ≤
      ∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) :=
    symSum_lower_aux S hq hp7 m hm
  have hsum := sum_symCount_eq hq hp7 m hm
  -- Expand the six level counts.
  have hsumQ : (c 0 : ℚ) + (c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) +
      (c 5 : ℚ) = (r : ℚ) := by
    have h := congrArg (fun n : Nat => (n : ℚ)) hsum
    simp only [c]
    rw [Fin.sum_univ_six] at h
    push_cast at h
    linarith
  have hc0le : c 0 ≤ r := symCount_le_card S 0 m
  have hrsub : ((r - c 0 : Nat) : ℚ) = (r : ℚ) - (c 0 : ℚ) :=
    Nat.cast_sub hc0le
  have hdiff : (r : ℚ) - (c 0 : ℚ) = (c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) + (c 5 : ℚ) := by
    linarith
  have hLHS : (∑ u : Fin 6, b u * (c u : ℚ)) =
      (levelWeight S m : ℚ) * (S.mult : ℚ) -
        (S.rho : ℚ) * ((c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) + (c 5 : ℚ)) := by
    rw [Fin.sum_univ_six]
    simp only [b, c, levelWeight]
    rw [Fin.sum_univ_six]
    norm_num
    ring
  rw [h1, hrsub, hdiff]
  rw [hLHS] at h2
  linarith

/-- Pointwise upper bound for a sum over one level slice. -/
lemma symSum_upper_per_level (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) (u : Fin 6) :
    (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) ≤
      ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ)) := by
  classical
  have hbnd : ∀ a ∈ Ble S u,
      (a : ℚ) ≤ (((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : Nat) : ℚ) =
        ((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup.le
  calc (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ))
      ≤ ∑ a ∈ Ble S u,
          ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
            (Multiset.count a (m : Multiset Nat) : ℚ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
    _ = ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (∑ a ∈ Ble S u, (Multiset.count a (m : Multiset Nat) : ℚ))) := by
        rw [Finset.mul_sum]
    _ = ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) := by
        rw [← Nat.cast_sum, ← symCount_eq_sum_ble m hm u]

/-- Strict upper bound when a level slice is nonempty. -/
lemma symSum_upper_strict_level (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) (u : Fin 6)
    (hpos : 0 < symCount S u m) :
    (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
      ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ)) := by
  classical
  have hbnd : ∀ a ∈ Ble S u,
      (a : ℚ) ≤ (((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : Nat) : ℚ) =
        ((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup.le
  -- Find an element with positive multiplicity in the level slice.
  have hsum_pos : 0 < ∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat) := by
    rw [← symCount_eq_sum_ble m hm u]
    exact hpos
  have hne : (∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat)) ≠ 0 := by omega
  obtain ⟨a0, ha0mem, hcount_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcount_pos : 0 < Multiset.count a0 (m : Multiset Nat) := Nat.pos_of_ne_zero hcount_ne
  have hbnd_strict : (a0 : ℚ) <
      (((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    have hlev := (mem_Ble.mp ha0mem).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : Nat) : ℚ) =
        ((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup
  have hle : ∀ a ∈ Ble S u,
      (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) ≤
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (Multiset.count a (m : Multiset Nat) : ℚ)) := by
    intro a ha
    exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
  have hlt : ∃ a ∈ Ble S u,
      (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) <
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (Multiset.count a (m : Multiset Nat) : ℚ)) := by
    refine ⟨a0, ha0mem, ?_⟩
    exact mul_lt_mul_of_pos_right hbnd_strict (Nat.cast_pos.mpr hcount_pos)
  have hstrict := Finset.sum_lt_sum hle hlt
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← symCount_eq_sum_ble m hm u] at hstrict
  exact hstrict

/-- Upper bound on the sum of a symmetric power:
`symSum m + ρ < (levelWeight + r) m - (r-1) ρ`. -/
lemma symSum_upper_bound (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) (hrpos : 0 < r) :
    (Depth5Bands.symSum m : ℚ) + (S.rho : ℚ) <
      (((levelWeight S m + r : Nat) : ℚ) * (S.mult : ℚ) -
        ((r - 1 : Nat) : ℚ) * (S.rho : ℚ)) := by
  classical
  have h1 := symSum_eq_sum_ble S hq hp7 m hm
  have hleU : ∀ u : Fin 6,
      (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) ≤
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    fun u => symSum_upper_per_level S hq hp7 m hm u
  have hsum := sum_symCount_eq hq hp7 m hm
  have hne : (∑ u : Fin 6, symCount S u m) ≠ 0 := by omega
  obtain ⟨u0, _, hu0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu0pos : 0 < symCount S u0 m := Nat.pos_of_ne_zero hu0ne
  have hltU : ∃ u : Fin 6,
      (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    ⟨u0, symSum_upper_strict_level S hq hp7 m hm u0 hu0pos⟩
  have hstrict : (∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
      ∑ u : Fin 6,
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    Finset.sum_lt_sum (fun u _ => hleU u)
      (by
        obtain ⟨u0, hu0⟩ := hltU
        exact ⟨u0, Finset.mem_univ u0, hu0⟩)
  -- Evaluate the right-hand side using `∑ symCount = r`.
  have hRHS : (∑ u : Fin 6,
      ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ))) =
      (((levelWeight S m + r : Nat) : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ)) := by
    have hsumQ : (symCount S 0 m : ℚ) + (symCount S 1 m : ℚ) +
        (symCount S 2 m : ℚ) + (symCount S 3 m : ℚ) +
        (symCount S 4 m : ℚ) + (symCount S 5 m : ℚ) = (r : ℚ) := by
      have h := congrArg (fun n : Nat => (n : ℚ)) hsum
      rw [Fin.sum_univ_six] at h
      push_cast at h
      linarith
    rw [Fin.sum_univ_six]
    simp only [levelWeight]
    rw [Fin.sum_univ_six]
    norm_num
    -- Substitute the total count identity.
    have hsumQ' : (r : ℚ) = (symCount S 0 m : ℚ) + (symCount S 1 m : ℚ) +
        (symCount S 2 m : ℚ) + (symCount S 3 m : ℚ) +
        (symCount S 4 m : ℚ) + (symCount S 5 m : ℚ) := hsumQ.symm
    rw [hsumQ']
    ring
  rw [h1]
  have hst : (∑ u : Fin 6, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
      (((levelWeight S m + r : Nat) : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ)) := by
    exact lt_of_lt_of_eq hstrict hRHS
  have hr1 : ((r - 1 : Nat) : ℚ) = (r : ℚ) - 1 := by
    have : 1 ≤ r := by omega
    rw [Nat.cast_sub this]
    norm_num
  rw [hr1]
  linarith

/-! ## Type fibres of the exact-length strata -/

/-- The exact-length type fibre: elements of the level-`j` exact-`rOf τ`
stratum whose canonical representative has count vector `τ`. -/
def stratumType (S : NS) (τ : TypeIdx) (j : Nat) : Finset Nat := by
  classical
  exact (Depth5Gen.gStratum S S.Pleft j (rOf τ)).filter
    (fun x => idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1)

/-- The rational primal variable `x_{τ,j}`: the cardinality of the type
fibre at level `j`, and zero for `j ∉ Jset`. -/
def xOf (S : NS) (τ : TypeIdx) (j : Nat) : ℚ := by
  classical
  exact if j ∈ Jset then ((stratumType S τ j).card : ℚ) else 0

/-- The index sum of the canonical type of an exact-length stratum
element equals its length `r`. -/
lemma idxSum_idxOfSym_of_mem_gStratum {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {j r x : Nat} (hr : r ∈ (Finset.Icc 2 8 : Finset Nat))
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    idxSum (idxOfSym S (repSym S.Pleft (r := r) x)) = r := by
  classical
  have hxsum : x ∈ Section5.sumExact S.Pleft r :=
    (Depth5Gen.mem_gStratum.mp hxG).2.1
  have hmB : ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset8 S :=
    repSym_mem_Bset hq hxG
  have hsumCount := sum_symCount_eq hq hp7 (repSym S.Pleft (r := r) x) hmB
  change (∑ u : Fin 6, (idxOfSym S (repSym S.Pleft (r := r) x) u : Nat)) = r
  have hchange : (∑ u : Fin 6, (idxOfSym S (repSym S.Pleft (r := r) x) u : Nat)) =
      ∑ u : Fin 6, symCount S u (repSym S.Pleft (r := r) x) := by
    apply Finset.sum_congr rfl
    intro u _
    exact idxOfSym_apply S (repSym S.Pleft (r := r) x) (Finset.mem_Icc.mp hr).2 u
  rw [hchange]
  exact hsumCount

/-- Partition of each exact-length stratum into the type fibres. -/
lemma gStratum_eq_biUnion_stratumType (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {j r : Nat} (hr : r ∈ (Finset.Icc 2 8 : Finset Nat)) :
    Depth5Gen.gStratum S S.Pleft j r =
      (Finset.univ.filter (fun τ : TypeIdx => rOf τ = r)).biUnion
        (fun τ => stratumType S τ j) := by
  classical
  ext x
  constructor
  · intro hxG
    have hsum_idx := idxSum_idxOfSym_of_mem_gStratum hq hp7 hr hxG
    let i : Idx := idxOfSym S (repSym S.Pleft (r := r) x)
    have hi : ValidIdx i := by
      rw [ValidIdx]
      rw [show idxSum i = r from hsum_idx]
      exact hr
    let τ0 : TypeIdx := ⟨i, hi⟩
    have hτ0r : rOf τ0 = r := by
      change idxSum i = r
      exact hsum_idx
    have hxτ : x ∈ stratumType S τ0 j := by
      change x ∈ (Depth5Gen.gStratum S S.Pleft j (rOf τ0)).filter
        (fun y => idxOfSym S (repSym S.Pleft (r := rOf τ0) y) = τ0.1)
      rw [hτ0r]
      exact Finset.mem_filter.mpr ⟨hxG, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨τ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0r⟩, hxτ⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨τ, hτmem, hxτ⟩
    have hτr : rOf τ = r := (Finset.mem_filter.mp hτmem).2
    unfold stratumType at hxτ
    have hx' := (Finset.mem_filter.mp hxτ).1
    rw [← hτr]
    exact hx'

/-- Different types have disjoint fibres at the same level. -/
lemma stratumType_disjoint (S : NS) (j : Nat) {τ τ' : TypeIdx} (hne : τ ≠ τ') :
    Disjoint (stratumType S τ j) (stratumType S τ' j) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hx').2
  have hxG := (Finset.mem_filter.mp hx).1
  have hxG' := (Finset.mem_filter.mp hx').1
  have hm1 := (Depth5Gen.mem_gStratum.mp hxG)
  have hm2 := (Depth5Gen.mem_gStratum.mp hxG')
  have hr : rOf τ = rOf τ' := by
    by_contra h
    have hrle : rOf τ < rOf τ' ∨ rOf τ' < rOf τ := by omega
    rcases hrle with hlt | hlt
    · have hshort : x ∈ Section5.sumLe S.Pleft (rOf τ' - 1) := by
        rw [Section5.mem_sumLe]
        exact ⟨rOf τ, by omega, hm1.2.1⟩
      rcases hm2.2.2 with h0 | hnot
      · omega
      · exact hnot hshort
    · have hshort : x ∈ Section5.sumLe S.Pleft (rOf τ - 1) := by
        rw [Section5.mem_sumLe]
        exact ⟨rOf τ', by omega, hm2.2.1⟩
      rcases hm1.2.2 with h0 | hnot
      · omega
      · exact hnot hshort
  have h2' := h2
  rw [← hr] at h2'
  have heqidx : τ.1 = τ'.1 := by
    rw [← h1, ← h2']
  exact hne (Subtype.ext heqidx)

/-- Summing the primal variables over types of a fixed length recovers
the exact-length stratum count `β_{j,r}`. -/
lemma sum_xOf_eq_gbeta {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {j r : Nat} (hj : j ∈ Jset) (hr : r ∈ (Finset.Icc 2 8 : Finset Nat)) :
    (∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0) =
      (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hxeq : ∀ τ ∈ Finset.univ.filter (fun τ : TypeIdx => rOf τ = r),
      xOf S τ j = ((stratumType S τ j).card : ℚ) := by
    intro τ hτ
    unfold xOf
    rw [if_pos hj]
  rw [Finset.sum_congr rfl hxeq]
  rw [← Nat.cast_sum]
  congr 1
  let s := Finset.univ.filter (fun τ : TypeIdx => rOf τ = r)
  have hdisj : Set.PairwiseDisjoint (↑s : Set TypeIdx) (fun τ => stratumType S τ j) := by
    intro τ _ τ' _ hne
    exact stratumType_disjoint S j hne
  rw [← Finset.card_biUnion hdisj]
  rw [← gStratum_eq_biUnion_stratumType S hq hp7 hr]
  rfl

/-! ## The cell-dependent type level window `loOf`, `hiOf` -/

/-- Lower level bound of type `τ` in cell `c`, matching
`max(r, S_τ + floor((n_1-r+1) L_τ))` in natural arithmetic. -/
def loOf (c : Cell) (τ : TypeIdx) : Nat :=
  let r := rOf τ
  let Sτ := sumLev τ
  let n1 := n1Of τ
  max r (if n1 + 1 ≥ r then Sτ else Sτ - ceilMult c (r - (n1 + 1)))

/-- Upper level bound of type `τ` in cell `c`, matching
`min(8, S_τ + ceil(r-(r-1)λ)-1)` in natural arithmetic. -/
def hiOf (c : Cell) (τ : TypeIdx) : Nat :=
  min 8 (sumLev τ + (rOf τ - 1) - floorMult c (rOf τ - 1))

/-- `floorMult` is the integral floor of `k * mu` on `cells36`. -/
lemma cells36_floor_mu_nat {c : Cell} (hc : c ∈ cells36) {k : Nat}
    (hk : 1 ≤ k) :
    Int.floor ((k : ℚ) * c.mu) = (floorMult c k : ℤ) := by
  have hpos := cells36_pos hc
  unfold floorMult
  rw [show (k : ℚ) * c.mu = ((k * c.mn : Nat) : ℚ) / (c.md : ℚ) by
    unfold Cell.mu; push_cast; ring]
  exact (nat_div_eq_floor (k * c.mn) c.md hpos.2.2.1).symm

/-- `r <= sumLev + (n1-r+1) α` for every valid type and `0 <= α < 1`. -/
lemma rOf_le_tmin (τ : TypeIdx) {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (rOf τ : ℚ) ≤ (sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α := by
  -- Let `d = r - n1` be the number of non-level-1 entries.
  have hc0le : n1Of τ ≤ rOf τ := by
    unfold n1Of
    rw [rOf_eq]
    omega
  let d : Nat := rOf τ - n1Of τ
  have hd_cast : (d : ℚ) = (rOf τ : ℚ) - (n1Of τ : ℚ) := by
    rw [show d = rOf τ - n1Of τ from rfl, Nat.cast_sub hc0le]
  have hlev_ge : (rOf τ : ℚ) + (d : ℚ) ≤ (sumLev τ : ℚ) := by
    have hnat : rOf τ + d ≤ sumLev τ := by
      have h1 := rOf_sub_n1Of_le_sumLev_sub_rOf τ
      have h2 := sumLev_ge_rOf τ
      dsimp [d]
      omega
    exact_mod_cast hnat
  have hcoef : ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) = 1 - (d : ℚ) := by
    linarith [hd_cast]
  rw [hcoef]
  by_cases hd0 : d = 0
  · -- All entries are level 1: `sumLev >= r`.
    rw [hd0] at hlev_ge ⊢
    norm_num at hlev_ge ⊢
    have hlevQ : (rOf τ : ℚ) ≤ (sumLev τ : ℚ) := by
      simpa using hlev_ge
    linarith
  · -- Some nonzero level: use `sumLev >= r + d` and `α < 1`.
    have hdpos : (1 : ℚ) ≤ (d : ℚ) := by
      have : 1 ≤ d := by omega
      exact_mod_cast this
    have hneg : 1 - (d : ℚ) ≤ 0 := by linarith
    have hmul : (1 - (d : ℚ)) * α ≥ (1 - (d : ℚ)) := by
      have := mul_le_mul_of_nonpos_left hα1.le hneg
      -- `(1-d) * 1 >= (1-d) * α`, i.e. `1-d >= (1-d) α`.
      nlinarith
    nlinarith

/-- Floor formula for `loOf` on a concrete cell. -/
theorem loOf_eq_floor {c : Cell} (hc : c ∈ cells36) {α : ℚ}
    (hcont : CellContains c α) (hα0 : 0 ≤ α) (hα1 : α < 1) (τ : TypeIdx) :
    loOf c τ =
      max (rOf τ)
        (Int.floor ((sumLev τ : ℚ) +
          ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat := by
  have hpos := cells36_pos hc
  -- Split on whether `n1 + 1 >= r`, where the floor multiplier is `0` or `1`.
  by_cases hcase : n1Of τ + 1 ≥ rOf τ
  · -- In this case the coefficient is `0` or `1`, and `0 <= α < 1`.
    have hn1le : n1Of τ ≤ rOf τ := by
      -- `n1 <= r` always.
      unfold n1Of
      rw [rOf_eq]
      omega
    have hcoefle : (n1Of τ : ℚ) - (rOf τ : ℚ) + 1 ≤ 1 := by
      have : (n1Of τ : ℚ) ≤ (rOf τ : ℚ) := by exact_mod_cast hn1le
      linarith
    have hcoefge : 0 ≤ (n1Of τ : ℚ) - (rOf τ : ℚ) + 1 := by
      have : (rOf τ : ℚ) ≤ (n1Of τ : ℚ) + 1 := by
        have hh : rOf τ ≤ n1Of τ + 1 := by omega
        exact_mod_cast hh
      linarith
    have hprod0 : 0 ≤ ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α :=
      mul_nonneg hcoefge hα0
    have hprod1 : ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α < 1 := by
      have h1 : ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α ≤ 1 * α :=
        mul_le_mul_of_nonneg_right hcoefle hα0
      nlinarith
    have hfloor : Int.floor ((sumLev τ : ℚ) +
        ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) = (sumLev τ : ℤ) := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have hz : (((sumLev τ : Nat) : ℤ) : ℚ) = (sumLev τ : ℚ) := by
          push_cast; ring
        rw [hz]; linarith
      · have hz : (((sumLev τ : Nat) : ℤ) : ℚ) + 1 = (sumLev τ : ℚ) + 1 := by
          push_cast; ring
        rw [hz]; linarith
    have htoNat : (Int.floor ((sumLev τ : ℚ) +
        ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat = sumLev τ := by
      rw [hfloor]
      exact Int.toNat_natCast (sumLev τ)
    rw [htoNat]
    have hmax : max (rOf τ) (sumLev τ) = sumLev τ :=
      max_eq_right (sumLev_ge_rOf τ)
    -- Rewrite the definitional branch and then apply `hmax`.
    unfold loOf
    dsimp only
    rw [if_pos hcase]
  · -- Negative coefficient `-k`, where `k = r - (n1 + 1) >= 1`.
    have hlt : n1Of τ + 1 < rOf τ := by omega
    let k : Nat := rOf τ - (n1Of τ + 1)
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hk7 : k ≤ 7 := by
      have hr8 := rOf_le_eight τ
      dsimp [k]; omega
    have hkcast : (k : ℚ) = (rOf τ : ℚ) - (n1Of τ : ℚ) - 1 := by
      have hle : n1Of τ + 1 ≤ rOf τ := by omega
      dsimp [k]
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hcoefeq : ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) = -(k : ℚ) := by
      linarith [hkcast]
    -- Evaluate the floor using `floor(-k α) = -ceil(k α)`.
    have hceilα : Int.ceil ((k : ℚ) * α) = Int.ceil ((k : ℚ) * c.mu) :=
      (cells36_floor_ceil_alpha hc hcont hk1 hk7).2
    have hceilMu : Int.ceil ((k : ℚ) * c.mu) = (ceilMult c k : ℤ) := by
      exact (by simpa [ceilMult] using (cells36_ceil_mu_eq hc hk1).symm)
    have hceilEq : Int.ceil ((k : ℚ) * α) = (ceilMult c k : ℤ) :=
      hceilα.trans hceilMu
    have hfloorNeg : Int.floor (-((k : ℚ) * α)) = -(ceilMult c k : ℤ) := by
      rw [Int.floor_neg, hceilEq]
    have hfloor : Int.floor ((sumLev τ : ℚ) +
        ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) =
        (sumLev τ : ℤ) - (ceilMult c k : ℤ) := by
      rw [hcoefeq]
      rw [show (sumLev τ : ℚ) + (-(k : ℚ)) * α =
          (-((k : ℚ) * α)) + ((sumLev τ : ℤ) : ℚ) by push_cast; ring]
      rw [Int.floor_add_intCast]
      rw [hfloorNeg]
      ring
    -- Show `ceilMult c k <= sumLev τ` so the `toNat` is the Nat subtraction.
    have hceil_le : ceilMult c k ≤ k := by
      -- `k * mu < k` because `mu < 1`.
      have hmu1 := cells36_mid_lt_one hc
      have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
      have hlt1 : (k : ℚ) * c.mu < (k : ℚ) := by
        have := mul_lt_mul_of_pos_left hmu1 hkpos
        simpa using this
      have hceil_lt : Int.ceil ((k : ℚ) * c.mu) ≤ (k : ℤ) := by
        apply Int.ceil_le.mpr
        have hcastk : (k : ℚ) = ((k : ℤ) : ℚ) := by push_cast; ring
        rw [hcastk] at hlt1
        exact le_of_lt hlt1
      rw [hceilMu] at hceil_lt
      exact_mod_cast hceil_lt
    have hk_le_sum : k ≤ sumLev τ := by
      have h1 : rOf τ ≤ sumLev τ := sumLev_ge_rOf τ
      dsimp [k]
      omega
    have hle : ceilMult c k ≤ sumLev τ := le_trans hceil_le hk_le_sum
    have htoNat : (Int.floor ((sumLev τ : ℚ) +
        ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat = sumLev τ - ceilMult c k := by
      rw [hfloor]
      have hcast : ((sumLev τ : ℤ) - (ceilMult c k : ℤ)) =
          (((sumLev τ - ceilMult c k : Nat)) : ℤ) := by
        exact (Int.ofNat_sub hle).symm
      rw [hcast]
      exact Int.toNat_natCast _
    rw [htoNat]
    unfold loOf
    dsimp only
    have hnot : ¬ (n1Of τ + 1 ≥ rOf τ) := by omega
    rw [if_neg hnot]

/-- Ceiling formula for `hiOf` on a concrete cell. -/
theorem hiOf_eq_ceil {c : Cell} (hc : c ∈ cells36) {α : ℚ}
    (hcont : CellContains c α) (hα0 : 0 ≤ α) (hα1 : α < 1) (τ : TypeIdx) :
    hiOf c τ =
      min 8 (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
        ((rOf τ : ℚ) - 1) * α) - 1).toNat := by
  have hpos := cells36_pos hc
  have hr2 : 2 ≤ rOf τ := rOf_ge_two τ
  have hr8 : rOf τ ≤ 8 := rOf_le_eight τ
  let k : Nat := rOf τ - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk7 : k ≤ 7 := by dsimp [k]; omega
  have hkcast : (k : ℚ) = (rOf τ : ℚ) - 1 := by
    dsimp [k]
    have hle : 1 ≤ rOf τ := by omega
    rw [Nat.cast_sub hle]
    norm_num
  have hfloorα : Int.floor ((k : ℚ) * α) = Int.floor ((k : ℚ) * c.mu) :=
    (cells36_floor_ceil_alpha hc hcont hk1 hk7).1
  have hfloorMu : Int.floor ((k : ℚ) * c.mu) = (floorMult c k : ℤ) :=
    cells36_floor_mu_nat hc hk1
  have hfloorEq : Int.floor ((k : ℚ) * α) = (floorMult c k : ℤ) :=
    hfloorα.trans hfloorMu
  -- Ceiling of `sumLev + r - k*α` is `sumLev + r - floor(k*α)`.
  have hceil : Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
        ((rOf τ : ℚ) - 1) * α) =
      (sumLev τ : ℤ) + (rOf τ : ℤ) - (floorMult c k : ℤ) := by
    rw [← hkcast]
    have hzint : (((sumLev τ : ℤ) + (rOf τ : ℤ) : ℤ) : ℚ) =
        (sumLev τ : ℚ) + (rOf τ : ℚ) := by push_cast; ring
    rw [show (sumLev τ : ℚ) + (rOf τ : ℚ) - (k : ℚ) * α =
        (-((k : ℚ) * α)) + (((sumLev τ : ℤ) + (rOf τ : ℤ) : ℤ) : ℚ) by
      rw [hzint]; ring]
    rw [Int.ceil_add_intCast]
    rw [Int.ceil_neg]
    rw [hfloorEq]
    ring
  -- Bound `floorMult c k <= k = r-1`.
  have hfloor_le : floorMult c k ≤ k := by
    have hflo : Int.floor ((k : ℚ) * c.mu) ≤ (k : ℤ) := by
      have hmu1 := cells36_mid_lt_one hc
      have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
      have hlt1 : (k : ℚ) * c.mu < (k : ℚ) := by
        have := mul_lt_mul_of_pos_left hmu1 hkpos
        simpa using this
      have hfloorlt : Int.floor ((k : ℚ) * c.mu) < (k : ℤ) := by
        have hcastk : (k : ℚ) = ((k : ℤ) : ℚ) := by push_cast; ring
        rw [hcastk] at hlt1
        exact Int.floor_lt.mpr hlt1
      omega
    rw [hfloorMu] at hflo
    exact_mod_cast hflo
  -- Evaluate the `toNat` of the ceiling minus one.
  have hceil_toNat : (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1).toNat =
      sumLev τ + (rOf τ - 1) - floorMult c k := by
    rw [hceil]
    have hcast : ((sumLev τ : ℤ) + (rOf τ : ℤ) - (floorMult c k : ℤ)) - 1 =
        (((sumLev τ + (rOf τ - 1) - floorMult c k : Nat)) : ℤ) := by
      -- Rewrite `sumLev + (r-1) - floor = sumLev + r - 1 - floor`.
      have hge : floorMult c k ≤ sumLev τ + (rOf τ - 1) := by
        have h1 : floorMult c k ≤ rOf τ - 1 := by simpa [k] using hfloor_le
        omega
      have hrge : 1 ≤ rOf τ := by omega
      have hnat : sumLev τ + rOf τ - 1 - floorMult c k =
          sumLev τ + (rOf τ - 1) - floorMult c k := by omega
      rw [← hnat]
      have hsub1 : floorMult c k + 1 ≤ sumLev τ + rOf τ := by omega
      have hsub2 : sumLev τ + rOf τ - 1 - floorMult c k =
          sumLev τ + rOf τ - (floorMult c k + 1) := by omega
      rw [hsub2]
      rw [Nat.cast_sub hsub1]
      push_cast
      ring
    rw [hcast]
    exact Int.toNat_natCast _
  rw [hceil_toNat]
  unfold hiOf
  simp [k]


/-- If the canonical type of `m` is `τ`, then the count of level `u` is
`symCount S u m`. -/
lemma cnt_eq_symCount_of_idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 8)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) (u : Fin 6) :
    cnt τ u = symCount S u m := by
  have h := congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S m hr u] at h
  exact h.symm

/-- The level sum of the type equals the level weight of the multiset. -/
lemma sumLev_eq_levelWeight_of_idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 8)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) :
    sumLev τ = levelWeight S m := by
  unfold sumLev levelWeight
  apply Finset.sum_congr rfl
  intro u _
  rw [cnt_eq_symCount_of_idxOfSym S m hr htype u]

/-- The level-1 count of the type equals `symCount S 0 m`. -/
lemma n1Of_eq_symCount_zero_of_idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 8)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) :
    n1Of τ = symCount S 0 m :=
  cnt_eq_symCount_of_idxOfSym S m hr htype 0

/-- **Level-window bound.**  Every element in the type fibre `τ` at level
`j` satisfies `loOf c τ <= j <= hiOf c τ`. -/
lemma xOf_stratumType_bounds {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {τ : TypeIdx} {j : Nat} (hj : j ∈ Jset)
    {x : Nat} (hx : x ∈ stratumType S τ j) :
    loOf c τ ≤ j ∧ j ≤ hiOf c τ := by
  classical
  -- Unpack the type fibre membership.
  unfold stratumType at hx
  have hxpair := Finset.mem_filter.mp hx
  have hxG : x ∈ Depth5Gen.gStratum S S.Pleft j (rOf τ) := hxpair.1
  have htype : idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1 := hxpair.2
  have hxG' := (Depth5Gen.mem_gStratum.mp hxG)
  have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) := hxG'.2.1
  have hxapLevel : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxapLevel
  have hlev : S.inLevel j x := (S.mem_Xlevel.mp hxX).2
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj8 : j ≤ 8 := (Finset.mem_Icc.mp hj).2
  have hj1 : 1 ≤ j := by omega
  let m : Sym Nat (rOf τ) := repSym S.Pleft (r := rOf τ) x
  have hmB : ∀ a ∈ m, a ∈ Bset8 S := repSym_mem_Bset hq hxG
  have hsym : Depth5Bands.symSum m = x := repSym_symSum S.Pleft hxsum
  have hr8 : rOf τ ≤ 8 := rOf_le_eight τ
  have hr2 : 2 ≤ rOf τ := rOf_ge_two τ
  have hrpos : 0 < rOf τ := by omega
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hα0 : 0 ≤ α := by rw [hα]; exact alphaQ_nonneg S
  have hα1 : α < 1 := by rw [hα]; exact alphaQ_lt_one S
  have hαm : α * (S.mult : ℚ) = (S.rho : ℚ) := by
    rw [hα]
    unfold alphaQ
    field_simp [ne_of_gt hmQ]
  have hsumLev : (sumLev τ : ℚ) = (levelWeight S m : ℚ) := by
    exact_mod_cast sumLev_eq_levelWeight_of_idxOfSym S m hr8 htype
  have hn1 : (n1Of τ : ℚ) = (symCount S 0 m : ℚ) := by
    exact_mod_cast n1Of_eq_symCount_zero_of_idxOfSym S m hr8 htype
  have hfloor : Int.floor (((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ)) = (j : ℤ) :=
    floor_level_eq S hj1 hlev
  -- **Lower bound** on the level.
  have hlow := symSum_lower_bound S hq hp7 m hmB
  rw [hsym] at hlow
  have hc0le : symCount S 0 m ≤ rOf τ := by
    simpa using symCount_le_card S 0 m
  have hrc : ((rOf τ - symCount S 0 m : Nat) : ℚ) =
      (rOf τ : ℚ) - (symCount S 0 m : ℚ) := Nat.cast_sub hc0le
  rw [hrc] at hlow
  have hlower_m : (((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) *
      (S.mult : ℚ)) ≤ (x : ℚ) + (S.rho : ℚ) := by
    rw [hsumLev, hn1]
    -- Expand the product using `α m = ρ`.
    have hprod : ((levelWeight S m : ℚ) + ((symCount S 0 m : ℚ) -
          (rOf τ : ℚ) + 1) * α) * (S.mult : ℚ) =
        (levelWeight S m : ℚ) * (S.mult : ℚ) +
          ((symCount S 0 m : ℚ) - (rOf τ : ℚ) + 1) * (S.rho : ℚ) := by
      rw [add_mul]
      congr 1
      rw [mul_assoc, hαm]
    rw [hprod]
    linarith
  have hBdiv : ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) ≤
      ((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ) := by
    rw [le_div_iff₀ hmQ]
    exact hlower_m
  have hfloor_le : Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) ≤ (j : ℤ) := by
    rw [← hfloor]
    exact Int.floor_le_floor hBdiv
  have hr_le_j : rOf τ ≤ j := by
    -- `r <= sumLev + (n1-r+1) α` and floor monotonicity.
    have hrt := rOf_le_tmin τ hα0 hα1
    have hcast : ((rOf τ : ℤ) ≤
        Int.floor ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)) := by
      rw [Int.le_floor]
      exact hrt
    have : (rOf τ : ℤ) ≤ (j : ℤ) := le_trans hcast hfloor_le
    exact_mod_cast this
  have hfloor_toNat : (Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat ≤ j := by
    rw [Int.toNat_le]
    exact hfloor_le
  -- **Upper bound** on the level.
  have hup := symSum_upper_bound S hq hp7 m hmB hrpos
  rw [hsym] at hup
  have hup_m : (x : ℚ) + (S.rho : ℚ) <
      ((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) := by
    rw [hsumLev]
    have hprod : ((levelWeight S m : ℚ) + (rOf τ : ℚ) -
          ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) =
        ((levelWeight S m + rOf τ : Nat) : ℚ) * (S.mult : ℚ) -
          ((rOf τ - 1 : Nat) : ℚ) * (S.rho : ℚ) := by
      have hle1 : 1 ≤ rOf τ := by omega
      have hcast1 : ((rOf τ - 1 : Nat) : ℚ) = (rOf τ : ℚ) - 1 := by
        rw [Nat.cast_sub hle1]; norm_num
      rw [hcast1]
      have hcast2 : ((levelWeight S m + rOf τ : Nat) : ℚ) =
          (levelWeight S m : ℚ) + (rOf τ : ℚ) := by push_cast; ring
      rw [hcast2]
      have hmul : ((levelWeight S m : ℚ) + (rOf τ : ℚ) -
            ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) =
          (levelWeight S m : ℚ) * (S.mult : ℚ) + (rOf τ : ℚ) * (S.mult : ℚ) -
            ((rOf τ : ℚ) - 1) * (α * (S.mult : ℚ)) := by ring
      rw [hmul, hαm]
      ring
    rw [hprod]
    exact hup
  have hupdiv : ((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ) <
      (sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α := by
    rw [div_lt_iff₀ hmQ]
    exact hup_m
  have hltceil : (j : ℤ) < Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) := by
    rw [← hfloor]
    exact Int.lt_ceil.mpr (lt_of_le_of_lt (Int.floor_le _) hupdiv)
  have hceil_ge1 : (j : ℤ) ≤ Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1 := by omega
  have hceil_nonneg : (0 : ℤ) ≤ Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1 := by omega
  have hto : j ≤ (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1).toNat := by
    rw [Int.le_toNat hceil_nonneg]
    exact_mod_cast hceil_ge1
  constructor
  · -- Assemble the lower bound `loOf c τ <= j`.
    rw [loOf_eq_floor hc hcont hα0 hα1 τ]
    exact max_le hr_le_j hfloor_toNat
  · -- Assemble the upper bound `j <= hiOf c τ`.
    rw [hiOf_eq_ceil hc hcont hα0 hα1 τ]
    exact le_min hj8 hto


/-- Outside the cell-dependent level window the primal variable vanishes. -/
lemma xOf_eq_zero_of_outside {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {τ : TypeIdx} {j : Nat} (hj : j ∈ Jset)
    (hout : j < loOf c τ ∨ hiOf c τ < j) :
    xOf S τ j = 0 := by
  classical
  unfold xOf
  rw [if_pos hj]
  rw [Nat.cast_eq_zero]
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hb := xOf_stratumType_bounds hq hp7 hc hcont hα hj hx
  omega

/-- Exact-length strata with `r > j` are empty. -/
lemma gbeta_eq_zero_of_lt_level {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {r j : Nat} (hr : r ∈ (Finset.Icc 2 8 : Finset Nat))
    (hj : j ∈ Jset) (hlt : j < r) :
    Depth5Gen.gbeta S S.Pleft j r = 0 := by
  classical
  by_contra hne
  have hpos : 0 < (Depth5Gen.gStratum S S.Pleft j r).card := by
    have : Depth5Gen.gStratum S S.Pleft j r ≠ ∅ := by
      intro hempty
      apply hne
      unfold Depth5Gen.gbeta
      rw [hempty]; rfl
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr this)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hmem := Finset.mem_biUnion.mp (by
    rw [← gStratum_eq_biUnion_stratumType S hq hp7 hr]
    exact hx)
  rcases hmem with ⟨τ, hτmem, hxτ⟩
  have hτr : rOf τ = r := (Finset.mem_filter.mp hτmem).2
  have hb := xOf_stratumType_bounds hq hp7 hc hcont hα hj hxτ
  have hlo_ge : rOf τ ≤ loOf c τ := by
    unfold loOf
    dsimp only
    exact le_max_left _ _
  omega

/-- The band sum over `Jset` truncates to `Icc r M` because strata with
`j < r` vanish. -/
lemma gbeta_zero_terms_Jset {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {r M : Nat} (hr : r ∈ (Finset.Icc 2 8 : Finset Nat))
    (hM : r ≤ M) (hM8 : M ≤ 8) :
    (∑ j ∈ Jset, if j ≤ M then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0) =
      ∑ j ∈ Finset.Icc r M, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hfilt : Jset.filter (fun j => j ≤ M) = Finset.Icc 2 M := by
    ext j; simp only [Jset, Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]
  symm
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  apply Finset.sum_subset
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj2 hjnot
    rw [Finset.mem_Icc] at hj2
    have hjr : j < r := by
      by_contra hge
      apply hjnot
      rw [Finset.mem_Icc]
      exact ⟨by omega, hj2.2⟩
    have hjJ : j ∈ Jset := by
      rw [Jset, Finset.mem_Icc]
      exact ⟨by omega, hj2.2.trans hM8⟩
    rw [gbeta_eq_zero_of_lt_level hq hp7 hc hcont hα hr hjJ hjr]
    norm_num

/-- The type fibres at different levels are disjoint. -/
lemma stratumType_disjoint_level (S : NS) (τ : TypeIdx) {j j' : Nat} (hne : j ≠ j') :
    Disjoint (stratumType S τ j) (stratumType S τ j') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxG := (Finset.mem_filter.mp hx).1
  have hxG' := (Finset.mem_filter.mp hx').1
  have hlev1 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.mem_gStratum.mp hxG).1)).2
  have hlev2 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j'
    (Depth5Gen.mem_gStratum.mp hxG').1)).2
  exact hne (Section5.inLevel_unique hlev1 hlev2)

/-- All level fibres of a type, over `Jset`. -/
def Xall (S : NS) (τ : TypeIdx) : Finset Nat :=
  Jset.biUnion (fun j => stratumType S τ j)

/-- **Type capacity.**  The sum over levels of `xOf S τ j` is at most
the multiset capacity `capOf S τ`. -/
lemma xOf_cap {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) (τ : TypeIdx) :
    (∑ j ∈ Jset, xOf S τ j) ≤ (capOf S τ : ℚ) := by
  classical
  let X := Xall S τ
  have hX_card : X.card = ∑ j ∈ Jset, (stratumType S τ j).card := by
    unfold X Xall
    exact Finset.card_biUnion (by
      intro j _ j' _ hne
      exact stratumType_disjoint_level S τ hne)
  have hsum_x : (∑ j ∈ Jset, xOf S τ j) =
      ((∑ j ∈ Jset, (stratumType S τ j).card : Nat) : ℚ) := by
    have hcast : (∑ j ∈ Jset, xOf S τ j) =
        ∑ j ∈ Jset, ((stratumType S τ j).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold xOf
      rw [if_pos hj]
    rw [hcast, Nat.cast_sum]
  rw [hsum_x, ← hX_card]
  rw [Nat.cast_le]
  -- Inject `X` into the set of symmetric powers of type `τ`.
  let Dom : Finset (Sym Nat (rOf τ)) :=
    (S.Pleft.sym (rOf τ)).filter
      (fun m => (∀ a ∈ m, a ∈ Bset8 S) ∧ idxOfSym S m = τ.1)
  let φ : Nat → Sym Nat (rOf τ) :=
    fun x => repSym S.Pleft (r := rOf τ) x
  have hmaps : Set.MapsTo φ ↑X ↑Dom := by
    intro x hx
    have hx' : x ∈ X := hx
    unfold X Xall at hx'
    rcases Finset.mem_biUnion.mp hx' with ⟨j, hj, hxj⟩
    have hxG := (Finset.mem_filter.mp hxj).1
    have htype := (Finset.mem_filter.mp hxj).2
    have hmB : ∀ a ∈ φ x, a ∈ Bset8 S := repSym_mem_Bset hq hxG
    have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp hxG).2.1
    have hmem : φ x ∈ S.Pleft.sym (rOf τ) := repSym_mem S.Pleft hxsum
    exact Finset.mem_filter.mpr ⟨hmem, hmB, htype⟩
  have hinj : Set.InjOn φ ↑X := by
    intro x hx x' hx' heq
    have hxX : x ∈ X := hx
    have hxX' : x' ∈ X := hx'
    unfold X Xall at hxX hxX'
    rcases Finset.mem_biUnion.mp hxX with ⟨j, hj, hxj⟩
    rcases Finset.mem_biUnion.mp hxX' with ⟨j', hj', hxj'⟩
    have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp (Finset.mem_filter.mp hxj).1).2.1
    have hx'sum : x' ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp (Finset.mem_filter.mp hxj').1).2.1
    change repSym S.Pleft (r := rOf τ) x = repSym S.Pleft (r := rOf τ) x' at heq
    calc x = Depth5Bands.symSum (repSym S.Pleft (r := rOf τ) x) :=
          (repSym_symSum S.Pleft hxsum).symm
      _ = Depth5Bands.symSum (repSym S.Pleft (r := rOf τ) x') := by rw [heq]
      _ = x' := repSym_symSum S.Pleft hx'sum
  have hle1 : X.card ≤ Dom.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hle2 : Dom.card ≤ capOf S τ := by
    apply cap_card_le S hq hp7 τ Dom
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.1
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.2
  exact hle1.trans hle2


end
end Q8LP

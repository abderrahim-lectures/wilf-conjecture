import NumericalSemigroup.Depth5Bands

/-!
# Semigroup-to-path lemmas for concentrated profiles with `n = 2`

These declarations are stated on the existing project `NS` base.  In
particular, no numerical-semigroup or Apéry definition is recreated here.
-/

namespace NumericalSemigroup
namespace N2Semigroup

open Section5

/-- Apéry membership is inherited by a summand when the summand itself and
its complement belong to the semigroup. -/
lemma isApery_of_add {S : NS} {ν a : ℕ} (hνS : ν ∈ S) (haS : a ∈ S)
    (hAp : S.IsApery (ν + a)) : S.IsApery ν := by
  refine ⟨hνS, ?_⟩
  by_cases hlt : ν < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    rcases hAp.2 with hlt' | hnot
    · omega
    · apply hnot
      have heq : ν + a - S.mult = (ν - S.mult) + a := by omega
      rw [heq]
      exact S.add_mem hsub haS

/-- Exact sumsets of a singleton. -/
lemma mem_sumExact_singleton {x r ν : ℕ} :
    ν ∈ sumExact ({x} : Finset ℕ) r ↔ ν = r * x := by
  induction r generalizing ν with
  | zero => simp [mem_sumExact_zero]
  | succ r ih =>
      rw [show r + 1 = r + 1 by rfl, mem_sumExact_succ]
      constructor
      · rintro ⟨z, hz, a, ha, rfl⟩
        rw [Finset.mem_singleton.mp ha, ih.mp hz]
        ring
      · intro hν
        refine ⟨r * x, ih.mpr rfl, x, Finset.mem_singleton_self x, ?_⟩
        subst ν
        ring

/-- Every nonprimitive Apéry element of level at least two is `r*x` when the
concentrated first Apéry level is the singleton `{x}`. -/
lemma exists_mul_of_Xlevel_one_singleton {S : NS}
    (hconc : S.Pleft = firstLevelPrims S) {x : ℕ}
    (hX1 : S.Xlevel 1 = {x}) {j z : ℕ} (hj : 2 ≤ j)
    (hz : z ∈ S.Xlevel j) (hnon : z ∉ S.primitives) :
    ∃ r, 2 ≤ r ∧ r ≤ j ∧ z = r * x := by
  obtain ⟨r, hr2, hrj, hzr⟩ := Depth5Bands.exists_exact_X1 hconc hj hz hnon
  refine ⟨r, hr2, hrj, ?_⟩
  rw [hX1] at hzr
  exact mem_sumExact_singleton.mp hzr

/-- General lower level-additivity.  The displayed form avoids truncated
subtraction: it is equivalent to `t ≥ u+v-1` for positive `u,v`. -/
lemma level_add_lower {S : NS} {u v t x y : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t)
    (hx : S.inLevel u x) (hy : S.inLevel v y)
    (hsum : S.inLevel t (x + y)) : u + v ≤ t + 1 := by
  have hm : 0 < S.mult := S.mult_pos
  have hr : S.rho < S.mult := S.rho_lt_mult
  have hum : S.rho ≤ u * S.mult := by
    exact S.rho_lt_mult.le.trans (by simpa using Nat.mul_le_mul_right S.mult hu)
  have hvm : S.rho ≤ v * S.mult := by
    exact S.rho_lt_mult.le.trans (by simpa using Nat.mul_le_mul_right S.mult hv)
  have htm : S.rho ≤ (t + 1) * S.mult := by
    exact S.rho_lt_mult.le.trans (by
      have : 1 ≤ t + 1 := by omega
      simpa using Nat.mul_le_mul_right S.mult this)
  unfold NS.inLevel at hx hy hsum
  zify [hum, hvm, htm] at hx hy hsum
  nlinarith [S.rho_lt_mult]

/-- General upper level-additivity: the level of a sum is at most
`u+v+1`. -/
lemma level_add_upper {S : NS} {u v t x y : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t)
    (hx : S.inLevel u x) (hy : S.inLevel v y)
    (hsum : S.inLevel t (x + y)) : t ≤ u + v + 1 := by
  have hr : S.rho < S.mult := S.rho_lt_mult
  have hxup := hx.2
  have hyup := hy.2
  have htlo := hsum.1
  have hum : S.rho ≤ (u + 1) * S.mult := by
    exact hr.le.trans (by simpa using Nat.mul_le_mul_right S.mult (show 1 ≤ u + 1 by omega))
  have hvm : S.rho ≤ (v + 1) * S.mult := by
    exact hr.le.trans (by simpa using Nat.mul_le_mul_right S.mult (show 1 ≤ v + 1 by omega))
  have htm : S.rho ≤ t * S.mult := by
    exact hr.le.trans (by simpa using Nat.mul_le_mul_right S.mult ht)
  zify [hum, hvm, htm] at hxup hyup htlo
  by_contra hnot
  have hut : u + v + 2 ≤ t := by omega
  have hmul : (u + v + 2) * S.mult ≤ t * S.mult := Nat.mul_le_mul_right S.mult hut
  have hmulZ : ((u + v + 2 : ℕ) : ℤ) * (S.mult : ℤ) ≤ (t : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast hmul
  push_cast at hmulZ
  nlinarith

/-- Both level-additivity constraints in one declaration. -/
lemma level_add_bounds {S : NS} {u v t x y : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t)
    (hx : S.inLevel u x) (hy : S.inLevel v y)
    (hsum : S.inLevel t (x + y)) : u + v ≤ t + 1 ∧ t ≤ u + v + 1 :=
  ⟨level_add_lower hu hv ht hx hy hsum, level_add_upper hu hv ht hx hy hsum⟩

/-- Apéry membership passes from `(r+1)*x` to `r*x`. -/
lemma isApery_of_succ_mul {S : NS} {x : ℕ} (hxS : x ∈ S) (r : ℕ)
    (hAp : S.IsApery ((r + 1) * x)) : S.IsApery (r * x) := by
  have hνS : r * x ∈ S.carrier := by
    clear hAp
    induction r with
    | zero => simpa only [Nat.zero_mul] using S.zero_mem
    | succ r ih =>
        rw [Nat.succ_mul]
        exact S.add_mem ih hxS
  apply isApery_of_add hνS hxS
  simpa [Nat.succ_mul] using hAp

/-- Adding a first-level generator strictly above `m` advances the level by
one or two.  Only the lower conclusion is needed in the path theorem. -/
lemma level_add_first_step {S : NS} {u t z x : ℕ}
    (hu : 1 ≤ u) (ht : 1 ≤ t) (hx : S.inLevel u z)
    (hx1 : S.inLevel 1 x) (hmx : S.mult < x)
    (hsum : S.inLevel t (z + x)) : u + 1 ≤ t ∧ t ≤ u + 2 := by
  have hr : S.rho < S.mult := S.rho_lt_mult
  have hlow : u + 1 ≤ t := by
    have hulo := hx.1
    have hxlo := hx1.1
    have htup := hsum.2
    have hum : S.rho ≤ u * S.mult := by
      exact hr.le.trans (by simpa using Nat.mul_le_mul_right S.mult hu)
    have h1m : S.rho ≤ 1 * S.mult := by omega
    have htm : S.rho ≤ (t + 1) * S.mult := by
      have h1t : 1 ≤ t + 1 := by omega
      exact hr.le.trans (by simpa using Nat.mul_le_mul_right S.mult h1t)
    zify [hum, h1m, htm] at hulo hxlo htup
    by_contra hnot
    have htu : t ≤ u := by omega
    have hmul : (t + 1) * S.mult ≤ (u + 1) * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have htz : ((t + 1 : ℕ) : ℤ) * (S.mult : ℤ) ≤
        ((u + 1 : ℕ) : ℤ) * (S.mult : ℤ) := by exact_mod_cast hmul
    push_cast at htz
    have hmxZ : (S.mult : ℤ) < (x : ℤ) := by exact_mod_cast hmx
    nlinarith
  refine ⟨hlow, ?_⟩
  have h := level_add_upper hu (by omega : 1 ≤ 1) ht hx hx1 hsum
  omega

#print axioms isApery_of_add
#print axioms exists_mul_of_Xlevel_one_singleton
#print axioms level_add_lower
#print axioms level_add_upper
#print axioms level_add_bounds
#print axioms isApery_of_succ_mul
#print axioms level_add_first_step

end N2Semigroup
end NumericalSemigroup

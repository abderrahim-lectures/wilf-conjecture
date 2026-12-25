import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28SumsetsDefs

/-!
# The carry-Kunz inequality and the decomposable-level identity

This file proves the statements of Paper 28 §8:

* `thm:carrykunz` : the carry-Kunz inequality on residues, the carried-sum
  membership `x ⊕ y ∈ A_{ℓ_{(x⊕y) mod m}}`, the level inequality
  `ℓ_{(x⊕y) mod m} ≤ min(q, i + j + κ(x,y))`, and the cumulative inclusion
  `L_a + L_b ⊆ L_{a+b+1}`;
* `thm:decomposablelevel` : the exact description of the decomposable part of
  every level `A_k` (`1 ≤ k ≤ q`).

Everything is proved analytically from the definitions in `SumsetsDefs.lean`.
-/

namespace NumericalSemigroup
namespace Sumsets

variable {S : NS}

/-! ## Integer division helpers -/

/-- If `z = rem + k m` with `0 ≤ rem < m`, then `⌊z/m⌋ = k`. -/
lemma int_div_eq_of_eq_mod_add_mul (S : NS) {z k : ℤ} {rem : ℕ}
    (hrem0 : 0 ≤ (rem : ℤ)) (hremlt : (rem : ℤ) < (S.mult : ℤ))
    (hz : z = (rem : ℤ) + k * (S.mult : ℤ)) :
    z / (S.mult : ℤ) = k := by
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  have hmne : (S.mult : ℤ) ≠ 0 := ne_of_gt hm
  rw [hz, Int.add_mul_ediv_right _ _ hmne]
  have hzero : (rem : ℤ) / (S.mult : ℤ) = 0 := by
    apply Int.ediv_eq_zero_of_lt_abs hrem0
    rw [abs_of_pos hm]
    exact hremlt
  rw [hzero, Int.zero_add]

/-- The natural-number decomposition `a + b = c0 + m δ` for residues `a,b < m`. -/
lemma add_eq_mod_add_delta_nat (S : NS) {a b : ℕ} (ha : a < S.mult) (hb : b < S.mult) :
    a + b = (a + b) % S.mult + S.mult * (if S.mult ≤ a + b then 1 else 0) := by
  have hlt : a + b < 2 * S.mult := by omega
  by_cases h : S.mult ≤ a + b
  · rw [if_pos h]
    have h' : a + b - S.mult < S.mult := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h', Nat.mul_one]
    omega
  · rw [if_neg h, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

/-- The natural-number decomposition `i + ρ = rem + m ε_i` for `i < m`. -/
lemma add_rho_eq_mod_add_eps_nat (S : NS) {i : ℕ} (hi : i < S.mult) :
    i + S.rho = (i + S.rho) % S.mult + S.mult * eps S i := by
  have hlt : i + S.rho < 2 * S.mult := by have := S.rho_lt_mult; omega
  unfold eps
  rw [Nat.mod_eq_of_lt hi]
  by_cases h : S.mult ≤ i + S.rho
  · rw [if_pos h]
    have h' : i + S.rho - S.mult < S.mult := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h', Nat.mul_one]
    omega
  · rw [if_neg h, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

lemma add_cast_eq_mod_add_delta (S : NS) {a b : ℕ} (ha : a < S.mult) (hb : b < S.mult) :
    (a : ℤ) + (b : ℤ) =
      (((a + b) % S.mult : ℕ) : ℤ) +
        (S.mult : ℤ) * (if S.mult ≤ a + b then (1 : ℤ) else 0) := by
  have h := add_eq_mod_add_delta_nat S ha hb
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_mul] at hcast
  have hite : (((if S.mult ≤ a + b then 1 else 0 : ℕ) : ℤ)) =
      (if S.mult ≤ a + b then (1 : ℤ) else 0) := by
    split_ifs <;> simp
  rw [hite] at hcast
  exact hcast

lemma add_rho_cast_eq_mod_add_eps (S : NS) {i : ℕ} (hi : i < S.mult) :
    (i : ℤ) + (S.rho : ℤ) =
      (((i + S.rho) % S.mult : ℕ) : ℤ) + (S.mult : ℤ) * (eps S i : ℤ) := by
  have h := add_rho_eq_mod_add_eps_nat S hi
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_mul] at hcast
  exact hcast

/-! ## `κ(x,y)` for canonical representatives -/

/-- `κ(x,y) = ⌊(x+y+ρ)/m⌋` agrees with `κ(a,b)` on the canonical
representatives `x = a - m ε_a`, `y = b - m ε_b`. -/
theorem kappaXY_canonical (S : NS) {a b : ℕ} (ha : a < S.mult) (hb : b < S.mult) :
    kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
      ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) = kappaRes S a b := by
  set c0 := (a + b) % S.mult with hc0def
  have hc0 : c0 < S.mult := Nat.mod_lt _ S.mult_pos
  set rem := (c0 + S.rho) % S.mult with hremdef
  have hrem : rem < S.mult := Nat.mod_lt _ S.mult_pos
  have h1Z : (a : ℤ) + (b : ℤ) =
      (((a + b) % S.mult : ℕ) : ℤ) +
        (S.mult : ℤ) * (if S.mult ≤ a + b then (1 : ℤ) else 0) :=
    add_cast_eq_mod_add_delta S ha hb
  have h2Z : (c0 : ℤ) + (S.rho : ℤ) = (rem : ℤ) + (S.mult : ℤ) * (eps S c0 : ℤ) := by
    have h := add_rho_cast_eq_mod_add_eps S hc0
    simpa [rem, c0] using h
  have hz : ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)) +
      ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) + (S.rho : ℤ) =
      (rem : ℤ) + kappaRes S a b * (S.mult : ℤ) := by
    unfold kappaRes
    have hcomb : (a : ℤ) + (b : ℤ) =
        (((a + b) % S.mult : ℕ) : ℤ) +
          (S.mult : ℤ) * (if S.mult ≤ a + b then (1 : ℤ) else 0) := h1Z
    linear_combination hcomb + h2Z
  unfold kappaXY
  rw [hz]
  exact int_div_eq_of_eq_mod_add_mul S (by positivity) (by exact_mod_cast hrem) rfl

/-- The carried sum of two canonical representatives is canonical again. -/
theorem carrySum_canonical (S : NS) {a b : ℕ} (ha : a < S.mult) (hb : b < S.mult) :
    carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
      ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) =
    (((a + b) % S.mult : ℕ) : ℤ) -
      (S.mult : ℤ) * (eps S ((a + b) % S.mult) : ℤ) := by
  have h1Z : (a : ℤ) + (b : ℤ) =
      (((a + b) % S.mult : ℕ) : ℤ) +
        (S.mult : ℤ) * (if S.mult ≤ a + b then (1 : ℤ) else 0) :=
    add_cast_eq_mod_add_delta S ha hb
  unfold carrySum
  rw [kappaXY_canonical S ha hb]
  unfold kappaRes
  linear_combination h1Z

/-- `resOf` of a canonical representative is its residue. -/
lemma resOf_canonical (S : NS) {i : ℕ} (hi : i < S.mult) :
    resOf S ((i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ)) = i := by
  unfold resOf
  have hzmod : ((i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ)) % (S.mult : ℤ) = (i : ℤ) := by
    rw [Int.sub_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
  rw [hzmod, Int.toNat_natCast]

/-- `κ(x,y) ∈ {-1, 0, 1}` for canonical representatives. -/
lemma kappaXY_canonical_bounds (S : NS) {a b : ℕ} (ha : a < S.mult) (hb : b < S.mult) :
    -1 ≤ kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
        ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) ∧
    kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
        ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) ≤ 1 := by
  set x := (a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)
  set y := (b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)
  have hxA : x ∈ A S (ell S a) := canonical_mem_A S ha
  have hyA : y ∈ A S (ell S b) := canonical_mem_A S hb
  have hx := mem_A_interval S hxA
  have hy := mem_A_interval S hyA
  have hρ : S.rho < S.mult := S.rho_lt_mult
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  unfold kappaXY
  constructor
  · rw [Int.le_ediv_iff_mul_le hm]
    nlinarith [hx.1, hy.1, hρ, hm]
  · have hlt2 : (x + y + (S.rho : ℤ)) / (S.mult : ℤ) < 2 := by
      rw [Int.ediv_lt_iff_lt_mul hm]
      nlinarith [hx.2, hy.2, hρ, hm]
    linarith

/-! ## Theorem `thm:carrykunz` -/

/-- **Theorem `thm:carrykunz` (1)**: the carry-Kunz inequality on residues. -/
theorem carrykunz_res_ineq (S : NS) {a b : ℕ} (ha : a < S.mult) (hb : b < S.mult) :
    (ell S ((a + b) % S.mult) : ℤ) ≤
      (ell S a : ℤ) + (ell S b : ℤ) + kappaRes S a b := by
  set c0 := (a + b) % S.mult with hc0def
  have hc0 : c0 < S.mult := Nat.mod_lt _ S.mult_pos
  have hmem : wRes S a + wRes S b ∈ S := S.add_mem (wRes_mem S a) (wRes_mem S b)
  have hmod : (wRes S a + wRes S b) % S.mult = c0 := by
    rw [Nat.add_mod, wRes_mod S a, wRes_mod S b,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hle' : wRes S c0 ≤ wRes S a + wRes S b := by
    rw [wRes_eq_aperyRep S hc0]
    exact S.aperyRep_le ⟨c0, hc0⟩ hmem hmod
  have hleZ : (wRes S c0 : ℤ) ≤ (wRes S a : ℤ) + (wRes S b : ℤ) := by
    exact_mod_cast hle'
  rw [wRes_int_eq_of_lt S hc0, wRes_int_eq_of_lt S ha, wRes_int_eq_of_lt S hb] at hleZ
  have h1Z : (a : ℤ) + (b : ℤ) =
      (((a + b) % S.mult : ℕ) : ℤ) +
        (S.mult : ℤ) * (if S.mult ≤ a + b then (1 : ℤ) else 0) :=
    add_cast_eq_mod_add_delta S ha hb
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  have hsub : (S.mult : ℤ) * ((ell S c0 : ℤ) - (eps S c0 : ℤ)) ≤
      (S.mult : ℤ) * ((if S.mult ≤ a + b then (1 : ℤ) else 0) +
        (ell S a : ℤ) + (ell S b : ℤ) - (eps S a : ℤ) - (eps S b : ℤ)) := by
    linarith [hleZ, h1Z]
  have hcancel : (ell S c0 : ℤ) - (eps S c0 : ℤ) ≤
      (if S.mult ≤ a + b then (1 : ℤ) else 0) +
        (ell S a : ℤ) + (ell S b : ℤ) - (eps S a : ℤ) - (eps S b : ℤ) :=
    Int.le_of_mul_le_mul_left hsub hm
  unfold kappaRes
  rw [← hc0def]
  linarith

/-- **Theorem `thm:carrykunz` (2)**: the carried sum is a canonical element of the
level of its residue. -/
theorem carrykunz_carry (S : NS) {i j : ℕ} {x y : ℤ}
    (hx : x ∈ A S i) (hy : y ∈ A S j) :
    carrySum S x y ∈ A S (ell S (resOf S (carrySum S x y))) ∧
      (ell S (resOf S (carrySum S x y)) : ℤ) ≤
        min (S.q : ℤ) ((i : ℤ) + (j : ℤ) + kappaXY S x y) := by
  rw [mem_A_iff_form] at hx hy
  rcases hx with ⟨a, ha, hℓa, rfl⟩
  rcases hy with ⟨b, hb, hℓb, rfl⟩
  set c0 := (a + b) % S.mult with hc0def
  have hc0 : c0 < S.mult := Nat.mod_lt _ S.mult_pos
  have hsum_eq := carrySum_canonical S ha hb
  have hκ := kappaXY_canonical S ha hb
  have hres : resOf S (carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
      ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ))) = c0 := by
    rw [hsum_eq]
    exact resOf_canonical S hc0
  have hmem : carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
      ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) ∈ A S (ell S c0) := by
    rw [hsum_eq]
    exact canonical_mem_A S hc0
  rw [hres]
  refine ⟨hmem, ?_⟩
  rw [hκ]
  have h1 : (ell S c0 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast ell_le_q S c0
  have h2 : (ell S c0 : ℤ) ≤
      (ell S a : ℤ) + (ell S b : ℤ) + kappaRes S a b :=
    carrykunz_res_ineq S ha hb
  rw [← hℓa, ← hℓb]
  exact le_min h1 h2

/-- The level bound `ℓ_{(x⊕y) mod m} ≤ min(q, i + j + κ(x,y))`. -/
theorem carrykunz_level_le (S : NS) {i j : ℕ} {x y : ℤ}
    (hx : x ∈ A S i) (hy : y ∈ A S j) :
    (ell S (resOf S (carrySum S x y)) : ℤ) ≤
      min (S.q : ℤ) ((i : ℤ) + (j : ℤ) + kappaXY S x y) :=
  (carrykunz_carry S hx hy).2

/-- **Theorem `thm:carrykunz` (3)**: the cumulative inclusion
`L_a + L_b ⊆ L_{a+b+1}`. -/
theorem carrykunz_Lcum_subset (S : NS) (a b : ℕ) (hab : a + b + 1 ≤ S.q - 1) :
    sumsetMod S.mult (Lcum S a) (Lcum S b) ⊆ Lcum S (a + b + 1) := by
  intro z hz
  rw [mem_sumsetMod] at hz
  rcases hz with ⟨r, hr, s, hs, rfl⟩
  rw [mem_Lcum] at hr hs
  rcases hr with ⟨hrlt, hra⟩
  rcases hs with ⟨hslt, hsb⟩
  set x : ℤ := (r : ℤ) - (S.mult : ℤ) * (eps S r : ℤ)
  set y : ℤ := (s : ℤ) - (S.mult : ℤ) * (eps S s : ℤ)
  have hx : x ∈ A S (ell S r) := canonical_mem_A S hrlt
  have hy : y ∈ A S (ell S s) := canonical_mem_A S hslt
  have hsum : carrySum S x y =
      (((r + s) % S.mult : ℕ) : ℤ) -
        (S.mult : ℤ) * (eps S ((r + s) % S.mult) : ℤ) :=
    carrySum_canonical S hrlt hslt
  have hres : resOf S (carrySum S x y) = (r + s) % S.mult := by
    rw [hsum]
    exact resOf_canonical S (Nat.mod_lt _ S.mult_pos)
  have hmemA : carrySum S x y ∈ A S (ell S ((r + s) % S.mult)) := by
    have h := (carrykunz_carry S hx hy).1
    rwa [hres] at h
  have hlev : (ell S ((r + s) % S.mult) : ℤ) ≤
      min (S.q : ℤ) ((ell S r : ℤ) + (ell S s : ℤ) + kappaXY S x y) := by
    have h := (carrykunz_carry S hx hy).2
    rwa [hres] at h
  have hκ := (kappaXY_canonical_bounds S hrlt hslt).2
  have hmemL : (r + s) % S.mult ∈ Lcum S (a + b + 1) := by
    rw [mem_Lcum]
    refine ⟨Nat.mod_lt _ S.mult_pos, ?_⟩
    have hmin := min_le_right (S.q : ℤ)
      ((ell S r : ℤ) + (ell S s : ℤ) + kappaXY S x y)
    have hnat : (ell S ((r + s) % S.mult) : ℤ) ≤ (a : ℤ) + (b : ℤ) + 1 := by
      have hra' : (ell S r : ℤ) ≤ (a : ℤ) := by exact_mod_cast hra
      have hsb' : (ell S s : ℤ) ≤ (b : ℤ) := by exact_mod_cast hsb
      linarith [hlev, hmin, hκ, hra', hsb']
    exact_mod_cast hnat
  exact hmemL

/-! ## Decomposable level sets (`thm:decomposablelevel`) -/

/-- A nonzero Apéry element `w_r` is decomposable in `S`. -/
def IsDecompAp (S : NS) (r : ℕ) : Prop :=
  ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ wRes S r = y + z

/-- The decomposable part of the shifted level set `A_k`. -/
def IsDecompShift (S : NS) (k : ℕ) (z : ℤ) : Prop :=
  ∃ r < S.mult, ell S r = k ∧ z = (wRes S r : ℤ) - (k : ℤ) * S.mult ∧ IsDecompAp S r

/-- Every element of `S` decomposes as `w_{y mod m} + k m`. -/
lemma exists_eq_wRes_add_mul (S : NS) {y : ℕ} (hy : y ∈ S) :
    ∃ k : ℕ, y = wRes S (y % S.mult) + k * S.mult := by
  let r : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
  have hwr : wRes S (y % S.mult) = S.aperyRep r := by
    unfold wRes
    have hfin : (⟨(y % S.mult) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) = r :=
      Fin.ext (Nat.mod_mod _ _)
    rw [hfin]
  have hle : wRes S (y % S.mult) ≤ y := by
    rw [hwr]
    exact S.aperyRep_le r hy rfl
  have hmod : wRes S (y % S.mult) % S.mult = y % S.mult := by
    rw [wRes_mod S (y % S.mult), Nat.mod_mod]
  have hdvd : S.mult ∣ y - wRes S (y % S.mult) := by
    apply (Nat.modEq_iff_dvd' hle).1
    exact hmod
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hsub : y - wRes S (y % S.mult) = k * S.mult := by
    rw [hk, Nat.mul_comm]
  omega

lemma mod_residue_of_wRes_eq (S : NS) {r a b : ℕ}
    (hwab : wRes S r = wRes S a + wRes S b) :
    (a + b) % S.mult = r % S.mult := by
  have h2 : (wRes S a + wRes S b) % S.mult = (a + b) % S.mult := by
    rw [Nat.add_mod, wRes_mod S a, wRes_mod S b, ← Nat.add_mod]
  have h3 : (wRes S a + wRes S b) % S.mult = r % S.mult := by
    rw [← hwab, wRes_mod S r]
  exact h2.symm.trans h3

/-- **Theorem `thm:decomposablelevel` (apery-sum characterisation)**:
for `r ≠ 0`, `w_r` is decomposable iff it is a sum of two nonzero Apéry
elements. -/
theorem decomp_iff_sum_apery (S : NS) {r : ℕ} (hr0 : r ≠ 0) (hr : r < S.mult) :
    IsDecompAp S r ↔
      ∃ a b : ℕ, a < S.mult ∧ b < S.mult ∧ a ≠ 0 ∧ b ≠ 0 ∧
        wRes S r = wRes S a + wRes S b := by
  constructor
  · rintro ⟨y, z, hyS, hzS, hy0, hz0, hwr⟩
    rcases exists_eq_wRes_add_mul S hyS with ⟨u, hy_eq⟩
    rcases exists_eq_wRes_add_mul S hzS with ⟨v, hz_eq⟩
    set a := y % S.mult with ha_def
    set b := z % S.mult with hb_def
    have ha : a < S.mult := Nat.mod_lt _ S.mult_pos
    have hb : b < S.mult := Nat.mod_lt _ S.mult_pos
    have hcong : (wRes S a + wRes S b) % S.mult = wRes S r % S.mult := by
      have h1 : (wRes S a + wRes S b) % S.mult = (a + b) % S.mult := by
        rw [Nat.add_mod, wRes_mod S a, wRes_mod S b, Nat.mod_mod, Nat.mod_mod]
      have h2 : wRes S r % S.mult = (a + b) % S.mult := by
        have hyz : y + z = wRes S a + wRes S b + (u + v) * S.mult := by
          have hy' : y = wRes S a + u * S.mult := by simpa [a] using hy_eq
          have hz' : z = wRes S b + v * S.mult := by simpa [b] using hz_eq
          rw [hy', hz']; ring
        have hwr' : wRes S r = wRes S a + wRes S b + (u + v) * S.mult := by
          rw [hwr, hyz]
        rw [hwr', Nat.mul_comm (u + v) S.mult, Nat.add_mul_mod_self_left]
        exact h1
      rw [h1, h2]
    have hle_sum : wRes S a + wRes S b ≤ wRes S r := by
      have hy' : y = wRes S a + u * S.mult := by simpa [a] using hy_eq
      have hz' : z = wRes S b + v * S.mult := by simpa [b] using hz_eq
      rw [hwr, hy', hz']
      omega
    have heq_sum : wRes S a + wRes S b = wRes S r := by
      by_contra hne
      have hlt : wRes S a + wRes S b < wRes S r := lt_of_le_of_ne hle_sum hne
      have hdvd : S.mult ∣ wRes S r - (wRes S a + wRes S b) := by
        apply (Nat.modEq_iff_dvd' hle_sum).1
        exact hcong
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, Nat.mul_zero] at hk
        omega
      have hwm_mem : wRes S r - S.mult ∈ S := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
        have hk'' : k = k' + 1 := by omega
        have hwr_eq : wRes S r = (wRes S a + wRes S b) + S.mult * k := by
          calc wRes S r = (wRes S r - (wRes S a + wRes S b)) + (wRes S a + wRes S b) :=
                (Nat.sub_add_cancel hle_sum).symm
            _ = (wRes S a + wRes S b) + S.mult * k := by rw [hk, Nat.add_comm]
        have hdecomp : wRes S r - S.mult = (wRes S a + wRes S b) + k' * S.mult := by
          rw [hwr_eq, hk'', Nat.mul_add, Nat.mul_one, Nat.mul_comm S.mult k']
          omega
        rw [hdecomp]
        exact S.add_mem (S.add_mem (wRes_mem S a) (wRes_mem S b)) (S.mul_mult_mem k')
      have hAp := (S.mem_apery).1 (wRes_apery S r)
      have hge_m : S.mult ≤ wRes S r := by
        by_contra hltm
        have hwlt : wRes S r < S.mult := Nat.lt_of_not_ge hltm
        have hmodr := wRes_mod S r
        rw [Nat.mod_eq_of_lt hwlt, Nat.mod_eq_of_lt hr] at hmodr
        have hpos : 0 < wRes S r := by omega
        have := S.mult_le (wRes_mem S r) hpos
        omega
      rcases hAp.2 with hsmall | hnot
      · omega
      · exact hnot hwm_mem
    refine ⟨a, b, ha, hb, ?_, ?_, heq_sum.symm⟩
    · intro ha0
      have hwa0 : wRes S a = 0 := by rw [ha0]; exact wRes_zero S
      have hy' : y = wRes S a + u * S.mult := by simpa [a] using hy_eq
      have hz' : z = wRes S b + v * S.mult := by simpa [b] using hz_eq
      have hz_ge : wRes S b ≤ z := by rw [hz']; omega
      have hwr_ge : wRes S r ≤ z := by
        rw [← heq_sum, hwa0, Nat.zero_add]
        exact hz_ge
      omega
    · intro hb0
      have hwb0 : wRes S b = 0 := by rw [hb0]; exact wRes_zero S
      have hy' : y = wRes S a + u * S.mult := by simpa [a] using hy_eq
      have hz' : z = wRes S b + v * S.mult := by simpa [b] using hz_eq
      have hy_ge : wRes S a ≤ y := by rw [hy']; omega
      have hwr_ge : wRes S r ≤ y := by
        rw [← heq_sum, hwb0, Nat.add_zero]
        exact hy_ge
      omega
  · rintro ⟨a, b, ha, hb, ha0, hb0, heq⟩
    have hwa_pos : 0 < wRes S a := by
      by_contra hle
      have hz : wRes S a = 0 := by omega
      have hmod := wRes_mod S a
      rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt ha] at hmod
      exact ha0 hmod.symm
    have hwb_pos : 0 < wRes S b := by
      by_contra hle
      have hz : wRes S b = 0 := by omega
      have hmod := wRes_mod S b
      rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt hb] at hmod
      exact hb0 hmod.symm
    exact ⟨wRes S a, wRes S b, wRes_mem S a, wRes_mem S b, hwa_pos, hwb_pos, heq⟩

/-- Key level form of `thm:decomposablelevel`. -/
theorem decomp_shift_iff_carry (S : NS) {k : ℕ} {z : ℤ}
    (hz : z ∈ A S k) (hk1 : 1 ≤ k) :
    IsDecompShift S k z ↔
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ S.q ∧ 1 ≤ j ∧ j ≤ S.q ∧
        ∃ x ∈ A S i, ∃ y ∈ A S j,
          (i : ℤ) + (j : ℤ) + kappaXY S x y = (k : ℤ) ∧ carrySum S x y = z := by
  constructor
  · rintro ⟨r, hr, hℓr, hzr, hdec⟩
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, ell_zero] at hℓr
      omega
    rw [decomp_iff_sum_apery S hr0 hr] at hdec
    rcases hdec with ⟨a, b, ha, hb, ha0, hb0, hwab⟩
    have hℓa0 : ell S a ≠ 0 := by
      intro h
      exact ha0 ((ell_zero_iff S a ha).mp h)
    have hℓb0 : ell S b ≠ 0 := by
      intro h
      exact hb0 ((ell_zero_iff S b hb).mp h)
    have hc0r : (a + b) % S.mult = r := by
      have hmod := mod_residue_of_wRes_eq S hwab
      simpa [Nat.mod_eq_of_lt hr] using hmod
    have hcarry_eq : carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
        ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) = z := by
      rw [carrySum_canonical S ha hb]
      have hcanon_r : (((a + b) % S.mult : ℕ) : ℤ) -
          (S.mult : ℤ) * (eps S ((a + b) % S.mult) : ℤ) =
          (wRes S r : ℤ) - (ell S r : ℤ) * (S.mult : ℤ) := by
        rw [hc0r, ← wRes_sub_level_mul S hr]
      rw [hcanon_r, hℓr, hzr]
    have hwa_eq : (wRes S a : ℤ) = (ell S a : ℤ) * (S.mult : ℤ) +
        ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)) := by
      have h := wRes_int_eq_of_lt S ha
      linarith
    have hwb_eq : (wRes S b : ℤ) = (ell S b : ℤ) * (S.mult : ℤ) +
        ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) := by
      have h := wRes_int_eq_of_lt S hb
      linarith
    have hwabZ : (wRes S a : ℤ) + (wRes S b : ℤ) = (wRes S r : ℤ) := by
      rw [hwab]
      push_cast
      ring
    have hxy : ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)) +
        ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) =
        carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) +
        kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) * (S.mult : ℤ) := by
      unfold carrySum; ring
    have hsum_eq : ((ell S a : ℤ) + (ell S b : ℤ) +
        kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ))) * (S.mult : ℤ) +
        carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) = (wRes S r : ℤ) := by
      calc (((ell S a : ℤ) + (ell S b : ℤ) +
            kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
              ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ))) * (S.mult : ℤ) +
            carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
              ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)))
          = (wRes S a : ℤ) + (wRes S b : ℤ) := by
            rw [hwa_eq, hwb_eq]
            linear_combination -hxy
        _ = (wRes S r : ℤ) := hwabZ
    have hzr' : z = (wRes S r : ℤ) - (k : ℤ) * (S.mult : ℤ) := hzr
    have hκeq : (ell S a : ℤ) + (ell S b : ℤ) +
        kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) = (k : ℤ) := by
      have h1 : ((ell S a : ℤ) + (ell S b : ℤ) +
          kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
            ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ))) * (S.mult : ℤ) + z =
          (wRes S r : ℤ) := by
        rw [← hcarry_eq]; exact hsum_eq
      have hmul : (((ell S a : ℤ) + (ell S b : ℤ) +
          kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
            ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ))) - (k : ℤ)) *
          (S.mult : ℤ) = 0 := by
        linear_combination h1 - hzr'
      have hmne : (S.mult : ℤ) ≠ 0 := by
        exact_mod_cast (ne_of_gt S.mult_pos)
      have hzero := mul_eq_zero.mp hmul
      rcases hzero with h | h
      · linarith
      · exact absurd h hmne
    exact ⟨ell S a, ell S b, by omega, ell_le_q S a, by omega, ell_le_q S b,
      ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)), canonical_mem_A S ha,
      ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)), canonical_mem_A S hb,
      hκeq, hcarry_eq⟩
  · rintro ⟨i, j, hi1, hiq, hj1, hjq, x, hx, y, hy, hκeq, hzeq⟩
    rw [mem_A_iff_form] at hx hy hz
    rcases hx with ⟨a, ha, hℓa, rfl⟩
    rcases hy with ⟨b, hb, hℓb, rfl⟩
    rcases hz with ⟨r, hr, hℓr, hzr⟩
    have hzr' : z = (wRes S r : ℤ) - (k : ℤ) * (S.mult : ℤ) := by
      rw [hzr, ← wRes_sub_level_mul S hr, hℓr]
    have hcarry := carrySum_canonical S ha hb
    have hκ := kappaXY_canonical S ha hb
    have hz_eq : (((a + b) % S.mult : ℕ) : ℤ) -
        (S.mult : ℤ) * (eps S ((a + b) % S.mult) : ℤ) =
        (wRes S r : ℤ) - (k : ℤ) * (S.mult : ℤ) := by
      rw [← hcarry, hzeq]
      exact hzr'
    have hc0r : (a + b) % S.mult = r := by
      have hres1 := resOf_canonical S (Nat.mod_lt (a + b) S.mult_pos)
      have hres2 : resOf S ((wRes S r : ℤ) - (k : ℤ) * (S.mult : ℤ)) = r := by
        rw [← hℓr, wRes_sub_level_mul S hr]
        exact resOf_canonical S hr
      have := congrArg (resOf S) hz_eq
      rw [hres1, hres2] at this
      exact this
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, ell_zero] at hℓa
      omega
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, ell_zero] at hℓb
      omega
    have hwab : wRes S r = wRes S a + wRes S b := by
      have hwa_eq : (wRes S a : ℤ) = (ell S a : ℤ) * (S.mult : ℤ) +
          ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)) := by
        have h := wRes_int_eq_of_lt S ha; linarith
      have hwb_eq : (wRes S b : ℤ) = (ell S b : ℤ) * (S.mult : ℤ) +
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) := by
        have h := wRes_int_eq_of_lt S hb; linarith
      have hxy : ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ)) +
          ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) =
          carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
            ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) +
          kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
            ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) * (S.mult : ℤ) := by
        unfold carrySum; ring
      have hκk : (ell S a : ℤ) + (ell S b : ℤ) +
          kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
            ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) = (k : ℤ) := by
        rw [hℓa, hℓb, hκ]
        rw [hκ] at hκeq
        exact hκeq
      have hsum1 : (wRes S a : ℤ) + (wRes S b : ℤ) =
          ((ell S a : ℤ) + (ell S b : ℤ) +
            kappaXY S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
              ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ))) * (S.mult : ℤ) +
            carrySum S ((a : ℤ) - (S.mult : ℤ) * (eps S a : ℤ))
              ((b : ℤ) - (S.mult : ℤ) * (eps S b : ℤ)) := by
        rw [hwa_eq, hwb_eq]
        linear_combination hxy
      have hsum2 : (wRes S a : ℤ) + (wRes S b : ℤ) = (wRes S r : ℤ) := by
        rw [hsum1, hκk, hzeq, hzr']
        ring
      have hcast : ((wRes S r : ℤ)) = ((wRes S a + wRes S b : ℕ) : ℤ) := by
        push_cast
        exact hsum2.symm
      exact_mod_cast hcast
    refine ⟨r, hr, hℓr, ?_, ?_⟩
    · exact hzr'
    · rw [decomp_iff_sum_apery S (by intro h0; rw [h0, ell_zero] at hℓr; omega) hr]
      exact ⟨a, b, ha, hb, ha0, hb0, hwab⟩

/-- The decomposable part of `A_k`. -/
noncomputable def decompPart (S : NS) (k : ℕ) : Finset ℤ := by
  classical
  exact (A S k).filter (fun z => IsDecompShift S k z)

/-- The image `{x ⊕ y : 1 ≤ i,j ≤ q, x ∈ A_i, y ∈ A_j, i+j+κ(x,y)=k}`. -/
noncomputable def carryImage (S : NS) (k : ℕ) : Finset ℤ := by
  classical
  exact ((Finset.range (S.q + 1)).biUnion (fun i =>
    (Finset.range (S.q + 1)).biUnion (fun j =>
      (((A S i).biUnion (fun x => (A S j).image (fun y => (x, y)))).filter
        (fun p => 1 ≤ i ∧ 1 ≤ j ∧
          (i : ℤ) + (j : ℤ) + kappaXY S p.1 p.2 = (k : ℤ)))))).image
    (fun p => carrySum S p.1 p.2)

lemma mem_carryImage_iff (S : NS) (k : ℕ) (z : ℤ) :
    z ∈ carryImage S k ↔
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ S.q ∧ 1 ≤ j ∧ j ≤ S.q ∧
        ∃ x ∈ A S i, ∃ y ∈ A S j,
          (i : ℤ) + (j : ℤ) + kappaXY S x y = (k : ℤ) ∧ carrySum S x y = z := by
  classical
  unfold carryImage
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hp⟩
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpairs, hcond⟩
    rcases Finset.mem_biUnion.mp hpairs with ⟨x, hx, hpx⟩
    rcases Finset.mem_image.mp hpx with ⟨y, hy, rfl⟩
    rcases hcond with ⟨hi1, hj1, hκ⟩
    have hiq : i ≤ S.q := by have := Finset.mem_range.mp hi; omega
    have hjq : j ≤ S.q := by have := Finset.mem_range.mp hj; omega
    exact ⟨i, j, hi1, hiq, hj1, hjq, x, hx, y, hy, hκ, rfl⟩
  · rintro ⟨i, j, hi1, hiq, hj1, hjq, x, hx, y, hy, hκ, rfl⟩
    refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hi1, hj1, hκ⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hx, ?_⟩
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

/-- **Theorem `thm:decomposablelevel`**:
`A_k^dec = {x ⊕ y : 1 ≤ i,j ≤ q, x ∈ A_i, y ∈ A_j, i+j+κ(x,y)=k} ∩ A_k`. -/
theorem thm_decomposablelevel (S : NS) {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ S.q) :
    decompPart S k = (carryImage S k) ∩ A S k := by
  classical
  ext z
  rw [Finset.mem_inter]
  constructor
  · intro hz
    rw [decompPart, Finset.mem_filter] at hz
    rcases hz with ⟨hzA, hdec⟩
    refine ⟨?_, hzA⟩
    rw [mem_carryImage_iff]
    exact (decomp_shift_iff_carry S hzA hk1).mp hdec
  · rintro ⟨hzC, hzA⟩
    rw [decompPart, Finset.mem_filter]
    refine ⟨hzA, ?_⟩
    rw [decomp_shift_iff_carry S hzA hk1]
    exact (mem_carryImage_iff S k z).mp hzC

end Sumsets
end NumericalSemigroup

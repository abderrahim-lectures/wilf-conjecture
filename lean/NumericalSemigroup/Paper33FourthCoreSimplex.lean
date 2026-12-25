import NumericalSemigroup.Paper33FourthCoreMoments

/-! # Lemma `lem:saturation` and Theorem `thm:primeobstruction`

This file formalizes two labelled results of the fourth-core workstream of
Paper 33 v4:

* `lem:saturation`: if `a+b+c ≡ 0 (mod M)` and the linear map
  `(i,j,k) ↦ a i + b j + c k` is injective on the boundary simplex `B_d`,
  then every interior point of `S_d` has the same residue as a boundary point.
* `thm:primeobstruction`: if a prime `p ≥ 7` divides `m_d = |B_d|`, then `B_d`
  admits no injective linear map modulo `m_d`.

The proof of the prime obstruction follows the paper: the first three moments
mod `p` give a triangular system for `e_1=a+b+c`, `e_2=ab+ac+bc`,
`e_3=abc`, and the polynomial identities listed in the paper show the
coefficients are nonzero modulo `p`. -/

namespace NumericalSemigroup.Paper33

open scoped BigOperators
set_option linter.all false
noncomputable section

/-! ## Lemma `lem:saturation` -/

/-- `linZMod` is linear in the coordinates (definition expanded). -/
lemma linZMod_eq (m : ℕ) (a b c : ℤ) (u : P3) :
    linZMod m a b c u =
      (a : ZMod m) * (u.x : ZMod m) + (b : ZMod m) * (u.y : ZMod m) +
        (c : ZMod m) * (u.z : ZMod m) := by
  unfold linZMod
  push_cast
  ring

/-- Subtracting a common `t` from all coordinates shifts `linZMod` by
`- t (a+b+c)`. -/
lemma linZMod_sub_common (m : ℕ) (a b c : ℤ) (u : P3) (t : ℕ)
    (hx : t ≤ u.x) (hy : t ≤ u.y) (hz : t ≤ u.z) :
    linZMod m a b c ⟨u.x - t, u.y - t, u.z - t⟩ =
      linZMod m a b c u -
        (t : ZMod m) * (((a + b + c : ℤ)) : ZMod m) := by
  rw [linZMod_eq, linZMod_eq]
  have hx' : ((u.x - t : ℕ) : ZMod m) = (u.x : ZMod m) - (t : ZMod m) := by
    rw [Nat.cast_sub hx]
  have hy' : ((u.y - t : ℕ) : ZMod m) = (u.y : ZMod m) - (t : ZMod m) := by
    rw [Nat.cast_sub hy]
  have hz' : ((u.z - t : ℕ) : ZMod m) = (u.z : ZMod m) - (t : ZMod m) := by
    rw [Nat.cast_sub hz]
  rw [hx', hy', hz']
  push_cast
  ring

/-- **Lemma `lem:saturation`.** Let `d ≥ 2`, `M ≥ |B_d|`, and
`φ(i,j,k) = a i + b j + c k mod M` be injective on `B_d`.  If
`a+b+c ≡ 0 mod M`, then every interior point `u ∈ S_d \ B_d` has
`φ(u) ∈ φ(B_d)`. -/
theorem saturation (d M : ℕ) (hd : 2 ≤ d) (hM : (bdry d).card ≤ M)
    (a b c : ℤ)
    (hinj : Set.InjOn (fun u : P3 => linZMod M a b c u) (bdry d : Set P3))
    (hsum : (a : ZMod M) + (b : ZMod M) + (c : ZMod M) = 0)
    (u : P3) (huS : u ∈ simplexS d) (huNotB : u ∉ bdry d) :
    ∃ w ∈ bdry d, linZMod M a b c w = linZMod M a b c u := by
  classical
  -- `u` lies in the simplex and has no zero coordinate.
  have hsum_le : u.x + u.y + u.z ≤ d := mem_simplexS.mp huS
  have hx0 : u.x ≠ 0 := by
    intro h
    exact huNotB (mem_bdry.mpr ⟨hsum_le, Or.inl h⟩)
  have hy0 : u.y ≠ 0 := by
    intro h
    exact huNotB (mem_bdry.mpr ⟨hsum_le, Or.inr (Or.inl h)⟩)
  have hz0 : u.z ≠ 0 := by
    intro h
    exact huNotB (mem_bdry.mpr ⟨hsum_le, Or.inr (Or.inr h)⟩)
  have hx1 : 1 ≤ u.x := by omega
  have hy1 : 1 ≤ u.y := by omega
  have hz1 : 1 ≤ u.z := by omega
  -- take `t = min x (min y z)` and subtract it from all coordinates
  let t : ℕ := Nat.min u.x (Nat.min u.y u.z)
  have ht_le_x : t ≤ u.x := Nat.min_le_left _ _
  have ht_le_y : t ≤ u.y := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have ht_le_z : t ≤ u.z := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have ht_eq : t = u.x ∨ t = u.y ∨ t = u.z := by
    have hyz : Nat.min u.y u.z = u.y ∨ Nat.min u.y u.z = u.z := by
      rcases le_total u.y u.z with h | h
      · exact Or.inl (Nat.min_eq_left h)
      · exact Or.inr (Nat.min_eq_right h)
    rcases le_total u.x (Nat.min u.y u.z) with h | h
    · exact Or.inl (Nat.min_eq_left h)
    · have h2 : t = Nat.min u.y u.z := Nat.min_eq_right h
      rcases hyz with h3 | h3
      · exact Or.inr (Or.inl (h2.trans h3))
      · exact Or.inr (Or.inr (h2.trans h3))
  have ht_pos : 1 ≤ t := by
    rcases ht_eq with h | h | h <;> omega
  -- the shifted point `w`
  let w : P3 := ⟨u.x - t, u.y - t, u.z - t⟩
  have hw_bdry : w ∈ bdry d := by
    rw [mem_bdry]
    constructor
    · -- coordinate sum of `w` is at most `d`
      have hwx : w.x = u.x - t := rfl
      have hwy : w.y = u.y - t := rfl
      have hwz : w.z = u.z - t := rfl
      change u.x - t + (u.y - t) + (u.z - t) ≤ d
      omega
    · -- one coordinate of `w` is zero
      rcases ht_eq with h | h | h
      · exact Or.inl (by change u.x - t = 0; omega)
      · exact Or.inr (Or.inl (by change u.y - t = 0; omega))
      · exact Or.inr (Or.inr (by change u.z - t = 0; omega))
  refine ⟨w, hw_bdry, ?_⟩
  -- evaluate the linear form modulo `M`
  have hsub := linZMod_sub_common M a b c u t ht_le_x ht_le_y ht_le_z
  have hsum' : (((a + b + c : ℤ)) : ZMod M) = 0 := by
    push_cast
    rw [hsum]
  rw [show w = ⟨u.x - t, u.y - t, u.z - t⟩ by rfl, hsub, hsum', mul_zero, sub_zero]

/-! ## Coordinate permutations of `B_d` and symmetry of its moments -/

/-- Swap the first two coordinates. -/
def swapXY (u : P3) : P3 := ⟨u.y, u.x, u.z⟩

/-- Swap the first and third coordinates. -/
def fcSwapXZ (u : P3) : P3 := ⟨u.z, u.y, u.x⟩

/-- Swap the last two coordinates. -/
def fcSwapYZ (u : P3) : P3 := ⟨u.x, u.z, u.y⟩

/-- `swapXY` is an involution. -/
lemma swapXY_invol (u : P3) : swapXY (swapXY u) = u := by
  apply P3.ext' <;> simp [swapXY]

/-- `fcSwapXZ` is an involution. -/
lemma fcSwapXZInvol (u : P3) : fcSwapXZ (fcSwapXZ u) = u := by
  apply P3.ext' <;> simp [fcSwapXZ]

/-- `fcSwapYZ` is an involution. -/
lemma fcSwapYZInvol (u : P3) : fcSwapYZ (fcSwapYZ u) = u := by
  apply P3.ext' <;> simp [fcSwapYZ]

/-- `bdry d` is invariant under `swapXY`. -/
lemma mem_bdry_swapXY {d : ℕ} {u : P3} : swapXY u ∈ bdry d ↔ u ∈ bdry d := by
  rw [mem_bdry, mem_bdry]
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨by simp only [swapXY, P3.x, P3.y, P3.z] at h ⊢; omega, ?_⟩
    simp only [swapXY, P3.x, P3.y, P3.z] at hz ⊢
    tauto
  · rintro ⟨h, hz⟩
    refine ⟨by simp only [swapXY, P3.x, P3.y, P3.z] at h ⊢; omega, ?_⟩
    simp only [swapXY, P3.x, P3.y, P3.z] at hz ⊢
    tauto

/-- `bdry d` is invariant under `fcSwapXZ`. -/
lemma mem_bdry_swapXZ {d : ℕ} {u : P3} : fcSwapXZ u ∈ bdry d ↔ u ∈ bdry d := by
  rw [mem_bdry, mem_bdry]
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨by simp only [fcSwapXZ, P3.x, P3.y, P3.z] at h ⊢; omega, ?_⟩
    simp only [fcSwapXZ, P3.x, P3.y, P3.z] at hz ⊢
    tauto
  · rintro ⟨h, hz⟩
    refine ⟨by simp only [fcSwapXZ, P3.x, P3.y, P3.z] at h ⊢; omega, ?_⟩
    simp only [fcSwapXZ, P3.x, P3.y, P3.z] at hz ⊢
    tauto

/-- `bdry d` is invariant under `fcSwapYZ`. -/
lemma mem_bdry_swapYZ {d : ℕ} {u : P3} : fcSwapYZ u ∈ bdry d ↔ u ∈ bdry d := by
  rw [mem_bdry, mem_bdry]
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨by simp only [fcSwapYZ, P3.x, P3.y, P3.z] at h ⊢; omega, ?_⟩
    simp only [fcSwapYZ, P3.x, P3.y, P3.z] at hz ⊢
    tauto
  · rintro ⟨h, hz⟩
    refine ⟨by simp only [fcSwapYZ, P3.x, P3.y, P3.z] at h ⊢; omega, ?_⟩
    simp only [fcSwapYZ, P3.x, P3.y, P3.z] at hz ⊢
    tauto

/-- Summation symmetry on `bdry d` under `swapXY`. -/
lemma sum_bdry_swapXY {M : Type*} [AddCommMonoid M] (d : ℕ) (f : P3 → M) :
    ∑ u ∈ bdry d, f (swapXY u) = ∑ u ∈ bdry d, f u := by
  have hinj : Set.InjOn swapXY (bdry d : Set P3) := by
    intro a ha b hb h
    have := congrArg swapXY h
    simpa [swapXY_invol] using this
  have himg : (bdry d).image swapXY = bdry d := by
    ext u
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_bdry_swapXY).mp hv
    · intro hu
      exact ⟨swapXY u, (mem_bdry_swapXY).mpr hu, swapXY_invol u⟩
  rw [← Finset.sum_image hinj, himg]

/-- Summation symmetry on `bdry d` under `fcSwapXZ`. -/
lemma sum_bdry_swapXZ {M : Type*} [AddCommMonoid M] (d : ℕ) (f : P3 → M) :
    ∑ u ∈ bdry d, f (fcSwapXZ u) = ∑ u ∈ bdry d, f u := by
  have hinj : Set.InjOn fcSwapXZ (bdry d : Set P3) := by
    intro a ha b hb h
    have := congrArg fcSwapXZ h
    simpa [fcSwapXZInvol] using this
  have himg : (bdry d).image fcSwapXZ = bdry d := by
    ext u
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_bdry_swapXZ).mp hv
    · intro hu
      exact ⟨fcSwapXZ u, (mem_bdry_swapXZ).mpr hu, fcSwapXZInvol u⟩
  rw [← Finset.sum_image hinj, himg]

/-- Summation symmetry on `bdry d` under `fcSwapYZ`. -/
lemma sum_bdry_swapYZ {M : Type*} [AddCommMonoid M] (d : ℕ) (f : P3 → M) :
    ∑ u ∈ bdry d, f (fcSwapYZ u) = ∑ u ∈ bdry d, f u := by
  have hinj : Set.InjOn fcSwapYZ (bdry d : Set P3) := by
    intro a ha b hb h
    have := congrArg fcSwapYZ h
    simpa [fcSwapYZInvol] using this
  have himg : (bdry d).image fcSwapYZ = bdry d := by
    ext u
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_bdry_swapYZ).mp hv
    · intro hu
      exact ⟨fcSwapYZ u, (mem_bdry_swapYZ).mpr hu, fcSwapYZInvol u⟩
  rw [← Finset.sum_image hinj, himg]

/-! ## Casting integer moments to `ZMod p` -/

/-- Cast of `zMomentX1` into `ZMod p`. -/
lemma zMomentX1_cast (d p : ℕ) :
    ((zMomentX1 d : ℤ) : ZMod p) = ∑ u ∈ bdry d, (u.x : ZMod p) := by
  rw [zMomentX1, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp

/-- Cast of `zMomentX2` into `ZMod p`. -/
lemma zMomentX2_cast (d p : ℕ) :
    ((zMomentX2 d : ℤ) : ZMod p) = ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 := by
  rw [zMomentX2, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp

/-- Cast of `zMomentX3` into `ZMod p`. -/
lemma zMomentX3_cast (d p : ℕ) :
    ((zMomentX3 d : ℤ) : ZMod p) = ∑ u ∈ bdry d, (u.x : ZMod p) ^ 3 := by
  rw [zMomentX3, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp

/-- Cast of `zMomentXY` into `ZMod p`. -/
lemma zMomentXY_cast (d p : ℕ) :
    ((zMomentXY d : ℤ) : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p) := by
  rw [zMomentXY, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp

/-- Cast of `zMomentX2Y` into `ZMod p`. -/
lemma zMomentX2Y_cast (d p : ℕ) :
    ((zMomentX2Y d : ℤ) : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p) := by
  rw [zMomentX2Y, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp

/-- Cast of `zMomentXYZ` into `ZMod p`. -/
lemma zMomentXYZ_cast (d p : ℕ) :
    ((zMomentXYZ d : ℤ) : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p) * (u.z : ZMod p) := by
  rw [zMomentXYZ, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp

/-! ## Helper lemmas for the modular moment expansion -/

/-- Equality of the `x`- and `y`-first moments in `ZMod p`. -/
lemma sum_bdry_y_eq_x (d p : ℕ) :
    ∑ u ∈ bdry d, (u.y : ZMod p) = ∑ u ∈ bdry d, (u.x : ZMod p) := by
  have h := sum_bdry_swapXY (M := ZMod p) d (fun u => (u.x : ZMod p))
  simpa [swapXY] using h

/-- Equality of the `x`- and `z`-first moments in `ZMod p`. -/
lemma sum_bdry_z_eq_x (d p : ℕ) :
    ∑ u ∈ bdry d, (u.z : ZMod p) = ∑ u ∈ bdry d, (u.x : ZMod p) := by
  have h := sum_bdry_swapXZ (M := ZMod p) d (fun u => (u.x : ZMod p))
  simpa [fcSwapXZ] using h

/-- Equality of the `x`- and `y`-second moments in `ZMod p`. -/
lemma sum_bdry_y_sq_eq_x (d p : ℕ) :
    ∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 = ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 := by
  have h := sum_bdry_swapXY (M := ZMod p) d (fun u => (u.x : ZMod p) ^ 2)
  simpa [swapXY] using h

/-- Equality of the `x`- and `z`-second moments in `ZMod p`. -/
lemma sum_bdry_z_sq_eq_x (d p : ℕ) :
    ∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 = ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 := by
  have h := sum_bdry_swapXZ (M := ZMod p) d (fun u => (u.x : ZMod p) ^ 2)
  simpa [fcSwapXZ] using h

/-- Equality of the `x`- and `y`-third moments in `ZMod p`. -/
lemma sum_bdry_y_cube_eq_x (d p : ℕ) :
    ∑ u ∈ bdry d, (u.y : ZMod p) ^ 3 = ∑ u ∈ bdry d, (u.x : ZMod p) ^ 3 := by
  have h := sum_bdry_swapXY (M := ZMod p) d (fun u => (u.x : ZMod p) ^ 3)
  simpa [swapXY] using h

/-- Equality of the `x`- and `z`-third moments in `ZMod p`. -/
lemma sum_bdry_z_cube_eq_x (d p : ℕ) :
    ∑ u ∈ bdry d, (u.z : ZMod p) ^ 3 = ∑ u ∈ bdry d, (u.x : ZMod p) ^ 3 := by
  have h := sum_bdry_swapXZ (M := ZMod p) d (fun u => (u.x : ZMod p) ^ 3)
  simpa [fcSwapXZ] using h

/-- Equality `∑ y^2 x = ∑ x^2 y` on `B_d`. -/
lemma sum_bdry_y2x_eq_x2y (d p : ℕ) :
    ∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 * (u.x : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p) := by
  have h := sum_bdry_swapXY (M := ZMod p) d
    (fun u => (u.x : ZMod p) ^ 2 * (u.y : ZMod p))
  simpa [swapXY] using h

/-- Equality `∑ x^2 z = ∑ x^2 y` on `B_d`. -/
lemma sum_bdry_x2z_eq_x2y (d p : ℕ) :
    ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.z : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p) := by
  have h := sum_bdry_swapYZ (M := ZMod p) d
    (fun u => (u.x : ZMod p) ^ 2 * (u.y : ZMod p))
  simpa [fcSwapYZ] using h

/-- Equality `∑ z^2 x = ∑ x^2 z` on `B_d`. -/
lemma sum_bdry_z2x_eq_x2z (d p : ℕ) :
    ∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 * (u.x : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.z : ZMod p) := by
  have h := sum_bdry_swapXZ (M := ZMod p) d
    (fun u => (u.x : ZMod p) ^ 2 * (u.z : ZMod p))
  simpa [fcSwapXZ] using h

/-- Equality `∑ y^2 z = ∑ x^2 z` on `B_d`. -/
lemma sum_bdry_y2z_eq_x2z (d p : ℕ) :
    ∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 * (u.z : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.z : ZMod p) := by
  have h := sum_bdry_swapXY (M := ZMod p) d
    (fun u => (u.x : ZMod p) ^ 2 * (u.z : ZMod p))
  simpa [swapXY] using h

/-- Equality `∑ z^2 y = ∑ x^2 y` on `B_d`. -/
lemma sum_bdry_z2y_eq_x2y (d p : ℕ) :
    ∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 * (u.y : ZMod p) =
      ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p) := by
  have h := sum_bdry_swapXZ (M := ZMod p) d
    (fun u => (u.x : ZMod p) ^ 2 * (u.y : ZMod p))
  simpa [fcSwapXZ] using h

/-! ## Arithmetic preliminaries for the prime obstruction -/

/-- `2 * m_d = 3 d^2 + 3 d + 2`. -/
lemma two_mul_m_d (d : ℕ) : 2 * m_d d = 3 * d ^ 2 + 3 * d + 2 := by
  unfold m_d
  have hdvd : 2 ∣ 3 * d ^ 2 + 3 * d + 2 := by
    have h : 2 ∣ d * (d + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self d)
    have hN : 3 * d ^ 2 + 3 * d + 2 = 3 * (d * (d + 1)) + 2 := by ring
    rw [hN]
    exact dvd_add (dvd_mul_of_dvd_right h 3) (by norm_num)
  exact Nat.mul_div_cancel' hdvd

/-- `m_d > 0` for `d ≥ 2`. -/
lemma m_d_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : 0 < m_d d := by
  have hmem : pzero ∈ bdry d := by
    rw [mem_bdry]
    refine ⟨?_, Or.inl rfl⟩
    simp [pzero]
  have hcardpos : 0 < (bdry d).card := Finset.card_pos.mpr ⟨pzero, hmem⟩
  rwa [bdry_card] at hcardpos

/-- A small positive natural number below a prime is nonzero modulo the prime. -/
lemma zmod_natCast_ne_zero {p n : ℕ} (hp : Nat.Prime p) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd hn0 hd
  omega

/-- `12` is nonzero modulo every prime `p ≥ 7`. -/
lemma zmod_twelve_ne_zero {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    (12 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 12 := (ZMod.natCast_eq_zero_iff 12 p).mp h
  have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> norm_num at *

/-! ## Theorem `thm:primeobstruction` -/

/-- **Theorem `thm:primeobstruction`.** Let `d ≥ 2` and suppose that a prime
`p ≥ 7` divides `m_d = (3d^2+3d+2)/2`.  Then `B_d` admits no injective linear
map modulo `m_d`. -/
theorem prime_obstruction (d : ℕ) (hd : 2 ≤ d) (p : ℕ) (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hpd : p ∣ m_d d) : ¬ HasInjBd d := by
  classical
  rintro ⟨a, b, c, hInj⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let m : ℕ := m_d d
  have hmpos : 0 < m := by
    dsimp [m]
    exact m_d_pos_of_two_le hd
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hcard : (bdry d).card = m := by
    dsimp [m]
    exact bdry_card d
  let φm : P3 → ZMod m := fun u => linZMod m a b c u
  let ψ : P3 → ZMod p := fun u => linZMod p a b c u
  have hInj' : Set.InjOn φm (bdry d : Set P3) := hInj
  -- the image of `φm` is all of `ZMod m`
  have hcard_img : ((bdry d).image φm).card = m := by
    rw [Finset.card_image_of_injOn hInj', hcard]
  have hunivcard : Fintype.card (ZMod m) = m := ZMod.card m
  have himage_univ : (bdry d).image φm = Finset.univ :=
    Finset.eq_univ_of_card ((bdry d).image φm) (hcard_img.trans hunivcard.symm)
  -- reduction map `χ : ZMod m → ZMod p`
  let χ : ZMod m →+* ZMod p := ZMod.castHom hpd (ZMod p)
  have hχφ : ∀ u : P3, χ (φm u) = ψ u := by
    intro u
    dsimp [φm, ψ]
    unfold linZMod
    simp only [map_intCast]
  -- scaling symmetry gives the vanishing of the first three power sums
  have hsum_pow_zero : ∀ k : ℕ, 1 ≤ k → k < p - 1 →
      ∑ u ∈ bdry d, (ψ u) ^ k = 0 := by
    intro k hk1 hklt
    have hstep1 : ∑ u ∈ bdry d, (ψ u) ^ k =
        ∑ r ∈ (bdry d).image φm, (χ r) ^ k := by
      calc ∑ u ∈ bdry d, (ψ u) ^ k
          = ∑ u ∈ bdry d, (χ (φm u)) ^ k := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [hχφ u]
        _ = ∑ r ∈ (bdry d).image φm, (χ r) ^ k :=
              (Finset.sum_image (f := fun r : ZMod m => (χ r) ^ k) hInj').symm
    have hstep2 : ∑ u ∈ bdry d, (ψ u) ^ k = ∑ r : ZMod m, (χ r) ^ k := by
      rw [hstep1, himage_univ]
    -- lift a generator of `(ZMod p)ˣ` to a unit of `ZMod m`
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have horder : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg]
      simp [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
    have hneq : (g : ZMod p) ^ k ≠ 1 := by
      intro hpow
      have hpow' : g ^ k = 1 := by
        apply Units.ext
        simpa using hpow
      have hdvd : orderOf g ∣ k := (orderOf_dvd_iff_pow_eq_one).mpr hpow'
      rw [horder] at hdvd
      have hle : p - 1 ≤ k := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective (n := p) (m := m) hpd g
    have hcastU : χ (U : ZMod m) = (g : ZMod p) := by
      have := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hU
      simpa [χ, ZMod.unitsMap_def, ZMod.castHom_apply] using this
    -- reindex the sum by multiplication with the unit `U`
    have hshift : ∑ r : ZMod m, (χ r) ^ k =
        ∑ r : ZMod m, (χ ((U : ZMod m) * r)) ^ k := by
      symm
      refine Fintype.sum_equiv (Units.mulLeft U) _ _ ?_
      intro r
      rfl
    have hscaled : ∑ r : ZMod m, (χ ((U : ZMod m) * r)) ^ k =
        (g : ZMod p) ^ k * ∑ r : ZMod m, (χ r) ^ k := by
      have hterm : ∀ r : ZMod m, (χ ((U : ZMod m) * r)) ^ k =
          (g : ZMod p) ^ k * (χ r) ^ k := by
        intro r
        rw [map_mul, hcastU, mul_pow]
      rw [Finset.sum_congr rfl (fun r hr => hterm r), Finset.mul_sum]
    have hmulzero : ((g : ZMod p) ^ k - 1) * (∑ r : ZMod m, (χ r) ^ k) = 0 := by
      have hEq : ∑ r : ZMod m, (χ r) ^ k =
          (g : ZMod p) ^ k * ∑ r : ZMod m, (χ r) ^ k := by
        exact hshift.trans hscaled
      rw [sub_mul, one_mul, show (g : ZMod p) ^ k * ∑ r : ZMod m, (χ r) ^ k =
          ∑ r : ZMod m, (χ r) ^ k from hEq.symm, sub_self]
    have hcoef : (g : ZMod p) ^ k - 1 ≠ 0 := sub_ne_zero.mpr hneq
    have hS0 : ∑ r : ZMod m, (χ r) ^ k = 0 :=
      (mul_eq_zero.mp hmulzero).resolve_left hcoef
    rw [hstep2, hS0]
  -- coefficients and elementary symmetric functions
  let Acoef : ZMod p := (a : ZMod p)
  let Bcoef : ZMod p := (b : ZMod p)
  let Ccoef : ZMod p := (c : ZMod p)
  let e1 : ZMod p := Acoef + Bcoef + Ccoef
  let e2 : ZMod p := Acoef * Bcoef + Acoef * Ccoef + Bcoef * Ccoef
  let e3 : ZMod p := Acoef * Bcoef * Ccoef
  let M1 : ZMod p := ((zMomentX1 d : ℤ) : ZMod p)
  let M2 : ZMod p := ((zMomentX2 d : ℤ) : ZMod p)
  let M3 : ZMod p := ((zMomentX3 d : ℤ) : ZMod p)
  let Mxy : ZMod p := ((zMomentXY d : ℤ) : ZMod p)
  let M21 : ZMod p := ((zMomentX2Y d : ℤ) : ZMod p)
  let Mxyz : ZMod p := ((zMomentXYZ d : ℤ) : ZMod p)
  -- coordinate moment sums
  have hM1_sum : ∑ u ∈ bdry d, (u.x : ZMod p) = M1 := by
    dsimp [M1]; exact (zMomentX1_cast d p).symm
  have hM2_sum : ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 = M2 := by
    dsimp [M2]; exact (zMomentX2_cast d p).symm
  have hM3_sum : ∑ u ∈ bdry d, (u.x : ZMod p) ^ 3 = M3 := by
    dsimp [M3]; exact (zMomentX3_cast d p).symm
  have hMxy_sum : ∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p) = Mxy := by
    dsimp [Mxy]; exact (zMomentXY_cast d p).symm
  have hM21_sum : ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p) = M21 := by
    dsimp [M21]; exact (zMomentX2Y_cast d p).symm
  have hMxyz_sum : ∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p) * (u.z : ZMod p) = 0 := by
    have h := (zMomentXYZ_cast d p).symm
    rw [zMomentXYZ_zero] at h
    simpa using h
  have hY1 : ∑ u ∈ bdry d, (u.y : ZMod p) = M1 :=
    (sum_bdry_y_eq_x d p).trans hM1_sum
  have hZ1 : ∑ u ∈ bdry d, (u.z : ZMod p) = M1 :=
    (sum_bdry_z_eq_x d p).trans hM1_sum
  have hY2 : ∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 = M2 :=
    (sum_bdry_y_sq_eq_x d p).trans hM2_sum
  have hZ2 : ∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 = M2 :=
    (sum_bdry_z_sq_eq_x d p).trans hM2_sum
  have hY3 : ∑ u ∈ bdry d, (u.y : ZMod p) ^ 3 = M3 :=
    (sum_bdry_y_cube_eq_x d p).trans hM3_sum
  have hZ3 : ∑ u ∈ bdry d, (u.z : ZMod p) ^ 3 = M3 :=
    (sum_bdry_z_cube_eq_x d p).trans hM3_sum
  have hXZ : ∑ u ∈ bdry d, (u.x : ZMod p) * (u.z : ZMod p) = Mxy := by
    have h := sum_bdry_swapYZ (M := ZMod p) d
      (fun u => (u.x : ZMod p) * (u.y : ZMod p))
    have h' : ∑ u ∈ bdry d, (u.x : ZMod p) * (u.z : ZMod p) =
        ∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p) := by
      simpa [fcSwapYZ] using h
    exact h'.trans hMxy_sum
  have hYZ : ∑ u ∈ bdry d, (u.y : ZMod p) * (u.z : ZMod p) = Mxy := by
    have h := sum_bdry_swapXY (M := ZMod p) d
      (fun u => (u.x : ZMod p) * (u.z : ZMod p))
    have h' : ∑ u ∈ bdry d, (u.y : ZMod p) * (u.z : ZMod p) =
        ∑ u ∈ bdry d, (u.x : ZMod p) * (u.z : ZMod p) := by
      simpa [swapXY] using h
    exact h'.trans hXZ
  -- the six mixed third moments all equal `M21`
  have hXY2 : ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p) = M21 := hM21_sum
  have hX2Z : ∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.z : ZMod p) = M21 := by
    rw [sum_bdry_x2z_eq_x2y, hXY2]
  have hY2X : ∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 * (u.x : ZMod p) = M21 := by
    rw [sum_bdry_y2x_eq_x2y, hXY2]
  have hY2Z : ∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 * (u.z : ZMod p) = M21 := by
    rw [sum_bdry_y2z_eq_x2z, hX2Z]
  have hZ2X : ∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 * (u.x : ZMod p) = M21 := by
    rw [sum_bdry_z2x_eq_x2z, hX2Z]
  have hZ2Y : ∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 * (u.y : ZMod p) = M21 := by
    rw [sum_bdry_z2y_eq_x2y, hXY2]
  -- first moment equation
  have hlin : ∑ u ∈ bdry d, ψ u = M1 * e1 := by
    calc ∑ u ∈ bdry d, ψ u
        = ∑ u ∈ bdry d, (Acoef * (u.x : ZMod p) + Bcoef * (u.y : ZMod p) +
            Ccoef * (u.z : ZMod p)) := by
            apply Finset.sum_congr rfl
            intro u hu
            dsimp [ψ]
            rw [linZMod_eq]
        _ = Acoef * (∑ u ∈ bdry d, (u.x : ZMod p)) +
            Bcoef * (∑ u ∈ bdry d, (u.y : ZMod p)) +
            Ccoef * (∑ u ∈ bdry d, (u.z : ZMod p)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = M1 * e1 := by
            rw [hM1_sum, hY1, hZ1]
            dsimp [e1]
            ring
  -- second moment equation
  have hquad_sum : ∑ u ∈ bdry d, ψ u ^ 2 =
      M2 * e1 ^ 2 + (C2 d : ZMod p) * e2 := by
    have hpoint : ∀ u : P3, ψ u ^ 2 =
        Acoef ^ 2 * (u.x : ZMod p) ^ 2 + Bcoef ^ 2 * (u.y : ZMod p) ^ 2 +
          Ccoef ^ 2 * (u.z : ZMod p) ^ 2 +
          (2 * Acoef * Bcoef) * ((u.x : ZMod p) * (u.y : ZMod p)) +
          (2 * Acoef * Ccoef) * ((u.x : ZMod p) * (u.z : ZMod p)) +
          (2 * Bcoef * Ccoef) * ((u.y : ZMod p) * (u.z : ZMod p)) := by
      intro u
      dsimp [ψ]
      rw [linZMod_eq]
      ring
    have hexp : ∑ u ∈ bdry d, ψ u ^ 2 =
        Acoef ^ 2 * (∑ u ∈ bdry d, (u.x : ZMod p) ^ 2) +
        Bcoef ^ 2 * (∑ u ∈ bdry d, (u.y : ZMod p) ^ 2) +
        Ccoef ^ 2 * (∑ u ∈ bdry d, (u.z : ZMod p) ^ 2) +
        (2 * Acoef * Bcoef) * (∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p)) +
        (2 * Acoef * Ccoef) * (∑ u ∈ bdry d, (u.x : ZMod p) * (u.z : ZMod p)) +
        (2 * Bcoef * Ccoef) * (∑ u ∈ bdry d, (u.y : ZMod p) * (u.z : ZMod p)) := by
      rw [Finset.sum_congr rfl (fun u hu => hpoint u)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hC2cast : (C2 d : ZMod p) = 2 * (Mxy - M2) := by
      unfold C2
      push_cast
      dsimp [Mxy, M2]
    rw [hexp, hM2_sum, hY2, hZ2, hMxy_sum, hXZ, hYZ, hC2cast]
    dsimp [e1, e2]
    ring
  -- third moment equation
  have hcube_sum : ∑ u ∈ bdry d, ψ u ^ 3 =
      M3 * e1 ^ 3 + (C3 d : ZMod p) * (e1 * e2) + (C4 d : ZMod p) * e3 := by
    have hpoint : ∀ u : P3, ψ u ^ 3 =
        Acoef ^ 3 * (u.x : ZMod p) ^ 3 + Bcoef ^ 3 * (u.y : ZMod p) ^ 3 +
          Ccoef ^ 3 * (u.z : ZMod p) ^ 3 +
          (3 * Acoef ^ 2 * Bcoef) * ((u.x : ZMod p) ^ 2 * (u.y : ZMod p)) +
          (3 * Acoef ^ 2 * Ccoef) * ((u.x : ZMod p) ^ 2 * (u.z : ZMod p)) +
          (3 * Bcoef ^ 2 * Acoef) * ((u.y : ZMod p) ^ 2 * (u.x : ZMod p)) +
          (3 * Bcoef ^ 2 * Ccoef) * ((u.y : ZMod p) ^ 2 * (u.z : ZMod p)) +
          (3 * Ccoef ^ 2 * Acoef) * ((u.z : ZMod p) ^ 2 * (u.x : ZMod p)) +
          (3 * Ccoef ^ 2 * Bcoef) * ((u.z : ZMod p) ^ 2 * (u.y : ZMod p)) +
          (6 * Acoef * Bcoef * Ccoef) *
            ((u.x : ZMod p) * (u.y : ZMod p) * (u.z : ZMod p)) := by
      intro u
      dsimp [ψ]
      rw [linZMod_eq]
      ring
    have hexp : ∑ u ∈ bdry d, ψ u ^ 3 =
        Acoef ^ 3 * (∑ u ∈ bdry d, (u.x : ZMod p) ^ 3) +
        Bcoef ^ 3 * (∑ u ∈ bdry d, (u.y : ZMod p) ^ 3) +
        Ccoef ^ 3 * (∑ u ∈ bdry d, (u.z : ZMod p) ^ 3) +
        (3 * Acoef ^ 2 * Bcoef) * (∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.y : ZMod p)) +
        (3 * Acoef ^ 2 * Ccoef) * (∑ u ∈ bdry d, (u.x : ZMod p) ^ 2 * (u.z : ZMod p)) +
        (3 * Bcoef ^ 2 * Acoef) * (∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 * (u.x : ZMod p)) +
        (3 * Bcoef ^ 2 * Ccoef) * (∑ u ∈ bdry d, (u.y : ZMod p) ^ 2 * (u.z : ZMod p)) +
        (3 * Ccoef ^ 2 * Acoef) * (∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 * (u.x : ZMod p)) +
        (3 * Ccoef ^ 2 * Bcoef) * (∑ u ∈ bdry d, (u.z : ZMod p) ^ 2 * (u.y : ZMod p)) +
        (6 * Acoef * Bcoef * Ccoef) *
          (∑ u ∈ bdry d, (u.x : ZMod p) * (u.y : ZMod p) * (u.z : ZMod p)) := by
      rw [Finset.sum_congr rfl (fun u hu => hpoint u)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hC3cast : (C3 d : ZMod p) = 3 * (M21 - M3) := by
      unfold C3
      push_cast
      dsimp [M21, M3]
    have hC4cast : (C4 d : ZMod p) = 3 * (M3 - 3 * M21) := by
      unfold C4
      push_cast
      dsimp [M21, M3]
    rw [hexp, hM3_sum, hY3, hZ3, hXY2, hX2Z, hY2X, hY2Z, hZ2X, hZ2Y,
      hMxyz_sum, hC3cast, hC4cast]
    dsimp [e1, e2, e3]
    ring
  -- triangular system coefficients are nonzero modulo `p`
  let D : ZMod p := (d : ZMod p)
  have hm0 : ((m_d d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (m_d d) p).mpr hpd
  have hP : (3 * D ^ 2 + 3 * D + 2 : ZMod p) = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (two_mul_m_d d)
    push_cast at h
    have h2 : (2 : ZMod p) * (m_d d : ZMod p) = 3 * (d : ZMod p) ^ 2 + 3 * (d : ZMod p) + 2 := by
      simpa using h
    rw [hm0, mul_zero] at h2
    simpa [D] using h2.symm
  have h2lt : 2 < p := lt_of_lt_of_le (by norm_num : 2 < 7) hp7
  have h4lt : 4 < p := lt_of_lt_of_le (by norm_num : 4 < 7) hp7
  have h5lt : 5 < p := lt_of_lt_of_le (by norm_num : 5 < 7) hp7
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero hp (by norm_num) h2lt
  have h4ne : (4 : ZMod p) ≠ 0 := zmod_natCast_ne_zero hp (by norm_num) h4lt
  have h5ne : (5 : ZMod p) ≠ 0 := zmod_natCast_ne_zero hp (by norm_num) h5lt
  have h12ne : (12 : ZMod p) ≠ 0 := zmod_twelve_ne_zero hp hp7
  have hDne : D ≠ 0 := by
    intro hD0
    have hcalc : (3 * D ^ 2 + 3 * D + 2 : ZMod p) = 2 := by rw [hD0]; ring
    rw [hP] at hcalc
    exact h2ne hcalc.symm
  have hD1ne : D + 1 ≠ 0 := by
    intro hD1
    have hD' : D = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact hD1
    have hcalc : (3 * D ^ 2 + 3 * D + 2 : ZMod p) = 2 := by rw [hD']; ring
    rw [hP] at hcalc
    exact h2ne hcalc.symm
  have h2D1ne : 2 * D + 1 ≠ 0 := by
    intro h2D1
    have hid : 4 * (3 * D ^ 2 + 3 * D + 2) - 3 * (2 * D + 1) ^ 2 = 5 := by ring
    rw [hP, h2D1] at hid
    have hfive : (5 : ZMod p) = 0 := by
      have := hid
      norm_num at this
      exact this.symm
    exact h5ne hfive
  have hQ1ne : D ^ 2 + D + 1 ≠ 0 := by
    intro hQ1
    have hid : (3 * D ^ 2 + 3 * D + 2) - 3 * (D ^ 2 + D + 1) = (-1 : ZMod p) := by ring
    rw [hP, hQ1] at hid
    have hneg : (-1 : ZMod p) = 0 := by
      simpa using hid.symm
    exact (neg_ne_zero.mpr one_ne_zero) hneg
  have hQ2ne : D ^ 2 + D + 2 ≠ 0 := by
    intro hQ2
    have hid : (3 * D ^ 2 + 3 * D + 2) - 3 * (D ^ 2 + D + 2) = (-4 : ZMod p) := by ring
    rw [hP, hQ2] at hid
    have hneg : (-4 : ZMod p) = 0 := by
      simpa using hid.symm
    have hneg4 : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4ne
    exact hneg4 hneg
  have hQ3ne : 3 * D ^ 2 + 3 * D + 14 ≠ 0 := by
    intro hQ3
    have hid : (3 * D ^ 2 + 3 * D + 14) - (3 * D ^ 2 + 3 * D + 2) = (12 : ZMod p) := by ring
    rw [hP, hQ3] at hid
    have htwelve : (12 : ZMod p) = 0 := by
      have := hid
      norm_num at this
      exact this.symm
    exact h12ne htwelve
  -- nonvanishing of the moment coefficients
  have hM1_ne : M1 ≠ 0 := by
    intro h0
    have hcast : (6 : ZMod p) * M1 = D * (D + 1) * (2 * D + 1) := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) (zMomentX1_six d)
      push_cast at h
      dsimp [M1]
      simpa [D] using h
    rw [h0, mul_zero] at hcast
    have hprod : D * (D + 1) * (2 * D + 1) = 0 := hcast.symm
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hDne h1
      · exact hD1ne h2
    · exact h2D1ne h3
  have hM2_ne : M2 ≠ 0 := by
    intro h0
    have hcast : (6 : ZMod p) * M2 = D * (D + 1) * (D ^ 2 + D + 1) := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) (zMomentX2_six d)
      push_cast at h
      dsimp [M2]
      simpa [D] using h
    rw [h0, mul_zero] at hcast
    have hprod : D * (D + 1) * (D ^ 2 + D + 1) = 0 := hcast.symm
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hDne h1
      · exact hD1ne h2
    · exact hQ1ne h3
  have hC2_ne : (C2 d : ZMod p) ≠ 0 := by
    intro h0
    have hcast : (4 : ZMod p) * (C2 d : ZMod p) =
        -(D * (D + 1) * (D ^ 2 + D + 2)) := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) (C2_four d)
      push_cast at h
      simpa [D] using h
    rw [h0, mul_zero] at hcast
    have hprod : D * (D + 1) * (D ^ 2 + D + 2) = 0 := neg_eq_zero.mp hcast.symm
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hDne h1
      · exact hD1ne h2
    · exact hQ2ne h3
  have hC4_ne : (C4 d : ZMod p) ≠ 0 := by
    intro h0
    have hcast : (40 : ZMod p) * (C4 d : ZMod p) =
        D * (D + 1) * (2 * D + 1) * (3 * D ^ 2 + 3 * D + 14) := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) (C4_forty d)
      push_cast at h
      simpa [D] using h
    rw [h0, mul_zero] at hcast
    have hprod : D * (D + 1) * (2 * D + 1) * (3 * D ^ 2 + 3 * D + 14) = 0 := hcast.symm
    rcases mul_eq_zero.mp hprod with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hDne h1
        · exact hD1ne h2
      · exact h2D1ne h3
    · exact hQ3ne h4
  -- triangular elimination
  have he1 : e1 = 0 := by
    have h0 := hsum_pow_zero 1 (by norm_num) (by omega)
    have h1 : M1 * e1 = 0 := by
      rw [← hlin]
      simpa using h0
    exact (mul_eq_zero.mp h1).resolve_left hM1_ne
  have he2 : e2 = 0 := by
    have h0 := hsum_pow_zero 2 (by norm_num) (by omega)
    have h2 : M2 * e1 ^ 2 + (C2 d : ZMod p) * e2 = 0 := by
      rw [← hquad_sum]
      simpa using h0
    rw [he1] at h2
    simp at h2
    exact h2.resolve_left hC2_ne
  have he3 : e3 = 0 := by
    have h0 := hsum_pow_zero 3 (by norm_num) (by omega)
    have h3 : M3 * e1 ^ 3 + (C3 d : ZMod p) * (e1 * e2) + (C4 d : ZMod p) * e3 = 0 := by
      rw [← hcube_sum]
      simpa using h0
    rw [he1, he2] at h3
    simp at h3
    exact h3.resolve_left hC4_ne
  -- the three coefficients vanish modulo `p`
  have hAcube : Acoef ^ 3 = 0 := by
    have hroot : Acoef ^ 3 - e1 * Acoef ^ 2 + e2 * Acoef - e3 = 0 := by
      dsimp [e1, e2, e3]
      ring
    rw [he1, he2, he3] at hroot
    simpa using hroot
  have hA0 : Acoef = 0 := eq_zero_of_pow_eq_zero hAcube
  have hBcube : Bcoef ^ 3 = 0 := by
    have hroot : Bcoef ^ 3 - e1 * Bcoef ^ 2 + e2 * Bcoef - e3 = 0 := by
      dsimp [e1, e2, e3]
      ring
    rw [he1, he2, he3] at hroot
    simpa using hroot
  have hB0 : Bcoef = 0 := eq_zero_of_pow_eq_zero hBcube
  have hCcube : Ccoef ^ 3 = 0 := by
    have hroot : Ccoef ^ 3 - e1 * Ccoef ^ 2 + e2 * Ccoef - e3 = 0 := by
      dsimp [e1, e2, e3]
      ring
    rw [he1, he2, he3] at hroot
    simpa using hroot
  have hC0 : Ccoef = 0 := eq_zero_of_pow_eq_zero hCcube
  -- surjectivity gives a point with value `1`, but all values are `0 mod p`
  have h1mem : (1 : ZMod m) ∈ (bdry d).image φm := by
    rw [himage_univ]
    simp
  obtain ⟨u, hu, hφu⟩ := Finset.mem_image.mp h1mem
  have hψ0 : ψ u = 0 := by
    dsimp [ψ]
    rw [linZMod_eq]
    dsimp [Acoef, Bcoef, Ccoef] at hA0 hB0 hC0
    rw [hA0, hB0, hC0]
    ring
  have hψ1 : ψ u = 1 := by
    rw [← hχφ u, hφu]
    exact map_one χ
  have hone : (1 : ZMod p) = 0 := by
    rw [← hψ1, hψ0]
  exact one_ne_zero hone

end

end NumericalSemigroup.Paper33

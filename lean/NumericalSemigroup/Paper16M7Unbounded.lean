import NumericalSemigroup.Paper16M7MobiusSequence

/-!
# Unboundedness of the Paper 16 coefficient sequence

Bounded integer coefficients would give a repeating order-three state, hence
an eventually periodic series.  The rational generating identity rules this
out: after truncating a polynomial numerator, evaluation at a real root of
`1-X+X^3` below `-1` would give a nontrivial factorization of zero.
-/

namespace Paper16

open PowerSeries

@[simp] theorem state_fst (n : ℕ) : (mobiusState n).1 = a n := rfl
@[simp] theorem state_snd_fst (n : ℕ) : (mobiusState n).2.1 = a (n + 1) := rfl
@[simp] theorem state_snd_snd (n : ℕ) : (mobiusState n).2.2 = a (n + 2) := rfl

/-- A bounded integer recurrence has an eventually periodic tail. -/
theorem eventually_periodic_of_bounded {B : ℤ} (hB : ∀ n, |a n| ≤ B) :
    ∃ i k : ℕ, 0 < k ∧ ∀ n ≥ i, a (n + k) = a n := by
  let T : Set (ℤ × ℤ × ℤ) :=
    {s | |s.1| ≤ B ∧ |s.2.1| ≤ B ∧ |s.2.2| ≤ B}
  have hT : T.Finite := by
    apply ((Set.finite_Icc (-B) B).prod
      ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))).subset
    rintro ⟨u, v, w⟩ ⟨hu, hv, hw⟩
    exact ⟨abs_le.1 hu, abs_le.1 hv, abs_le.1 hw⟩
  let f : ℕ → T := fun n => ⟨mobiusState n, by
    change |(mobiusState n).1| ≤ B ∧ |(mobiusState n).2.1| ≤ B ∧
      |(mobiusState n).2.2| ≤ B
    simp only [state_fst, state_snd_fst, state_snd_snd]
    exact ⟨hB n, hB (n + 1), hB (n + 2)⟩⟩
  letI := hT.fintype
  obtain ⟨i, j, hij, hrepeat⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hstate : mobiusState i = mobiusState j := congrArg Subtype.val hrepeat
  have hijk : i < j ∨ j < i := lt_or_gt_of_ne hij
  rcases hijk with hij | hji
  · let k := j - i
    have hk : 0 < k := by omega
    have hstate' : mobiusState (i + k) = mobiusState i := by
      dsimp [k]
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)]
      exact hstate.symm
    refine ⟨i, k, hk, ?_⟩
    have hiter : ∀ t : ℕ, mobiusState (i + k + t) = mobiusState (i + t) := by
      intro t
      induction t with
      | zero => simpa using hstate'
      | succ t ih =>
        have h1 : i + k + (t + 1) = (i + k + t) + 1 := by omega
        have h2 : i + (t + 1) = (i + t) + 1 := by omega
        rw [h1, h2]
        change mobiusStep (mobiusState (i + k + t)) = mobiusStep (mobiusState (i + t))
        rw [ih]
    intro n hn
    have ht := congrArg (fun s : ℤ × ℤ × ℤ => s.1) (hiter (n - i))
    change a (i + k + (n - i)) = a (i + (n - i)) at ht
    have hidx1 : i + k + (n - i) = n + k := by omega
    have hidx2 : i + (n - i) = n := by omega
    rw [hidx1, hidx2] at ht
    exact ht
  · let k := i - j
    have hk : 0 < k := by omega
    have hstate' : mobiusState (j + k) = mobiusState j := by
      dsimp [k]
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hji)]
      exact hstate
    refine ⟨j, k, hk, ?_⟩
    have hiter : ∀ t : ℕ, mobiusState (j + k + t) = mobiusState (j + t) := by
      intro t
      induction t with
      | zero => simpa using hstate'
      | succ t ih =>
        have h1 : j + k + (t + 1) = (j + k + t) + 1 := by omega
        have h2 : j + (t + 1) = (j + t) + 1 := by omega
        rw [h1, h2]
        change mobiusStep (mobiusState (j + k + t)) = mobiusStep (mobiusState (j + t))
        rw [ih]
    intro n hn
    have ht := congrArg (fun s : ℤ × ℤ × ℤ => s.1) (hiter (n - j))
    change a (j + k + (n - j)) = a (j + (n - j)) at ht
    have hidx1 : j + k + (n - j) = n + k := by omega
    have hidx2 : j + (n - j) = n := by omega
    rw [hidx1, hidx2] at ht
    exact ht

/-- A real root of the denominator with absolute value greater than one. -/
theorem exists_denominator_root_lt_neg_one :
    ∃ z : ℝ, z < -1 ∧ 1 - z + z ^ 3 = 0 := by
  let p : Polynomial ℝ := 1 - Polynomial.X + Polynomial.X ^ 3
  have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (-2)) (p.eval (-1)) := by
    norm_num [p]
  have him := intermediate_value_Icc (show (-2 : ℝ) ≤ -1 by norm_num)
    p.continuous.continuousOn hmem
  rcases him with ⟨z, hzI, hz⟩
  have hne : z ≠ -1 := by
    intro h
    subst z
    norm_num [p] at hz
  refine ⟨z, lt_of_le_of_ne hzI.2 hne, ?_⟩
  simpa [p] using hz

/-- The generating identity excludes every eventually periodic tail. -/
theorem not_eventually_periodic :
    ¬∃ i k : ℕ, 0 < k ∧ ∀ n ≥ i, a (n + k) = a n := by
  rintro ⟨i, k, hk, hper⟩
  let Bser : PowerSeries ℤ := (1 - X ^ k) * A
  have hzero : ∀ n ≥ i + k, coeff n Bser = 0 := by
    intro n hn
    have hkn : k ≤ n := by omega
    have hp := hper (n - k) (by omega)
    have hnk : n - k + k = n := by omega
    rw [hnk] at hp
    have hform : Bser = A - A * X ^ k := by dsimp [Bser]; ring
    rw [hform, map_sub, coeff_mul_X_pow', if_pos hkn]
    simp only [A, coeff_mk]
    omega
  let R : Polynomial ℤ := PowerSeries.trunc (i + k) Bser
  have hR : Bser = (R : PowerSeries ℤ) := by
    ext n
    simp only [R, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · exact hzero n (by omega)
  have hpoly : (1 - Polynomial.X + Polynomial.X ^ 3) * R =
      (1 - Polynomial.X) * (1 - Polynomial.X ^ k) := by
    apply Polynomial.coe_inj.1
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_pow]
    rw [← hR]
    dsimp [Bser]
    calc
      (1 - X + X ^ 3) * ((1 - X ^ k) * A) =
          (1 - X ^ k) * ((1 - X + X ^ 3) * A) := by ring
      _ = (1 - X ^ k) * (1 - X) := by rw [generating_mobius]
      _ = (1 - X) * (1 - X ^ k) := by ring
  obtain ⟨z, hzlt, hz⟩ := exists_denominator_root_lt_neg_one
  have hev := congrArg (fun p : Polynomial ℤ =>
    Polynomial.eval₂ (Int.castRingHom ℝ) z p) hpoly
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_pow, Int.cast_one] at hev
  rw [hz] at hev
  simp only [zero_mul] at hev
  have hfac : (1 - z) * (1 - z ^ k) = 0 := by
    linarith
  have hz1 : 1 - z ≠ 0 := by linarith
  have hzk : z ^ k = 1 := by
    have hz' := (mul_eq_zero.1 hfac).resolve_left hz1
    linarith
  have habs : |z| = 1 := (abs_pow_eq_one z hk.ne').1 (by rw [hzk, abs_one])
  rw [abs_of_neg (by linarith : z < 0)] at habs
  linarith

/-- The coefficients are unbounded in absolute value. -/
theorem unbounded_abs (B : ℤ) : ∃ n, B < |a n| := by
  by_contra h
  push_neg at h
  exact not_eventually_periodic (eventually_periodic_of_bounded h)

/-- An upper bound forces a lower bound on every term after the initial triple. -/
theorem neg_le_three_mul_of_forall_le {B : ℤ} (h : ∀ n, a n ≤ B)
    {n : ℕ} (hn : 3 ≤ n) : -a n ≤ 3 * B := by
  have hrn := a_sub hn
  have hrn1 := a_add_three (n - 1)
  have hrn2 := a_add_three (n - 2)
  have hrn3 := a_add_three n
  rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega] at hrn1
  rw [show n - 2 + 3 = n + 1 by omega, show n - 2 + 2 = n by omega] at hrn2
  have h3 := h (n - 3)
  have h2 := h (n - 2)
  have hf3 := h (n + 3)
  omega

/-- A lower bound forces an upper bound on every term after the initial triple. -/
theorem le_neg_three_mul_of_forall_ge {B : ℤ} (h : ∀ n, B ≤ a n)
    {n : ℕ} (hn : 3 ≤ n) : a n ≤ -3 * B := by
  have hrn := a_sub hn
  have hrn1 := a_add_three (n - 1)
  have hrn2 := a_add_three (n - 2)
  have hrn3 := a_add_three n
  rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega] at hrn1
  rw [show n - 2 + 3 = n + 1 by omega, show n - 2 + 2 = n by omega] at hrn2
  have h3 := h (n - 3)
  have h2 := h (n - 2)
  have hf3 := h (n + 3)
  omega

/-- A one-sided upper bound would bound the whole sequence in absolute value. -/
theorem abs_bounded_of_forall_le {B : ℤ} (h : ∀ n, a n ≤ B) :
    ∃ C : ℤ, ∀ n, |a n| ≤ C := by
  have hB : 1 ≤ B := by
    have h0 := h 0
    rw [a_zero] at h0
    exact h0
  refine ⟨3 * B + 1, ?_⟩
  intro n
  by_cases hn : 3 ≤ n
  · have hl := neg_le_three_mul_of_forall_le h hn
    have hnB := h n
    rw [abs_le]
    constructor <;> omega
  · have hlt : n < 3 := by omega
    interval_cases n <;> simp <;> omega

/-- A one-sided lower bound would also bound the whole sequence in absolute value. -/
theorem abs_bounded_of_forall_ge {B : ℤ} (h : ∀ n, B ≤ a n) :
    ∃ C : ℤ, ∀ n, |a n| ≤ C := by
  refine ⟨3 * |B| + 1, ?_⟩
  have hle : B ≤ |B| := le_abs_self B
  have hneg : -B ≤ |B| := neg_le_abs B
  intro n
  by_cases hn : 3 ≤ n
  · have hu := le_neg_three_mul_of_forall_ge h hn
    have hnB := h n
    rw [abs_le]
    constructor <;> omega
  · have hlt : n < 3 := by omega
    have hnonneg : 0 ≤ |B| := abs_nonneg B
    interval_cases n <;> simp <;> omega

/-- The sequence is unbounded above. -/
theorem unbounded_above (B : ℤ) : ∃ n, B < a n := by
  by_contra h
  push_neg at h
  obtain ⟨C, hC⟩ := abs_bounded_of_forall_le h
  obtain ⟨n, hn⟩ := unbounded_abs C
  exact ((not_lt_of_ge (hC n)) hn)

/-- The sequence is unbounded below. -/
theorem unbounded_below (B : ℤ) : ∃ n, a n < B := by
  by_contra h
  push_neg at h
  obtain ⟨C, hC⟩ := abs_bounded_of_forall_ge h
  obtain ⟨n, hn⟩ := unbounded_abs C
  exact ((not_lt_of_ge (hC n)) hn)

/-- The sequence in `thm:unboundedmu` is unbounded in both signs. -/
theorem unbounded_both_signs :
    (∀ B : ℤ, ∃ n, B < a n) ∧ (∀ B : ℤ, ∃ n, a n < B) :=
  ⟨unbounded_above, unbounded_below⟩

end Paper16

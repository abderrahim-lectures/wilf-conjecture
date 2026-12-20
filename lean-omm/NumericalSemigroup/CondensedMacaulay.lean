import Mathlib

/-!
# General infrastructure for Eliahou's condensed Macaulay theorem

`CondensedMacaulay h` is the exact lower/upper conclusion of Eliahou 2018,
Theorem 5.10, for an arbitrary real-valued sequence `h`. The existence of the
real binomial parameter is kept separate in `BinomialNormalForms h`: it is the
content of Eliahou's Lemma 5.6, not of Macaulay's theorem. Neither is asserted
as an axiom. We derive the two consequences used by the q=4 proof, including
the corrected coefficient `h 1 + 1` in degree four.
-/

namespace GeneralQ4Infrastructure

open scoped BigOperators

/-- The generalized real binomial coefficient `x.choose r`. -/
noncomputable def realChoose (x : ℝ) (r : ℕ) : ℝ :=
  (∏ i ∈ Finset.range r, (x - (i : ℝ))) / (Nat.factorial r : ℝ)

@[simp] lemma realChoose_zero (x : ℝ) : realChoose x 0 = 1 := by
  simp [realChoose]

@[simp] lemma realChoose_one (x : ℝ) : realChoose x 1 = x := by
  simp [realChoose]

lemma realChoose_two (x : ℝ) : realChoose x 2 = x * (x - 1) / 2 := by
  norm_num [realChoose, Finset.prod_range_succ]

lemma realChoose_three (x : ℝ) :
    realChoose x 3 = x * (x - 1) * (x - 2) / 6 := by
  norm_num [realChoose, Finset.prod_range_succ]

lemma realChoose_four (x : ℝ) :
    realChoose x 4 = x * (x - 1) * (x - 2) * (x - 3) / 24 := by
  norm_num [realChoose, Finset.prod_range_succ]

/-- Cast of the natural third binomial coefficient, valid in the domain used
by the concentrated proof. -/
lemma natCast_choose_three (k : ℕ) (hk : 3 ≤ k) :
    ((k.choose 3 : ℕ) : ℝ) = realChoose (k : ℝ) 3 := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose k 3
  norm_num [Nat.descFactorial, Nat.factorial] at hd
  have hd' : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd.symm
  have hc := congrArg (fun n : ℕ => (n : ℝ)) hd'
  push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at hc
  rw [realChoose_three]
  nlinarith

/-- Exact conclusion interface for Theorem 5.10 of Eliahou (2018).
No algebra or grading is hidden here: an instance must be proved from a
standard graded algebra, or supplied as an explicit hypothesis. -/
structure CondensedMacaulay (h : ℕ → ℝ) : Prop where
  lower : ∀ {r : ℕ}, 1 ≤ r → ∀ {x : ℝ},
    ((r - 1 : ℕ) : ℝ) ≤ x → h r = realChoose x r →
      realChoose (x - 1) (r - 1) ≤ h (r - 1)
  upper : ∀ {r : ℕ}, 1 ≤ r → ∀ {x : ℝ},
    ((r - 1 : ℕ) : ℝ) ≤ x → h r = realChoose x r →
      h (r + 1) ≤ realChoose (x + 1) (r + 1)

/-- Real-binomial normal forms supplied by Eliahou's Lemma 5.6.
At zero the witness is `x = r - 1`. -/
structure BinomialNormalForms (h : ℕ → ℝ) : Prop where
  exists_form : ∀ {r : ℕ}, 1 ≤ r → 0 ≤ h r →
    ∃ x : ℝ, ((r - 1 : ℕ) : ℝ) ≤ x ∧ h r = realChoose x r

lemma realChoose_two_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ realChoose x 2 := by
  rw [realChoose_two]
  positivity

lemma realChoose_three_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ realChoose x 3 := by
  rw [realChoose_three]
  have h1 : 0 ≤ x - 1 := by linarith
  have h2 : 0 ≤ x - 2 := by linarith
  positivity

lemma realChoose_two_strictMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    realChoose x 2 < realChoose y 2 := by
  have hy : (1 : ℝ) ≤ y := by linarith
  have hfac : 0 < x + y - 1 := by linarith
  have hmul : 0 < (y - x) * (x + y - 1) :=
    mul_pos (sub_pos.mpr hxy) hfac
  rw [realChoose_two, realChoose_two]
  nlinarith

lemma realChoose_two_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    realChoose x 2 ≤ realChoose y 2 := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (realChoose_two_strictMono hx hxy).le

lemma realChoose_three_strictMono {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    realChoose x 3 < realChoose y 3 := by
  have hy : (2 : ℝ) ≤ y := by linarith
  have hab : 0 ≤ (x - 2) * (y - 2) := mul_nonneg (by linarith) (by linarith)
  have hfac : 0 < x ^ 2 + x * y + y ^ 2 - 3 * x - 3 * y + 2 := by
    nlinarith [sq_nonneg (x - 2), sq_nonneg (y - 2)]
  have hmul : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2 - 3 * x - 3 * y + 2) :=
    mul_pos (sub_pos.mpr hxy) hfac
  rw [realChoose_three, realChoose_three]
  nlinarith

lemma realChoose_three_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    realChoose x 3 ≤ realChoose y 3 := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (realChoose_three_strictMono hx hxy).le

/-- The degree-two upper bound following from Theorem 5.10 at `r = 1`. -/
theorem degree_two_upper {h : ℕ → ℝ} (M : CondensedMacaulay h)
    (hh1 : 0 ≤ h 1) : h 2 ≤ realChoose (h 1 + 1) 2 := by
  have hh : h 1 = realChoose (h 1) 1 := by simp
  have hu := M.upper (r := 1) (x := h 1) (by decide) (by simpa) hh
  norm_num at hu ⊢
  exact hu

/-- Lower bounds obtained from `h 3 = choose y 3`. -/
theorem degree_three_lower_chain {h : ℕ → ℝ}
    (M : CondensedMacaulay h) (N : BinomialNormalForms h)
    (hnonneg : ∀ r, 0 ≤ h r) {y : ℝ} (hy : 2 ≤ y)
    (hh3 : h 3 = realChoose y 3) :
    realChoose (y - 1) 2 ≤ h 2 ∧ y - 2 ≤ h 1 := by
  have h2lower : realChoose (y - 1) 2 ≤ h 2 := by
    have hl := M.lower (r := 3) (x := y) (by decide) (by norm_num; exact hy) hh3
    norm_num [realChoose_two] at hl ⊢
    exact hl
  obtain ⟨z, hz, hh2⟩ := N.exists_form (r := 2) (by decide) (hnonneg 2)
  norm_num at hz
  have hzy : y - 1 ≤ z := by
    by_contra hn
    have hlt : z < y - 1 := lt_of_not_ge hn
    have hmono : realChoose z 2 < realChoose (y - 1) 2 :=
      realChoose_two_strictMono hz hlt
    rw [← hh2] at hmono
    linarith
  have h1z : z - 1 ≤ h 1 := by
    have hl := M.lower (r := 2) (x := z) (by decide) (by norm_num; exact hz) hh2
    norm_num [realChoose_one] at hl
    linarith
  exact ⟨h2lower, by linarith⟩

/-- Consequence (1.1), for a general condensed Macaulay sequence. -/
theorem three_mul_le {h : ℕ → ℝ}
    (M : CondensedMacaulay h) (N : BinomialNormalForms h)
    (hnonneg : ∀ r, 0 ≤ h r) {y : ℝ} (hy : 2 ≤ y)
    (hh3 : h 3 = realChoose y 3) :
    3 * h 3 ≤ (h 1 + 2) * h 2 := by
  obtain ⟨h2lower, h1lower⟩ :=
    degree_three_lower_chain M N hnonneg hy hh3
  have hb : 0 ≤ realChoose (y - 1) 2 := realChoose_two_nonneg (by linarith)
  have hid : 3 * realChoose y 3 = y * realChoose (y - 1) 2 := by
    rw [realChoose_three, realChoose_two]
    ring
  rw [hh3, hid]
  calc
    y * realChoose (y - 1) 2
        ≤ (h 1 + 2) * realChoose (y - 1) 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hb
    _ ≤ (h 1 + 2) * h 2 :=
      mul_le_mul_of_nonneg_left h2lower (by linarith [hnonneg 1])

/-- The real polynomial `3k(k-1) + choose k 3` used in the concentrated case. -/
noncomputable def wilfR (k : ℝ) : ℝ := 3 * k * (k - 1) + realChoose k 3

/-- The concentrated paper's `lemma_two`, derived from the same general
Macaulay interface. Its only numerical hypothesis on `h` is `h₁ = k - 1`. -/
theorem four_degree_three_le_wilfR {h : ℕ → ℝ}
    (M : CondensedMacaulay h) (N : BinomialNormalForms h)
    (hnonneg : ∀ r, 0 ≤ h r) {k : ℝ} (hk : 4 ≤ k)
    (hh1 : h 1 = k - 1) :
    4 * h 3 ≤ wilfR k + (k - 4) * h 2 := by
  obtain ⟨y, hy, hh3⟩ := N.exists_form (r := 3) (by decide) (hnonneg 3)
  norm_num at hy
  obtain ⟨h2lower, h1lower⟩ :=
    degree_three_lower_chain M N hnonneg hy hh3
  rw [hh1] at h1lower
  have hyk : y ≤ k + 1 := by linarith
  have hB : 0 ≤ realChoose (y - 1) 2 := realChoose_two_nonneg (by linarith)
  have hBupper : realChoose (y - 1) 2 ≤ realChoose k 2 :=
    realChoose_two_mono (by linarith) (by linarith)
  have hkh2 : (k - 4) * realChoose (y - 1) 2 ≤ (k - 4) * h 2 :=
    mul_le_mul_of_nonneg_left h2lower (by linarith)
  have hcoef : (4 * y - 3 * k + 12) / 3 ≤ (k + 16) / 3 := by linarith
  have hcoefnonneg : 0 ≤ (k + 16) / 3 := by linarith
  have hidR : wilfR k = ((k + 16) / 3) * realChoose k 2 := by
    rw [wilfR, realChoose_three, realChoose_two]
    ring
  rw [hh3, hidR]
  calc
    4 * realChoose y 3
        = (k - 4) * realChoose (y - 1) 2 +
          ((4 * y - 3 * k + 12) / 3) * realChoose (y - 1) 2 := by
      rw [realChoose_three, realChoose_two]
      ring
    _ ≤ (k - 4) * h 2 + ((4 * y - 3 * k + 12) / 3) * realChoose (y - 1) 2 :=
      add_le_add hkh2 (le_refl _)
    _ ≤ (k - 4) * h 2 + ((k + 16) / 3) * realChoose (y - 1) 2 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcoef hB)
    _ ≤ (k - 4) * h 2 + ((k + 16) / 3) * realChoose k 2 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hBupper hcoefnonneg)
    _ = ((k + 16) / 3) * realChoose k 2 + (k - 4) * h 2 := by ring

/-- Natural-number form of `lemma_two`, using exactly the project definition
`R k = 3*k*(k-1) + Nat.choose k 3`. -/
theorem four_degree_three_le_wilfR_nat (h : ℕ → ℕ) (k : ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ)))
    (N : BinomialNormalForms (fun r => (h r : ℝ)))
    (hk : 4 ≤ k) (hh1 : (h 1 : ℝ) = (k : ℝ) - 1) :
    4 * h 3 ≤ (3 * k * (k - 1) + k.choose 3) + (k - 4) * h 2 := by
  have hkreal : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr := four_degree_three_le_wilfR M N (fun r => by positivity) hkreal hh1
  have hR : wilfR (k : ℝ) =
      (((3 * k * (k - 1) + k.choose 3 : ℕ)) : ℝ) := by
    rw [wilfR]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    rw [natCast_choose_three k (by omega)]
  rw [hR] at hr
  have hsub4 : (((k - 4 : ℕ)) : ℝ) = (k : ℝ) - 4 := Nat.cast_sub hk
  rw [← hsub4] at hr
  exact_mod_cast hr

/-- Consequence (1.2): the coefficient is `h 1 + 1`, not `h 1`.
The latter is false, e.g. for Hilbert function `(1,2,3,4,5,0,...)`. -/
theorem four_mul_le {h : ℕ → ℝ}
    (M : CondensedMacaulay h) (N : BinomialNormalForms h)
    (hnonneg : ∀ r, 0 ≤ h r) (hh1 : 1 ≤ h 1) {x : ℝ} (hx : 3 ≤ x)
    (hh4 : h 4 = realChoose x 4) :
    4 * h 4 ≤ (h 1 + 1) * (h 2 + h 3) := by
  have h3lower : realChoose (x - 1) 3 ≤ h 3 := by
    have hl := M.lower (r := 4) (x := x) (by decide) (by norm_num; exact hx) hh4
    norm_num at hl ⊢
    exact hl
  obtain ⟨z, hz, hh3⟩ := N.exists_form (r := 3) (by decide) (hnonneg 3)
  norm_num at hz
  have hzx : x - 1 ≤ z := by
    by_contra hn
    have hlt : z < x - 1 := lt_of_not_ge hn
    have hmono : realChoose z 3 < realChoose (x - 1) 3 :=
      realChoose_three_strictMono hz hlt
    rw [← hh3] at hmono
    linarith
  have h2z : realChoose (z - 1) 2 ≤ h 2 := by
    have hl := M.lower (r := 3) (x := z) (by decide) (by norm_num; exact hz) hh3
    norm_num [realChoose_two] at hl ⊢
    exact hl
  have h2lower : realChoose (x - 2) 2 ≤ h 2 := by
    have hm := realChoose_two_mono (x := x - 2) (y := z - 1) (by linarith) (by linarith)
    exact le_trans (by simpa only [show x - 1 - 1 = x - 2 by ring] using hm) h2z
  obtain ⟨t, ht, hh2⟩ := N.exists_form (r := 2) (by decide) (hnonneg 2)
  norm_num at ht
  have htz : z - 1 ≤ t := by
    by_contra hn
    have hlt : t < z - 1 := lt_of_not_ge hn
    have hmono : realChoose t 2 < realChoose (z - 1) 2 :=
      realChoose_two_strictMono ht hlt
    rw [← hh2] at hmono
    linarith
  have h1t : t - 1 ≤ h 1 := by
    have hl := M.lower (r := 2) (x := t) (by decide) (by norm_num; exact ht) hh2
    norm_num [realChoose_one] at hl
    linarith
  have h1x : x - 3 ≤ h 1 := by linarith
  have hA : 0 ≤ realChoose (x - 1) 3 := realChoose_three_nonneg (by linarith)
  have hB : 0 ≤ realChoose (x - 2) 2 := realChoose_two_nonneg (by linarith)
  have hid4 : 4 * realChoose x 4 = x * realChoose (x - 1) 3 := by
    rw [realChoose_four, realChoose_three]
    ring
  have hidAB : 2 * realChoose (x - 1) 3 =
      (2 * (x - 1) / 3) * realChoose (x - 2) 2 := by
    rw [realChoose_three, realChoose_two]
    ring
  have hcoeff : 2 * (x - 1) / 3 ≤ h 1 + 1 := by linarith
  have hAB : 2 * realChoose (x - 1) 3 ≤
      (h 1 + 1) * realChoose (x - 2) 2 := by
    rw [hidAB]
    exact mul_le_mul_of_nonneg_right hcoeff hB
  rw [hh4, hid4]
  calc
    x * realChoose (x - 1) 3 ≤ (h 1 + 3) * realChoose (x - 1) 3 :=
      mul_le_mul_of_nonneg_right (by linarith) hA
    _ ≤ (h 1 + 1) * (realChoose (x - 1) 3 + realChoose (x - 2) 2) := by
      nlinarith
    _ ≤ (h 1 + 1) * (h 3 + h 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact add_le_add h3lower h2lower
    _ = (h 1 + 1) * (h 2 + h 3) := by ring

/-- Natural-valued version with `p₁ = h₁ + 1`, as used in (6.7). -/
theorem four_mul_le_shifted (h : ℕ → ℕ) (p₁ : ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ)))
    (N : BinomialNormalForms (fun r => (h r : ℝ)))
    (hp₁ : 2 ≤ p₁) (hh₁ : (h 1 : ℝ) = (p₁ : ℝ) - 1)
    {x : ℝ} (hx : 3 ≤ x) (hh₄ : (h 4 : ℝ) = realChoose x 4) :
    4 * h 4 ≤ p₁ * (h 2 + h 3) := by
  have hp₁real : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hh1pos : (1 : ℝ) ≤ (h 1 : ℝ) := by linarith
  have hreal := four_mul_le M N (fun r => by positivity) hh1pos hx hh₄
  rw [hh₁] at hreal
  have hhcast : (p₁ : ℝ) - 1 + 1 = (p₁ : ℝ) := by ring
  rw [hhcast] at hreal
  exact_mod_cast hreal

/-- Integer form of the `r = 1` upper bound, without real division. -/
theorem two_mul_degree_two_le (h : ℕ → ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ))) :
    2 * h 2 ≤ h 1 * (h 1 + 1) := by
  have hr := degree_two_upper M (by positivity : (0 : ℝ) ≤ (h 1 : ℝ))
  rw [realChoose_two] at hr
  have hr' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hr
  exact_mod_cast (show 2 * (h 2 : ℝ) ≤ (h 1 : ℝ) * ((h 1 : ℝ) + 1) by
    nlinarith [hr'])

/-- Fully packaged natural-number form of (1.1). The real parameter `y` is
obtained from `BinomialNormalForms`, including when `h₃ = 0`. -/
theorem three_mul_le_nat (h : ℕ → ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ)))
    (N : BinomialNormalForms (fun r => (h r : ℝ))) :
    3 * h 3 ≤ (h 1 + 2) * h 2 := by
  obtain ⟨y, hy, hh3⟩ := N.exists_form (r := 3) (by decide) (by positivity)
  norm_num at hy
  have hr := three_mul_le M N (fun r => by positivity) hy hh3
  exact_mod_cast hr

/-- Fully packaged natural-number form of (6.6), with `h₁ = n - 1`. -/
theorem three_mul_le_shifted (h : ℕ → ℕ) (n : ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ)))
    (N : BinomialNormalForms (fun r => (h r : ℝ)))
    (hh₁ : (h 1 : ℝ) = (n : ℝ) - 1) :
    3 * h 3 ≤ (n + 1) * h 2 := by
  have hr := three_mul_le_nat h M N
  have hr' : (3 * (h 3 : ℝ)) ≤ (((h 1 : ℝ) + 2) * (h 2 : ℝ)) := by
    exact_mod_cast hr
  rw [hh₁] at hr'
  have hnrw : (n : ℝ) - 1 + 2 = ((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hnrw] at hr'
  exact_mod_cast hr'

/-- Fully packaged natural-number form of the corrected (1.2). -/
theorem four_mul_le_nat (h : ℕ → ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ)))
    (N : BinomialNormalForms (fun r => (h r : ℝ)))
    (hh₁ : 1 ≤ h 1) :
    4 * h 4 ≤ (h 1 + 1) * (h 2 + h 3) := by
  obtain ⟨x, hx, hh4⟩ := N.exists_form (r := 4) (by decide) (by positivity)
  norm_num at hx
  have hh1real : (1 : ℝ) ≤ (h 1 : ℝ) := by exact_mod_cast hh₁
  have hr := four_mul_le M N (fun r => by positivity) hh1real hx hh4
  exact_mod_cast hr

/-- Fully packaged natural-number form of (6.7); the positive and zero `b₄`
cases are handled uniformly by the real normal form. -/
theorem four_mul_le_shifted_auto (h : ℕ → ℕ) (p₁ : ℕ)
    (M : CondensedMacaulay (fun r => (h r : ℝ)))
    (N : BinomialNormalForms (fun r => (h r : ℝ)))
    (hp₁ : 2 ≤ p₁) (hh₁ : (h 1 : ℝ) = (p₁ : ℝ) - 1) :
    4 * h 4 ≤ p₁ * (h 2 + h 3) := by
  obtain ⟨x, hx, hh4⟩ := N.exists_form (r := 4) (by decide) (by positivity)
  norm_num at hx
  exact four_mul_le_shifted h p₁ M N hp₁ hh₁ hx hh4

end GeneralQ4Infrastructure

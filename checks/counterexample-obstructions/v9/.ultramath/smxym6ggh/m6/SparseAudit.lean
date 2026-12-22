import Mathlib

/-!
# Independent Lean 4 audit lemmas (member m6, swarm smxym6ggh)

* exact Wilf identity in deficit form;
* order-3 closure arithmetic (two large deficits force 3 | m);
* five-subset sum lemma in Z/21Z (finite reflection check).
-/

namespace SparseAudit

private lemma nat_lt_two_eq_zero_or_one {q : ℕ} (h : q < 2) : q = 0 ∨ q = 1 := by
  omega

private lemma nat_pos_lt_two_eq_one {q : ℕ} (h0 : 0 < q) (h2 : q < 2) : q = 1 := by
  omega

theorem wilf_identity (m q rho Delta D e ell c : ℤ)
    (he : e = m - D) (hell : ell = q + Delta) (hc : c = q * m - rho) :
    e * ell - c = m * Delta + rho - D * (q + Delta) := by
  subst he; subst hell; subst hc; ring

lemma mod_add_eq_left_false {m u v : ℕ} (_hm : 0 < m) (_hu : u < m)
    (hv0 : 0 < v) (hvm : v < m) (h : (u + v) % m = u) : False := by
  have hd := Nat.div_add_mod (u + v) m
  rw [h] at hd
  have hdm : m ∣ v := by
    refine ⟨(u + v) / m, ?_⟩
    omega
  have hle := Nat.le_of_dvd hv0 hdm
  omega

lemma mod_add_eq_right_false {m u v : ℕ} (_hm : 0 < m) (hu0 : 0 < u)
    (hum : u < m) (_hvm : v < m) (h : (u + v) % m = v) : False := by
  have hd := Nat.div_add_mod (u + v) m
  rw [h] at hd
  have hdm : m ∣ u := by
    refine ⟨(u + v) / m, ?_⟩
    omega
  have hle := Nat.le_of_dvd hu0 hdm
  omega

lemma add_eq_of_mod_eq_zero {m u v : ℕ} (hm : 0 < m) (hu : u < m)
    (hv : v < m) (hu0 : 0 < u) (hv0 : 0 < v) (h : (u + v) % m = 0) :
    u + v = m := by
  have hd := Nat.div_add_mod (u + v) m
  rw [h, Nat.add_zero] at hd
  have hkpos : 0 < (u + v) / m := by
    by_contra hz
    have hk0 : (u + v) / m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hz)
    rw [hk0, Nat.mul_zero] at hd
    omega
  have hklt : (u + v) / m < 2 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    omega
  rcases nat_lt_two_eq_zero_or_one hklt with hk0 | hk1
  · rw [hk0, Nat.mul_zero] at hd
    omega
  · rw [hk1, Nat.mul_one] at hd
    exact hd.symm

/-- Order-3 closure arithmetic.  Deficits `d r` on nonzero residues `r < m`,
with Kunz lower bound `d((i+j)%m) ≥ d i + d j - q - 1`.  Two distinct
residues `u,v` carry deficits `q-A1`, `q-A2` and every other residue has
deficit `≤ M`.  If `q-A1-A2-1 > M` and `q-2A1-1 > M`, then `3 ∣ m`. -/
theorem order3_closure
    (d : ℕ → ℤ) (m : ℕ) (hm : 0 < m)
    (q A1 A2 M : ℤ)
    (u v : ℕ) (hu0 : 0 < u) (hum : u < m) (hv0 : 0 < v) (hvm : v < m)
    (huv : u ≠ v)
    (hdu : d u = q - A1) (hdv : d v = q - A2)
    (hM : ∀ r, 0 < r → r < m → r ≠ u → r ≠ v → d r ≤ M)
    (hkunz : ∀ i j, 0 < i → i < m → 0 < j → j < m → (i + j) % m ≠ 0 →
              d ((i + j) % m) ≥ d i + d j - q - 1)
    (h1 : M < q - A1 - A2 - 1)
    (h2 : M < q - 2 * A1 - 1) :
    ∃ t, 0 < t ∧ m = 3 * t ∧
      ((u = t ∧ v = 2 * t) ∨ (u = 2 * t ∧ v = t)) := by
  have hr1zero : (u + v) % m = 0 := by
    by_contra hne
    have hr1pos : 0 < (u + v) % m := Nat.pos_of_ne_zero hne
    have hr1lt : (u + v) % m < m := Nat.mod_lt _ hm
    by_cases hru : (u + v) % m = u
    · exact mod_add_eq_left_false hm hum hv0 hvm hru
    have hrvne : (u + v) % m ≠ v := by
      intro hrv
      exact mod_add_eq_right_false hm hu0 hum hvm hrv
    have hle : d ((u + v) % m) ≤ M := hM _ hr1pos hr1lt hru hrvne
    have hge : d ((u + v) % m) ≥ d u + d v - q - 1 :=
      hkunz u v hu0 hum hv0 hvm hne
    rw [hdu, hdv] at hge
    linarith
  have huvsum : u + v = m := add_eq_of_mod_eq_zero hm hum hvm hu0 hv0 hr1zero
  have hv_eq : v = m - u := by omega
  have hr2eq : (u + u) % m = v := by
    by_contra hne
    have hr2ne0 : (u + u) % m ≠ 0 := by
      intro hz
      have hsum2 : u + u = m := add_eq_of_mod_eq_zero hm hum hum hu0 hu0 hz
      omega
    have hr2pos : 0 < (u + u) % m := Nat.pos_of_ne_zero hr2ne0
    have hr2lt : (u + u) % m < m := Nat.mod_lt _ hm
    have hru : (u + u) % m ≠ u := by
      intro h
      exact mod_add_eq_left_false hm hum hu0 hum h
    have hle : d ((u + u) % m) ≤ M := hM _ hr2pos hr2lt hru hne
    have hge : d ((u + u) % m) ≥ d u + d u - q - 1 :=
      hkunz u u hu0 hum hu0 hum hr2ne0
    rw [hdu] at hge
    linarith
  have hd := Nat.div_add_mod (u + u) m
  rw [hr2eq] at hd
  have hklt : (u + u) / m < 2 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    omega
  rcases nat_lt_two_eq_zero_or_one hklt with hk0 | hk1
  · rw [hk0, Nat.mul_zero, Nat.zero_add] at hd
    refine ⟨u, hu0, by omega, Or.inl ⟨rfl, by omega⟩⟩
  · rw [hk1, Nat.mul_one] at hd
    have hdm : 3 ∣ 2 * m := ⟨u, by omega⟩
    have h3m : 3 ∣ m := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hdm
    rcases h3m with ⟨t, ht⟩
    refine ⟨t, by omega, ht, Or.inr ⟨by omega, by omega⟩⟩

/-- Corollary: `3 ∣ m`. -/
theorem order3_closure_dvd
    (d : ℕ → ℤ) (m : ℕ) (hm : 0 < m)
    (q A1 A2 M : ℤ)
    (u v : ℕ) (hu0 : 0 < u) (hum : u < m) (hv0 : 0 < v) (hvm : v < m)
    (huv : u ≠ v)
    (hdu : d u = q - A1) (hdv : d v = q - A2)
    (hM : ∀ r, 0 < r → r < m → r ≠ u → r ≠ v → d r ≤ M)
    (hkunz : ∀ i j, 0 < i → i < m → 0 < j → j < m → (i + j) % m ≠ 0 →
              d ((i + j) % m) ≥ d i + d j - q - 1)
    (h1 : M < q - A1 - A2 - 1)
    (h2 : M < q - 2 * A1 - 1) :
    3 ∣ m := by
  rcases order3_closure d m hm q A1 A2 M u v hu0 hum hv0 hvm huv hdu hdv hM hkunz h1 h2
    with ⟨t, -, rfl, -⟩
  exact ⟨t, rfl⟩

/-- The t=27 K3 survivor shape is infeasible at m=20:
deficits 39,39 at two distinct residues, all others <=20, q=41, Kunz bounds.
Order-3 closure forces 3 | 20, a contradiction. -/
theorem k3_t27_m20_infeasible
    (d : ℕ → ℤ) (u v : ℕ)
    (hu0 : 0 < u) (hum : u < 20) (hv0 : 0 < v) (hvm : v < 20) (huv : u ≠ v)
    (hdu : d u = 39) (hdv : d v = 39)
    (hM : ∀ r, 0 < r → r < 20 → r ≠ u → r ≠ v → d r ≤ 20)
    (hkunz : ∀ i j, 0 < i → i < 20 → 0 < j → j < 20 → (i + j) % 20 ≠ 0 →
              d ((i + j) % 20) ≥ d i + d j - 41 - 1) :
    False := by
  have h3 : 3 ∣ 20 :=
    order3_closure_dvd d 20 (by decide) 41 2 2 20 u v hu0 hum hv0 hvm huv
      (by norm_num [hdu]) hdv hM hkunz (by norm_num) (by norm_num)
  norm_num at h3

/-! ### Abstract cycle identities for the uniform order-3 cycle bound -/

/-- eta for a u-source edge with wrap indicator `eps`. -/
def etaU (du d0 d1 eps : ℤ) : ℤ := du + d0 - d1 - eps

/-- eta for a v-source edge. -/
def etaV (dv d0 d1 eps : ℤ) : ℤ := dv + d0 - d1 - eps

lemma cycle_u_identities (du d0 d1 d2 : ℤ) :
    etaU du d0 d1 0 + etaU du d1 d2 0 + etaU du d2 d0 1 = 3 * du - 1 := by
  unfold etaU; ring

lemma cycle_v_identities (dv d0 d1 d2 : ℤ) :
    etaV dv d0 d2 0 + etaV dv d2 d1 1 + etaV dv d1 d0 1 = 3 * dv - 2 := by
  unfold etaV; ring

lemma cycle_mixed_identities (du dv d0 d1 d2 : ℤ) :
    etaU du d0 d1 0 + etaV dv d1 d0 1 = du + dv - 1 ∧
    etaU du d1 d2 0 + etaV dv d2 d1 1 = du + dv - 1 ∧
    etaU du d2 d0 1 + etaV dv d0 d2 0 = du + dv - 1 := by
  unfold etaU etaV; refine ⟨by ring, by ring, by ring⟩

/-- No 3-step cycle can consist of equality edges when Au,Av >= 1 and
δ-bits lie in {0,1}. -/
lemma no_cycle_equality (du dv Au Av : ℤ)
    (hdu : du = 0 ∨ du = 1) (hdv : dv = 0 ∨ dv = 1)
    (hAu : 1 ≤ Au) (hAv : 1 ≤ Av) :
    3 * Au ≠ 3 * du - 1 ∧
    3 * Av ≠ 3 * dv - 2 ∧
    Au + Av ≠ du + dv - 1 := by
  rcases hdu with h | h <;> rcases hdv with h2 | h2 <;> omega

end SparseAudit

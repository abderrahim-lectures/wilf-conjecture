import Mathlib

/-!
# Wilf completion: arithmetic core of the n = 2 theorem

For integers `m > 0`, `0 <= rho < m`, `1 <= a < m`, `d = m / gcd m a` and
`2 <= u < d`, write `b r = (r*a + rho) / m` and `R r = (r*a + rho) % m`.
The main theorem `pairing_sum_le` proves
  `∑ r ∈ Ico 1 u, (b r + b (u-r)) ≤ (u-1) * b u + rho`.
It implies `W_0 >= 0` for every numerical semigroup with `n = |P cap L| = 2`.
-/

namespace WilfCompletion

open Finset

section Arithmetic

variable (m a rho : ℕ)

/-- Floor sequence `b r = floor((r a + rho)/m)`. -/
def b (r : ℕ) : ℕ := (r * a + rho) / m

/-- Residue sequence `R r = (r a + rho) mod m`. -/
def R (r : ℕ) : ℕ := (r * a + rho) % m

lemma b_mul_add_R (r : ℕ) : m * b m a rho r + R m a rho r = r * a + rho :=
  Nat.div_add_mod (r * a + rho) m

/-- The key identity relating `b r`, `b (u-r)` and `b u`. -/
lemma mul_b_pair_eq (r u : ℕ) (hru : r ≤ u) :
    (m : ℤ) * ((b m a rho r : ℤ) + (b m a rho (u - r) : ℤ) - (b m a rho u : ℤ))
      = (rho : ℤ) + (R m a rho u : ℤ) - (R m a rho r : ℤ) - (R m a rho (u - r) : ℤ) := by
  have h1 := b_mul_add_R m a rho r
  have h2 := b_mul_add_R m a rho (u - r)
  have h3 := b_mul_add_R m a rho u
  have hu : u * a = r * a + (u - r) * a := by
    rw [← add_mul]
    congr 1
    omega
  rw [hu] at h3
  zify at h1 h2 h3
  nlinarith

/-- Each pair is at most `b u + Q` where `Q = (rho + R u) / m`. -/
lemma each_le_bu_add_Q (hm : 0 < m) (hrho : rho < m) (r u : ℕ) (hru : r ≤ u) :
    b m a rho r + b m a rho (u - r) ≤ b m a rho u + (rho + R m a rho u) / m := by
  have hid := mul_b_pair_eq m a rho r u hru
  have hRr := Nat.mod_lt (r * a + rho) hm
  have hRu := Nat.mod_lt (u * a + rho) hm
  have hRur := Nat.mod_lt ((u - r) * a + rho) hm
  by_cases hpos : b m a rho r + b m a rho (u - r) ≤ b m a rho u
  · exact le_trans hpos (Nat.le_add_right _ _)
  · push Not at hpos
    set L : ℤ := (b m a rho r : ℤ) + (b m a rho (u - r) : ℤ) - (b m a rho u : ℤ) with hL
    have hidL : (m : ℤ) * L = (rho : ℤ) + (R m a rho u : ℤ) - (R m a rho r : ℤ) - (R m a rho (u - r) : ℤ) := by
      rw [hL]; exact hid
    have hLge : (1 : ℤ) ≤ L := by
      have : b m a rho u + 1 ≤ b m a rho r + b m a rho (u - r) := hpos
      have hz : ((b m a rho u : ℤ) + 1) ≤ (b m a rho r : ℤ) + (b m a rho (u - r) : ℤ) := by
        exact_mod_cast this
      omega
    have hLleZ : (m : ℤ) * L ≤ (rho : ℤ) + (R m a rho u : ℤ) := by
      have hRr' : (0 : ℤ) ≤ (R m a rho r : ℤ) := by positivity
      have hRur' : (0 : ℤ) ≤ (R m a rho (u - r) : ℤ) := by positivity
      nlinarith
    have hLle : (m : ℤ) * L ≤ ((rho + R m a rho u : ℕ) : ℤ) := by
      have : ((rho + R m a rho u : ℕ) : ℤ) = (rho : ℤ) + (R m a rho u : ℤ) := by push_cast; ring
      rw [this]; exact hLleZ
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    have hlt2 : (m : ℤ) * L < (m : ℤ) * 2 := by
      have hRu' : (R m a rho u : ℤ) < (m : ℤ) := by exact_mod_cast hRu
      have hrhoZ : (rho : ℤ) < (m : ℤ) := by exact_mod_cast hrho
      nlinarith
    have hL1 : L = 1 := by
      have hL2 : L < 2 := by nlinarith
      omega
    have hsum : b m a rho r + b m a rho (u - r) = b m a rho u + 1 := by
      have hz : (b m a rho r : ℤ) + (b m a rho (u - r) : ℤ) = (b m a rho u : ℤ) + 1 := by
        rw [hL] at hL1
        omega
      exact_mod_cast hz
    have hQ : 1 ≤ (rho + R m a rho u) / m := by
      have hmul : m ≤ rho + R m a rho u := by
        have hz : (m : ℤ) ≤ (rho + R m a rho u : ℕ) := by
          rw [hL1] at hLle
          simpa using hLle
        exact_mod_cast hz
      exact (Nat.le_div_iff_mul_le hm).mpr (by simpa using hmul)
    rw [hsum]
    omega

/-- If `rho + R u >= m` and `R r > rho + R u - m`, the pair is at most `b u`. -/
lemma each_le_bu_of_gt (hm : 0 < m) (hrho : rho < m) (r u : ℕ) (hru : r ≤ u)
    (hQ : 1 ≤ (rho + R m a rho u) / m)
    (hgt : rho + R m a rho u - m < R m a rho r) :
    b m a rho r + b m a rho (u - r) ≤ b m a rho u := by
  have hid := mul_b_pair_eq m a rho r u hru
  have hRur : (0 : ℤ) ≤ (R m a rho (u - r) : ℤ) := by positivity
  have hRr : (rho : ℤ) + (R m a rho u : ℤ) - (m : ℤ) < (R m a rho r : ℤ) := by
    have : rho + R m a rho u - m < R m a rho r := hgt
    -- all terms are naturals and rho + R u >= m
    have hmul : m ≤ rho + R m a rho u := by
      have h := (Nat.le_div_iff_mul_le hm).mp hQ
      simpa using h
    have hz : (rho : ℤ) + (R m a rho u : ℤ) - (m : ℤ) = ((rho + R m a rho u - m : ℕ) : ℤ) := by
      rw [Nat.cast_sub hmul]; push_cast; ring
    have hgtZ : ((rho + R m a rho u - m : ℕ) : ℤ) < (R m a rho r : ℤ) := by exact_mod_cast hgt
    simpa [hz] using hgtZ
  by_contra hcon
  push Not at hcon
  set L : ℤ := (b m a rho r : ℤ) + (b m a rho (u - r) : ℤ) - (b m a rho u : ℤ) with hL
  have hLge : (1 : ℤ) ≤ L := by
    have : b m a rho u + 1 ≤ b m a rho r + b m a rho (u - r) := hcon
    have hz : ((b m a rho u : ℤ) + 1) ≤ (b m a rho r : ℤ) + (b m a rho (u - r) : ℤ) := by
      exact_mod_cast this
    omega
  have hmul : (m : ℤ) ≤ (m : ℤ) * L := by
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  have heq : (m : ℤ) * L = (rho : ℤ) + (R m a rho u : ℤ) - (R m a rho r : ℤ) - (R m a rho (u - r) : ℤ) := by
    rw [hL]; exact hid
  nlinarith

/-- Distinctness of the residues `R r` for `1 <= r <= u < m / gcd m a`. -/
lemma R_ne_of_lt (hm : 0 < m) {r s u : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hsu : s ≤ u)
    (hud : u < m / Nat.gcd m a) : R m a rho r ≠ R m a rho s := by
  intro hEq
  -- derive m | (s-r)*a
  have hmod : (r * a + rho) % m = (s * a + rho) % m := hEq
  have hsum : s * a + rho = (r * a + rho) + (s - r) * a := by
    have : s * a = r * a + (s - r) * a := by
      rw [← add_mul]; congr 1; omega
    omega
  have hcmod : ((s - r) * a) % m = 0 := by
    set T := r * a + rho with hT
    set c := (s - r) * a with hc
    have h : (T + c) % m = T % m := by
      rw [← hsum]; exact hmod.symm
    have hTlt : T % m < m := Nat.mod_lt T hm
    have hclt : c % m < m := Nat.mod_lt c hm
    rw [Nat.add_mod] at h
    by_cases hlt : T % m + c % m < m
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have hge : m ≤ T % m + c % m := le_of_not_gt hlt
      have hsub : T % m + c % m - m < m := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h
      omega
  have hdvd : m ∣ (s - r) * a := Nat.dvd_of_mod_eq_zero hcmod
  set g := Nat.gcd m a with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left a hm
  have hgdvd : g ∣ m := Nat.gcd_dvd_left m a
  have hgadv : g ∣ a := Nat.gcd_dvd_right m a
  have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' hgdvd).symm
  have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' hgadv).symm
  have hdiv : m / g ∣ s - r := by
    have h1 : g * (m / g) ∣ (s - r) * (g * (a / g)) := by
      rwa [← hm_eq, ← ha_eq]
    have h2 : g * (m / g) ∣ g * ((s - r) * (a / g)) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have h3 : m / g ∣ (s - r) * (a / g) :=
      Nat.dvd_of_mul_dvd_mul_left hgpos h2
    exact (Nat.coprime_div_gcd_div_gcd (m := m) (n := a) hgpos).dvd_of_dvd_mul_right h3
  have hsrg : 0 < s - r := by omega
  have hle : m / g ≤ s - r := Nat.le_of_dvd hsrg hdiv
  omega

/-- Residues `R r` are injective on `Ico 1 u` when `u < m / gcd m a`. -/
lemma R_injOn_Ico (hm : 0 < m) (u : ℕ) (hud : u < m / Nat.gcd m a) :
    Set.InjOn (R m a rho) (↑(Ico 1 u) : Set ℕ) := by
  intro r hr s hs hEq
  simp only [Finset.mem_coe, Finset.mem_Ico] at hr hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact R_ne_of_lt m a rho hm hr.1 hlt (le_of_lt hs.2) hud hEq
  · exact R_ne_of_lt m a rho hm hs.1 hgt (le_of_lt hr.2) hud hEq.symm

/-- The residue-pairing sum inequality. -/
theorem pairing_sum_le (hm : 0 < m) (hrho : rho < m) (ha : a < m)
    (u : ℕ) (hu2 : 2 ≤ u) (hud : u < m / Nat.gcd m a) :
    ∑ r ∈ Ico 1 u, (b m a rho r + b m a rho (u - r))
      ≤ (u - 1) * b m a rho u + rho := by
  set S := Ico 1 u with hS
  have hcardS : S.card = u - 1 := by
    simp [hS, Nat.card_Ico]
  have hpair : ∀ r ∈ S, b m a rho r + b m a rho (u - r) ≤
      b m a rho u + (rho + R m a rho u) / m := by
    intro r hr
    rw [hS] at hr
    simp only [Finset.mem_Ico] at hr
    exact each_le_bu_add_Q m a rho hm hrho r u (le_of_lt hr.2)
  have hQle : (rho + R m a rho u) / m ≤ 1 := by
    have hRu : R m a rho u < m := Nat.mod_lt (u * a + rho) hm
    have hlt : rho + R m a rho u < 2 * m := by omega
    have h1 : (rho + R m a rho u) / m < 2 :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hlt)
    omega
  have hQ01 : (rho + R m a rho u) / m = 0 ∨ (rho + R m a rho u) / m = 1 := by
    have hQnonneg : 0 ≤ (rho + R m a rho u) / m := Nat.zero_le _
    omega
  rcases hQ01 with hQ0 | hQ1
  · -- Q = 0: every pair is at most b u
    have hle : ∑ r ∈ S, (b m a rho r + b m a rho (u - r)) ≤ ∑ _r ∈ S, b m a rho u := by
      apply Finset.sum_le_sum
      intro r hr
      have := hpair r hr
      omega
    have hsum : ∑ _r ∈ S, b m a rho u = S.card * b m a rho u := by simp
    rw [hsum, hcardS] at hle
    have : (u - 1) * b m a rho u ≤ (u - 1) * b m a rho u + rho := Nat.le_add_right _ _
    omega
  · -- Q = 1: at most rho pairs can be b u + 1
    have hQU : rho + R m a rho u ≥ m := by
      have := (Nat.le_div_iff_mul_le hm).mp (le_of_eq hQ1.symm)
      simpa using this
    set s0 := rho + R m a rho u - m with hs0
    set F := S.filter (fun r => R m a rho r ≤ s0) with hF
    have hsubF : F ⊆ S := Finset.filter_subset _ _
    have hcardF : F.card ≤ s0 + 1 := by
      have hinj : Set.InjOn (R m a rho) (↑F : Set ℕ) := by
        intro x hx y hy hxy
        exact R_injOn_Ico m a rho hm u hud (by
          exact Finset.mem_coe.mpr (hsubF (Finset.mem_coe.mp hx)))
          (by exact Finset.mem_coe.mpr (hsubF (Finset.mem_coe.mp hy))) hxy
      have himg : Finset.image (R m a rho) F ⊆ Finset.range (s0 + 1) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨r, hrF, rfl⟩
        rw [Finset.mem_range]
        have := (Finset.mem_filter.mp hrF).2
        omega
      calc F.card = (Finset.image (R m a rho) F).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (s0 + 1)).card := Finset.card_le_card himg
        _ = s0 + 1 := Finset.card_range _
    have hcardFle : F.card ≤ rho := by
      have hRu : R m a rho u < m := Nat.mod_lt (u * a + rho) hm
      have : s0 + 1 ≤ rho := by omega
      omega
    -- split the sum
    set G := S.filter (fun r => ¬ (R m a rho r ≤ s0)) with hG
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun r => R m a rho r ≤ s0)
      (fun r => b m a rho r + b m a rho (u - r))
    rw [← hF, ← hG] at hsplit
    have hFbound : ∑ r ∈ F, (b m a rho r + b m a rho (u - r)) ≤ F.card * (b m a rho u + 1) := by
      have : ∀ r ∈ F, b m a rho r + b m a rho (u - r) ≤ b m a rho u + 1 := by
        intro r hr
        have hrS := hsubF hr
        rw [hS] at hrS
        simp only [Finset.mem_Ico] at hrS
        have := each_le_bu_add_Q m a rho hm hrho r u (le_of_lt hrS.2)
        omega
      calc ∑ r ∈ F, (b m a rho r + b m a rho (u - r))
          ≤ ∑ _r ∈ F, (b m a rho u + 1) := Finset.sum_le_sum this
        _ = F.card * (b m a rho u + 1) := by simp
    have hGbound : ∑ r ∈ G, (b m a rho r + b m a rho (u - r))
        ≤ G.card * b m a rho u := by
      have hsub : G ⊆ S := by
        intro r hr
        exact (Finset.mem_filter.mp hr).1
      have : ∀ r ∈ G, b m a rho r + b m a rho (u - r) ≤ b m a rho u := by
        intro r hr
        have hrS := hsub hr
        rw [hS] at hrS
        simp only [Finset.mem_Ico] at hrS
        have hnot := (Finset.mem_filter.mp hr).2
        push Not at hnot
        exact each_le_bu_of_gt m a rho hm hrho r u (le_of_lt hrS.2) (le_of_eq hQ1.symm) hnot
      calc ∑ r ∈ G, (b m a rho r + b m a rho (u - r))
          ≤ ∑ _r ∈ G, b m a rho u := Finset.sum_le_sum this
        _ = G.card * b m a rho u := by simp
    have hcard_split : F.card + G.card = S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun r => R m a rho r ≤ s0)
      rw [← hF, ← hG] at h
      exact h
    have htot : ∑ r ∈ S, (b m a rho r + b m a rho (u - r))
        ≤ F.card * (b m a rho u + 1) + G.card * b m a rho u := by
      rw [← hsplit]
      exact add_le_add hFbound hGbound
    have hrewrite : F.card * (b m a rho u + 1) + G.card * b m a rho u
        = S.card * b m a rho u + F.card := by
      have : F.card + G.card = S.card := hcard_split
      nlinarith
    rw [hrewrite] at htot
    have hfin : S.card * b m a rho u + F.card ≤ S.card * b m a rho u + rho :=
      Nat.add_le_add_left hcardFle _
    have hfin' : S.card * b m a rho u + F.card ≤ (u - 1) * b m a rho u + rho := by
      simpa [hcardS] using hfin
    exact le_trans htot hfin'

/-- Consequence: with `D >= b u`, the `W_0` expression is nonnegative. -/
theorem nonneg_of_pairing_sum (q kappa u rho bu D sum w0 : ℤ)
    (hu : 0 ≤ u) (hD : bu ≤ D)
    (hw0 : w0 = rho + (u + 1) * D - 2 * bu - sum)
    (hsum : sum ≤ (u - 1) * bu + rho) : 0 ≤ w0 := by
  have : (u + 1) * (D - bu) ≥ 0 := by
    have hu1 : (0 : ℤ) ≤ u + 1 := by linarith
    exact mul_nonneg hu1 (by linarith)
  nlinarith

/-- Algebra: `W_0 = n|L| - c + q p_q` and the completion identity. -/
theorem completion_identities (n ell q c pq dq rho w0 w m : ℤ)
    (hdq : dq + pq = m) (hc : c = q * m - rho)
    (hw0 : w0 = n * ell - q * dq + rho)
    (hw : w = (n + pq) * ell - c) :
    w0 = n * ell - c + q * pq ∧ w = w0 + pq * (ell - q) ∧
      q * w = ell * w0 - (ell - q) * (n * ell - c) := by
  have hm : m = dq + pq := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hw0, hc, hm]; ring
  · rw [hw, hw0, hc, hm]; ring
  · rw [hw, hw0, hc, hm]; ring

end Arithmetic

end WilfCompletion

#print axioms WilfCompletion.pairing_sum_le
#print axioms WilfCompletion.nonneg_of_pairing_sum
#print axioms WilfCompletion.completion_identities

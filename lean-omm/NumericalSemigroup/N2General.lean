import NumericalSemigroup.N2Assembly
import NumericalSemigroup.N2FinalConditional

/-!
# The general `n = 2` theorem: `W₀(S) ≥ 0` for every profile

We formalize the analytic proof of `research/wilf-completion/n2-general-proof.md`
on the project `NS` base: if `|P ∩ L| = 2` (all profiles, all depths), then
`W₀(S) ≥ 0`, hence `W(S) ≥ 0` and the completion inequality holds for every
`n = 2` semigroup.

The arithmetic residue-pairing lemma is `WilfCompletion.pairing_sum_le`
(in `N2Pairing.lean`).
-/

open scoped BigOperators

/-! ## Residue-pairing arithmetic (from `research/wilf-completion/WilfCompletion.lean`) -/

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


namespace NumericalSemigroup
namespace N2General

open Section5 Depth5Bands N2Assembly N2Semigroup

variable {S : NS}

/-- Multiplicity is primitive. -/
lemma mult_isPrimitive_gen (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  omega

/-- The multiplicity is not Apéry. -/
lemma mult_not_apery_gen (S : NS) : S.mult ∉ S.apery := by
  rw [S.mem_apery]
  intro h
  rcases h.2 with hlt | hnot
  · exact (Nat.lt_irrefl _ hlt)
  · apply hnot
    have : S.mult - S.mult = 0 := Nat.sub_self _
    rw [this]
    exact S.zero_mem

/-- If `|P ∩ L| = 2`, then `m < c`. -/
lemma mult_lt_conductor_of_Pleft_card_two (hn : S.Pleft.card = 2) :
    S.mult < S.conductor := by
  have hne : S.Pleft.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hx' := (S.mem_Pleft).1 hx
  have hxprim := (S.mem_primitives).1 hx'.1
  have hxge : S.mult ≤ x := S.mult_le hxprim.1 hxprim.2.1
  omega

/-- If `|P ∩ L| = 2`, the multiplicity lies in `P ∩ L`. -/
lemma mult_mem_Pleft_of_card_two (hn : S.Pleft.card = 2) :
    S.mult ∈ S.Pleft := by
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (mult_isPrimitive_gen S), ?_⟩
  exact mult_lt_conductor_of_Pleft_card_two hn

/-- If `|P ∩ L| = 2`, there is a second primitive `y` with
`P ∩ L = {m, y}`. -/
lemma exists_second_primitive (hn : S.Pleft.card = 2) :
    ∃ y, y ≠ S.mult ∧ S.Pleft = {S.mult, y} ∧ S.mult < y ∧ y < S.conductor ∧
      S.IsPrimitive y := by
  have hm : S.mult ∈ S.Pleft := mult_mem_Pleft_of_card_two hn
  have herase : (S.Pleft.erase S.mult).card = 1 := by
    rw [Finset.card_erase_of_mem hm]
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp herase
  have hyP : y ∈ S.Pleft := by
    have : y ∈ S.Pleft.erase S.mult := by rw [hy]; simp
    exact (Finset.mem_erase.mp this).2
  have hyne : y ≠ S.mult := by
    have : y ∈ S.Pleft.erase S.mult := by rw [hy]; simp
    exact (Finset.mem_erase.mp this).1
  have hPeq : S.Pleft = {S.mult, y} := by
    ext x
    constructor
    · intro hx
      by_cases hxm : x = S.mult
      · simp [hxm]
      · have : x ∈ S.Pleft.erase S.mult := Finset.mem_erase.mpr ⟨hxm, hx⟩
        rw [hy] at this
        simp only [Finset.mem_singleton] at this
        simp [this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm
      · exact hyP
  have hyprim := (S.mem_primitives).1 ((S.mem_Pleft).1 hyP).1
  have hypos : 0 < y := hyprim.2.1
  have hyge : S.mult ≤ y := S.mult_le hyprim.1 hypos
  have hylt : y < S.conductor := ((S.mem_Pleft).1 hyP).2
  exact ⟨y, hyne, hPeq, lt_of_le_of_ne hyge hyne.symm, hylt, hyprim⟩

/-- Nonnegative combinations `i*m + j*y`. -/
def PairComb (m y x : ℕ) : Prop := ∃ i j : ℕ, x = i * m + j * y

lemma pairComb_zero (m y : ℕ) : PairComb m y 0 := ⟨0, 0, by simp⟩

lemma pairComb_add {m y a b : ℕ} (ha : PairComb m y a) (hb : PairComb m y b) :
    PairComb m y (a + b) := by
  rcases ha with ⟨i, j, rfl⟩
  rcases hb with ⟨i', j', rfl⟩
  refine ⟨i + i', j + j', ?_⟩
  ring

lemma pairComb_succ_mul {m y i j : ℕ} : PairComb m y (i * m + j * y) :=
  ⟨i, j, rfl⟩

lemma list_le_sum_of_mem {l : List ℕ} {p : ℕ} (hp : p ∈ l) : p ≤ l.sum := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hpt
      · omega
      · have := ih hpt
        omega

lemma pairComb_list_sum {m y : ℕ} (l : List ℕ)
    (h : ∀ p ∈ l, p = m ∨ p = y) : PairComb m y l.sum := by
  induction l with
  | nil => simpa using pairComb_zero m y
  | cons a t ih =>
      have ha : a = m ∨ a = y := h a (by simp)
      have ht : ∀ p ∈ t, p = m ∨ p = y := fun p hp => h p (by simp [hp])
      have ih' := ih ht
      rw [List.sum_cons]
      rcases ha with hA | hA
      · rw [hA]
        have := pairComb_add (pairComb_succ_mul (m := m) (y := y) (i := 1) (j := 0)) ih'
        simpa using this
      · rw [hA]
        have := pairComb_add (pairComb_succ_mul (m := m) (y := y) (i := 0) (j := 1)) ih'
        simpa [Nat.add_comm] using this

/-- Every `S`-element below the conductor is a combination of `m` and `y`
when `P ∩ L = {m, y}`. -/
lemma pairComb_of_mem_lt_conductor {y : ℕ} {S : NS}
    (hPeq : S.Pleft = {S.mult, y}) {x : ℕ} (hx : x ∈ S)
    (hxc : x < S.conductor) : PairComb S.mult y x := by
  obtain ⟨l, hlprim, hlsum⟩ := exists_list_primitives S hx
  have hmem : ∀ p ∈ l, p = S.mult ∨ p = y := by
    intro p hp
    have hpprim : S.IsPrimitive p := hlprim p hp
    have hpS : p ∈ S := hpprim.1
    have hppos : 0 < p := hpprim.2.1
    have hple : p ≤ l.sum := list_le_sum_of_mem hp
    have hpc : p < S.conductor := by omega
    have hpP : p ∈ S.Pleft := (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpprim, hpc⟩
    rw [hPeq] at hpP
    simpa using hpP
  have h := pairComb_list_sum (m := S.mult) (y := y) l hmem
  rwa [hlsum] at h

/-- A nonprimitive `S`-element below `c + m` is a combination of `m` and `y`. -/
lemma pairComb_of_not_primitive {y : ℕ} {S : NS}
    (hPeq : S.Pleft = {S.mult, y}) {x : ℕ} (hx : x ∈ S)
    (hxc : x < S.conductor + S.mult) (hnp : ¬ S.IsPrimitive x) :
    PairComb S.mult y x := by
  by_cases hx0 : x = 0
  · subst hx0; exact pairComb_zero _ _
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hdec : ∃ u v, u ∈ S ∧ v ∈ S ∧ 0 < u ∧ 0 < v ∧ x = u + v := by
      by_contra h
      apply hnp
      refine ⟨hx, hxpos, ?_⟩
      intro u v hu hv hupos hvpos hxy
      exact h ⟨u, v, hu, hv, hupos, hvpos, hxy⟩
    rcases hdec with ⟨u, v, huS, hvS, hupos, hvpos, rfl⟩
    have hu_lt : u < S.conductor := by
      by_contra hge
      have hvge : S.mult ≤ v := S.mult_le hvS hvpos
      have hc := S.conductor_le_q_mul
      have : S.conductor + S.mult ≤ u + v := by omega
      omega
    have hv_lt : v < S.conductor := by
      by_contra hge
      have huge : S.mult ≤ u := S.mult_le huS hupos
      have : S.conductor + S.mult ≤ u + v := by omega
      omega
    exact pairComb_add (pairComb_of_mem_lt_conductor (y := y) hPeq huS hu_lt)
      (pairComb_of_mem_lt_conductor (y := y) hPeq hvS hv_lt)



/-- `κ = y / m`: the coarse quotient of the second primitive. -/
noncomputable def kap (S : NS) (y : ℕ) : ℕ := y / S.mult

/-- `a = y mod m`. -/
noncomputable def aa (S : NS) (y : ℕ) : ℕ := y % S.mult

/-- `d = m / gcd(m, a)`, the period of the residues `r a mod m`. -/
noncomputable def dd (S : NS) (y : ℕ) : ℕ := S.mult / Nat.gcd S.mult (aa S y)

lemma y_decomp (S : NS) (y : ℕ) :
    y = kap S y * S.mult + aa S y := by
  have h := Nat.div_add_mod y S.mult
  unfold kap aa
  rw [Nat.mul_comm]
  exact h.symm

lemma aa_lt (S : NS) (y : ℕ) : aa S y < S.mult := by
  unfold aa
  exact Nat.mod_lt y S.mult_pos

lemma aa_pos_of_primitive {y : ℕ} (hprim : S.IsPrimitive y) (hym : S.mult < y) :
    0 < aa S y := by
  unfold aa
  by_contra h
  have ha0 : y % S.mult = 0 := Nat.eq_zero_of_not_pos h
  have hdvd : S.mult ∣ y := Nat.dvd_of_mod_eq_zero ha0
  have hdecomp : y = S.mult + (y - S.mult) := (Nat.add_sub_cancel' (le_of_lt hym)).symm
  have hyS : y ∈ S := hprim.1
  have hsubS : y - S.mult ∈ S := by
    rcases hdvd with ⟨k, hk⟩
    -- y = m*k, and k >= 2 since y > m
    have hk2 : 2 ≤ k := by
      have : S.mult * 1 < S.mult * k := by
        simpa [hk, Nat.mul_comm] using hym
      exact Nat.lt_of_mul_lt_mul_left this |> Nat.succ_le_of_lt
    have : y - S.mult = (k - 1) * S.mult := by
      rw [hk, ← Nat.mul_sub_one]
      ring
    rw [this]
    exact S.mul_mult_mem (k - 1)
  have hpos : 0 < y - S.mult := by omega
  exact hprim.2.2 S.mult (y - S.mult) S.mult_mem hsubS S.mult_pos hpos hdecomp

lemma kap_pos_of_gt {y : ℕ} (hym : S.mult < y) : 1 ≤ kap S y := by
  unfold kap
  rw [Nat.le_div_iff_mul_le S.mult_pos]
  simpa using le_of_lt hym

/-- `d = m / gcd(m, a)` is at least two when `0 < a < m`. -/
lemma dd_ge_two {y : ℕ} (ha0 : 0 < aa S y) (ham : aa S y < S.mult) :
    2 ≤ dd S y := by
  unfold dd
  set g := Nat.gcd S.mult (aa S y) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left (aa S y) S.mult_pos
  have hgdvd : g ∣ S.mult := Nat.gcd_dvd_left _ _
  have hgadv : g ∣ aa S y := Nat.gcd_dvd_right _ _
  have hg_le_a : g ≤ aa S y := Nat.le_of_dvd ha0 hgadv
  have hg_lt_m : g < S.mult := lt_of_le_of_lt hg_le_a ham
  have hm_eq : S.mult = g * (S.mult / g) := (Nat.mul_div_cancel' hgdvd).symm
  have : g * 1 < g * (S.mult / g) := by
    rw [← hm_eq, Nat.mul_one]
    exact hg_lt_m
  have hlt : 1 < S.mult / g := Nat.lt_of_mul_lt_mul_left this
  omega

/-- `m` divides `d * y`. -/
lemma mult_dvd_dd_mul_y (S : NS) (y : ℕ) : S.mult ∣ dd S y * y := by
  set g := Nat.gcd S.mult (aa S y) with hg
  have hgdvd : g ∣ S.mult := Nat.gcd_dvd_left _ _
  have hgadv : g ∣ aa S y := Nat.gcd_dvd_right _ _
  obtain ⟨a', ha'⟩ := hgadv
  have hm_eq : S.mult = g * dd S y := by
    unfold dd
    exact (Nat.mul_div_cancel' hgdvd).symm
  refine ⟨kap S y * dd S y + a', ?_⟩
  have hy := y_decomp S y
  calc dd S y * y
      = dd S y * (kap S y * S.mult + aa S y) :=
        congrArg (fun t => dd S y * t) hy
    _ = dd S y * (kap S y * (g * dd S y) + g * a') := by rw [ha', hm_eq]
    _ = g * (dd S y * (kap S y * dd S y + a')) := by ring
    _ = S.mult * (kap S y * dd S y + a') := by rw [hm_eq]; ring



/-- The admissible exponents `r < d` with `r*y < c + m`. -/
noncomputable def uSet (S : NS) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (dd S y - 1)).filter (fun r => r * y < S.conductor + S.mult)

/-- The largest admissible exponent `u`. -/
noncomputable def uu (S : NS) (y : ℕ) : ℕ :=
  if h : (uSet S y).Nonempty then (uSet S y).max' h else 0

lemma mem_uSet {S : NS} {y r : ℕ} :
    r ∈ uSet S y ↔ 1 ≤ r ∧ r ≤ dd S y - 1 ∧ r * y < S.conductor + S.mult := by
  unfold uSet
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma uSet_nonempty {S : NS} {y : ℕ} (hym : S.mult < y) (hyc : y < S.conductor)
    (hprim : S.IsPrimitive y) : (uSet S y).Nonempty := by
  refine ⟨1, ?_⟩
  rw [mem_uSet]
  have ha0 := aa_pos_of_primitive (S := S) hprim hym
  have ham := aa_lt S y
  have hd := dd_ge_two (S := S) ha0 ham
  refine ⟨le_rfl, by omega, ?_⟩
  omega

lemma uu_mem {S : NS} {y : ℕ} (hym : S.mult < y) (hyc : y < S.conductor)
    (hprim : S.IsPrimitive y) : uu S y ∈ uSet S y := by
  unfold uu
  rw [dif_pos (uSet_nonempty hym hyc hprim)]
  exact Finset.max'_mem _ _

lemma le_uu {S : NS} {y r : ℕ} (hym : S.mult < y) (hyc : y < S.conductor)
    (hprim : S.IsPrimitive y) (hr : r ∈ uSet S y) : r ≤ uu S y := by
  unfold uu
  rw [dif_pos (uSet_nonempty hym hyc hprim)]
  exact Finset.le_max' _ _ hr

lemma uu_props {S : NS} {y : ℕ} (hym : S.mult < y) (hyc : y < S.conductor)
    (hprim : S.IsPrimitive y) :
    1 ≤ uu S y ∧ uu S y ≤ dd S y - 1 ∧ uu S y * y < S.conductor + S.mult :=
  mem_uSet.mp (uu_mem hym hyc hprim)

/-- The level of `r*y` is `κ r + b r` with `b r = (r a + ρ)/m`. -/
noncomputable def bseq (S : NS) (y r : ℕ) : ℕ := (r * aa S y + S.rho) / S.mult

/-- The residue `R r = (r a + ρ) mod m`. -/
noncomputable def Rseq (S : NS) (y r : ℕ) : ℕ := (r * aa S y + S.rho) % S.mult

lemma rho_add_R (S : NS) (y r : ℕ) :
    (r * aa S y + S.rho) % S.mult = Rseq S y r := rfl

lemma div_mod_bseq (S : NS) (y r : ℕ) :
    S.mult * bseq S y r + Rseq S y r = r * aa S y + S.rho := by
  unfold bseq Rseq
  exact Nat.div_add_mod (r * aa S y + S.rho) S.mult

/-- `r*y + ρ = (κ r + b r) m + R r`. -/
lemma mul_y_add_rho (S : NS) (y r : ℕ) :
    r * y + S.rho = (kap S y * r + bseq S y r) * S.mult + Rseq S y r := by
  have hy := y_decomp S y
  have hdiv := div_mod_bseq S y r
  calc r * y + S.rho
      = r * (kap S y * S.mult + aa S y) + S.rho := by
        congr 1; exact congrArg (fun t => r * t) hy
    _ = (r * kap S y) * S.mult + (r * aa S y + S.rho) := by ring
    _ = (r * kap S y) * S.mult + (S.mult * bseq S y r + Rseq S y r) := by rw [hdiv]
    _ = (kap S y * r + bseq S y r) * S.mult + Rseq S y r := by ring

lemma bseq_lt (S : NS) (y r : ℕ) : bseq S y r ≤ (r * aa S y + S.rho) / S.mult := le_rfl

lemma level_eq_j (S : NS) (y r : ℕ) :
    (r * y + S.rho) / S.mult = kap S y * r + bseq S y r := by
  have h := mul_y_add_rho S y r
  have hlt : Rseq S y r < S.mult := Nat.mod_lt _ S.mult_pos
  calc (r * y + S.rho) / S.mult
      = ((kap S y * r + bseq S y r) * S.mult + Rseq S y r) / S.mult := by rw [← h]
    _ = (kap S y * r + bseq S y r) + Rseq S y r / S.mult := by
        rw [Nat.mul_comm (kap S y * r + bseq S y r) S.mult]
        exact Nat.mul_add_div S.mult_pos _ _
    _ = kap S y * r + bseq S y r := by
        rw [Nat.div_eq_of_lt hlt, add_zero]


lemma mul_mem_of_mem (S : NS) {x : ℕ} (hx : x ∈ S) : ∀ r : ℕ, r * x ∈ S := by
  intro r
  induction r with
  | zero => simpa only [Nat.zero_mul] using (show (0 : ℕ) ∈ S from S.zero_mem)
  | succ r ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih hx

/-- If `m ∣ t*y` then `d = m / gcd(m, a)` divides `t`. -/
lemma dd_dvd_of_mult_dvd_mul_y (S : NS) (y t : ℕ) (h : S.mult ∣ t * y) :
    dd S y ∣ t := by
  have hy := y_decomp S y
  have hty : t * y = (t * kap S y) * S.mult + t * aa S y := by
    calc t * y = t * (kap S y * S.mult + aa S y) := congrArg (fun u => t * u) hy
      _ = (t * kap S y) * S.mult + t * aa S y := by ring
  have h2 : S.mult ∣ (t * kap S y) * S.mult := ⟨t * kap S y, by ring⟩
  have hsub := Nat.dvd_sub h h2
  have htaa : S.mult ∣ t * aa S y := by
    have heq : t * y - (t * kap S y) * S.mult = t * aa S y := by omega
    rwa [heq] at hsub
  set g := Nat.gcd S.mult (aa S y) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left (aa S y) S.mult_pos
  have hgdvd : g ∣ S.mult := Nat.gcd_dvd_left _ _
  have hgadv : g ∣ aa S y := Nat.gcd_dvd_right _ _
  obtain ⟨a', ha'⟩ := hgadv
  have hm_eq : S.mult = g * dd S y := by
    unfold dd
    exact (Nat.mul_div_cancel' hgdvd).symm
  have hdvd1 : g * dd S y ∣ t * (g * a') := by
    rw [← hm_eq, ← ha']
    exact htaa
  have hdvd2 : g * dd S y ∣ g * (t * a') := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hdvd1
  have hdvd3 : dd S y ∣ t * a' := Nat.dvd_of_mul_dvd_mul_left hgpos hdvd2
  have hcop : Nat.Coprime (dd S y) a' := by
    have hc := Nat.coprime_div_gcd_div_gcd (m := S.mult) (n := aa S y) hgpos
    have hag : aa S y / g = a' := by
      rw [ha', Nat.mul_div_cancel_left _ hgpos]
    have hcg : Nat.Coprime (S.mult / g) a' := by
      have hc' : Nat.Coprime (S.mult / g) (aa S y / g) := by
        rw [hg]; exact hc
      rwa [hag] at hc'
    simpa [dd, hg] using hcg
  exact hcop.dvd_of_dvd_mul_right hdvd3

/-- The multiples `r*y` for `1 ≤ r ≤ u` are Apéry. -/
lemma mul_y_apery {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    {r : ℕ} (hr1 : 1 ≤ r) (hru : r ≤ uu S y) : r * y ∈ S.apery := by
  have hyS : y ∈ S := hprim.1
  have hryS : r * y ∈ S := mul_mem_of_mem S hyS r
  have hrle : r ≤ dd S y - 1 := by
    have := (uu_props hym hyc hprim).2.1
    omega
  have hruy : r * y < S.conductor + S.mult := by
    have hu := (uu_props hym hyc hprim).2.2
    have : r * y ≤ uu S y * y := Nat.mul_le_mul_right y hru
    omega
  rw [S.mem_apery]
  refine ⟨hryS, ?_⟩
  by_cases hlt : r * y < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    have hylt : r * y - S.mult < S.conductor := by omega
    have hpc := pairComb_of_mem_lt_conductor (y := y) hyP hsub hylt
    rcases hpc with ⟨i, j, heq⟩
    -- r*y = (i+1)*m + j*y
    have hr_eq : r * y = (i + 1) * S.mult + j * y := by
      rw [Nat.add_mul, Nat.one_mul, add_comm] at *
      omega
    have hjle : j ≤ r := by
      by_contra hgt
      have : j ≥ r + 1 := by omega
      have h1 : (r + 1) * y ≤ j * y := Nat.mul_le_mul_right y this
      have h2 : (i + 1) * S.mult ≥ 0 := Nat.zero_le _
      nlinarith [hr_eq, h1, h2, hprim.2.1]
    have hsub_eq : (r - j) * y = (i + 1) * S.mult := by
      have := hr_eq
      have hjmul : j * y ≤ r * y := Nat.mul_le_mul_right y hjle
      rw [Nat.sub_mul]
      omega
    have hdvd_m : S.mult ∣ (r - j) * y := ⟨i + 1, by rw [hsub_eq, Nat.mul_comm]⟩
    have hdvd_d : dd S y ∣ r - j := dd_dvd_of_mult_dvd_mul_y S y (r - j) hdvd_m
    have hpos : 0 < r - j := by
      by_contra h0
      have hzj : r - j = 0 := by omega
      rw [hzj] at hsub_eq
      have hz : (i + 1) * S.mult = 0 := by simpa using hsub_eq.symm
      have : i + 1 = 0 := (Nat.mul_eq_zero.mp hz).resolve_right (Nat.ne_of_gt S.mult_pos)
      omega
    have hle : dd S y ≤ r - j := Nat.le_of_dvd hpos hdvd_d
    omega


/-- Primitives in the top level `I_q` are Apéry (when `m < c`). -/
lemma Plevel_q_apery (hmc : S.mult < S.conductor) {x : ℕ}
    (hx : x ∈ S.Plevel S.q) : x ∈ S.apery := by
  rcases (S.mem_Plevel).1 hx with ⟨hxS, hxlev, hxprimMem⟩
  have hxprim := (S.mem_primitives).1 hxprimMem
  have hxge : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxlev).1
  have hxgt : S.mult < x := lt_of_lt_of_le hmc hxge
  have hxcm : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hxlev).2
  rw [S.mem_apery]
  refine ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hpos : 0 < x - S.mult := by omega
  have hdecomp : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' (le_of_lt hxgt)).symm
  exact hxprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos hdecomp

/-- Every Apéry element is `0`, a top-level primitive, or one of the multiples
`r*y` with `1 ≤ r ≤ u`. -/
lemma apery_cover {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) {z : ℕ} (hz : z ∈ S.apery) :
    z = 0 ∨ z ∈ S.Plevel S.q ∨
      ∃ r, 1 ≤ r ∧ r ≤ uu S y ∧ z = r * y := by
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · have hzS : z ∈ S := ((S.mem_apery).1 hz).1
    have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
    have hzc : z < S.conductor + S.mult := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hz)
    by_cases hPq : z ∈ S.Plevel S.q
    · exact Or.inr (Or.inl hPq)
    · refine Or.inr (Or.inr ?_)
      by_cases hprimz : S.IsPrimitive z
      · have hzltc : z < S.conductor := by
          by_contra hge
          have hlevq : S.inLevel S.q z := (S.inLevel_q_iff).2 ⟨by omega, hzc⟩
          exact hPq ((S.mem_Plevel).2 ⟨hzS, hlevq, (S.mem_primitives).2 hprimz⟩)
        have hzPleft : z ∈ S.Pleft :=
          (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprimz, hzltc⟩
        rw [hyP] at hzPleft
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzPleft
        rcases hzPleft with hzm | hzy
        · exact absurd (hzm ▸ hz) (mult_not_apery_gen S)
        · refine ⟨1, le_rfl, (uu_props hym hyc hprim).1, ?_⟩
          rw [hzy]; ring
      · have hpc := pairComb_of_not_primitive (y := y) hyP hzS hzc hprimz
        rcases hpc with ⟨i, j, heq⟩
        have hzap := (S.mem_apery).1 hz
        have hi0 : i = 0 := by
          by_contra hi
          have hipos : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
          have hsubmem : z - S.mult ∈ S := by
            have hzsub : z - S.mult = (i - 1) * S.mult + j * y := by
              rw [heq]
              cases i with
              | zero => contradiction
              | succ i' =>
                  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
                  omega
            rw [hzsub]
            exact S.add_mem (S.mul_mult_mem (i - 1)) (mul_mem_of_mem S hprim.1 j)
          rcases hzap.2 with hlt | hnot
          · have hle : S.mult ≤ z := S.mult_le hzS hzpos
            omega
          · exact hnot hsubmem
        subst hi0
        have hzj : z = j * y := by simpa using heq
        have hjpos : 0 < j := by
          by_contra hj0
          have hjz : j = 0 := by omega
          rw [hjz, Nat.zero_mul] at hzj
          exact hz0 hzj
        have hjle_d : j ≤ dd S y - 1 := by
          by_contra hgt
          have hge : dd S y ≤ j := by omega
          let j' := j - dd S y
          have hj_eq : j = j' + dd S y := by dsimp [j']; omega
          have hz_eq2 : z = j' * y + dd S y * y := by
            rw [hzj, hj_eq, Nat.add_mul]
          have hzy_mem : j' * y ∈ S := mul_mem_of_mem S hprim.1 j'
          have hmodEq : z % S.mult = (j' * y) % S.mult := by
            obtain ⟨q, hq⟩ := mult_dvd_dd_mul_y S y
            rw [hz_eq2, hq]
            rw [Nat.add_mul_mod_self_left]
          let r : Fin S.mult := ⟨z % S.mult, Nat.mod_lt z S.mult_pos⟩
          have hrep : z = S.aperyRep r := by
            simpa [r] using S.eq_aperyRep_of_mem_apery hz
          have hle := S.aperyRep_le r hzy_mem (by
            show (j' * y) % S.mult = z % S.mult
            exact hmodEq.symm)
          have hd2 : 2 ≤ dd S y :=
            dd_ge_two (aa_pos_of_primitive (S := S) hprim hym) (aa_lt S y)
          have hlt : j' * y < j * y := by
            have hltj : j' < j := by dsimp [j']; omega
            exact Nat.mul_lt_mul_of_pos_right hltj hprim.2.1
          rw [hzj] at hrep
          omega
        have hjle_uu : j ≤ uu S y := by
          apply le_uu hym hyc hprim
          rw [mem_uSet]
          exact ⟨by omega, hjle_d, by rw [← hzj]; exact hzc⟩
        exact ⟨j, hjpos, hjle_uu, hzj⟩


/-- Image of the admissible multiples `r*y`. -/
noncomputable def Mset (S : NS) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (uu S y)).image (fun r => r * y)

lemma mem_Mset {y z : ℕ} :
    z ∈ Mset S y ↔ ∃ r, 1 ≤ r ∧ r ≤ uu S y ∧ z = r * y := by
  unfold Mset
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩; exact ⟨r, h1, h2, rfl⟩
  · rintro ⟨r, h1, h2, rfl⟩; exact ⟨r, ⟨h1, h2⟩, rfl⟩

lemma card_Mset {y : ℕ} (hypos : 0 < y) : (Mset S y).card = uu S y := by
  unfold Mset
  have hinj : Function.Injective (fun r : ℕ => r * y) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hypos hab
  rw [Finset.card_image_of_injective _ hinj]
  simp

lemma zero_not_mem_Mset {y : ℕ} (hypos : 0 < y) : (0 : ℕ) ∉ Mset S y := by
  rw [mem_Mset]
  rintro ⟨r, hr1, -, h0⟩
  have : 0 < r * y := Nat.mul_pos (by omega) hypos
  omega

lemma Plevel_q_pos {x : ℕ} (hx : x ∈ S.Plevel S.q) : 0 < x := by
  have hp := (S.mem_primitives).1 ((S.mem_Plevel).1 hx).2.2
  exact hp.2.1

lemma disjoint_Mset_Plevel (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y) :
    Disjoint (Mset S y) (S.Plevel S.q) := by
  rw [Finset.disjoint_left]
  intro z hzM hzP
  rcases mem_Mset.mp hzM with ⟨r, hr1, hru, rfl⟩
  have hrprim := (S.mem_primitives).1 ((S.mem_Plevel).1 hzP).2.2
  have hzge : S.conductor ≤ r * y := ((S.inLevel_q_iff).1 ((S.mem_Plevel).1 hzP).2.1).1
  have hypos : 0 < y := hprim.2.1
  by_cases hr2 : r = 1
  · subst hr2
    have : y < S.conductor := hyc
    omega
  · have hr2' : 2 ≤ r := by omega
    have h1 : 0 < y := hypos
    have h2 : 0 < (r - 1) * y := Nat.mul_pos (by omega) hypos
    have hdecomp : r * y = y + (r - 1) * y := by
      calc r * y = (1 + (r - 1)) * y := by congr 1; omega
        _ = 1 * y + (r - 1) * y := Nat.add_mul _ _ _
        _ = y + (r - 1) * y := by rw [Nat.one_mul]
    have hyS : y ∈ S := hprim.1
    have h2S : (r - 1) * y ∈ S := mul_mem_of_mem S hyS (r - 1)
    exact hrprim.2.2 y ((r - 1) * y) hyS h2S hypos h2 hdecomp

lemma apery_eq_union {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) :
    S.apery = (Mset S y ∪ {0}) ∪ S.Plevel S.q := by
  ext z
  constructor
  · intro hz
    rcases apery_cover (S := S) hyP hym hyc hprim hmc hz with h0 | hP | hM
    · rw [h0]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 0))
    · exact Finset.mem_union_right _ hP
    · rcases hM with ⟨r, h1, h2, hzr⟩
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (mem_Mset.mpr ⟨r, h1, h2, hzr⟩))
  · intro hz
    rcases Finset.mem_union.mp hz with h1 | hP
    · rcases Finset.mem_union.mp h1 with hM | h0
      · rcases mem_Mset.mp hM with ⟨r, hr1, hru, rfl⟩
        exact mul_y_apery hyP hym hyc hprim hr1 hru
      · rw [Finset.mem_singleton.mp h0]
        exact (S.mem_apery).2 (S.isApery_zero)
    · exact Plevel_q_apery hmc hP

/-- Cardinality decomposition of the Apéry set: `m = 1 + u + p_q`. -/
lemma apery_card_decomp {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) :
    S.mult = 1 + uu S y + S.p S.q := by
  have hypos : 0 < y := hprim.2.1
  have hdisjM0 : Disjoint (Mset S y) ({0} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro z hzM hz0
    simp only [Finset.mem_singleton] at hz0
    subst hz0
    exact zero_not_mem_Mset hypos hzM
  have hdisjP : Disjoint (Mset S y ∪ ({0} : Finset ℕ)) (S.Plevel S.q) := by
    rw [Finset.disjoint_union_left]
    refine ⟨disjoint_Mset_Plevel hyP hym hyc hprim, ?_⟩
    rw [Finset.disjoint_left]
    intro z hz0 hzP
    simp only [Finset.mem_singleton] at hz0
    subst hz0
    exact (Nat.lt_irrefl 0) (Plevel_q_pos hzP)
  have hcard := congrArg Finset.card (apery_eq_union (S := S) hyP hym hyc hprim hmc)
  rw [S.apery_card] at hcard
  have hcardU : ((Mset S y ∪ ({0} : Finset ℕ)) ∪ S.Plevel S.q).card =
      (Mset S y).card + 1 + S.p S.q := by
    rw [Finset.card_union_of_disjoint hdisjP, Finset.card_union_of_disjoint hdisjM0]
    have : (({0} : Finset ℕ)).card = 1 := by simp
    unfold NS.p
    rw [this, card_Mset hypos]
  rw [hcardU, card_Mset hypos] at hcard
  omega

/-- `d_q = u + 1`. -/
lemma dq_eq_uu_add_one {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) :
    S.dq = uu S y + 1 := by
  have hdec := apery_card_decomp (S := S) hyP hym hyc hprim hmc
  have hp := S.p_q_add_dq
  omega


lemma q_ge_two_of_mult_lt_conductor (hmc : S.mult < S.conductor) : 2 ≤ S.q := by
  unfold NS.q
  rw [Nat.le_div_iff_mul_le S.mult_pos]
  omega

lemma j_le_q {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    {r : ℕ} (hr1 : 1 ≤ r) (hru : r ≤ uu S y) :
    kap S y * r + bseq S y r ≤ S.q := by
  have huy := (uu_props hym hyc hprim).2.2
  have hry_lt : r * y < S.conductor + S.mult := by
    have : r * y ≤ uu S y * y := Nat.mul_le_mul_right y hru
    omega
  have hq1 : (S.q + 1) * S.mult = S.conductor + S.mult + S.rho := by
    have h := S.q_succ_mul_sub_rho
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  have hlt : r * y + S.rho < (S.q + 1) * S.mult := by omega
  have hdiv : (r * y + S.rho) / S.mult = kap S y * r + bseq S y r := level_eq_j S y r
  rw [← hdiv]
  have := (Nat.div_lt_iff_lt_mul S.mult_pos).2 hlt
  omega

lemma inLevel_mul_y {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    {r : ℕ} (hr1 : 1 ≤ r) (hru : r ≤ uu S y) :
    S.inLevel (kap S y * r + bseq S y r) (r * y) := by
  have hA := mul_y_apery hyP hym hyc hprim hr1 hru
  rw [inLevel_iff_levelOf hA]
  unfold levelOf
  exact (level_eq_j S y r).symm

lemma zero_not_inLevel {i : ℕ} (hi : 1 ≤ i) : ¬ S.inLevel i 0 := by
  intro h
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  unfold NS.inLevel at h
  have : i * S.mult ≤ S.rho := by omega
  have : S.mult ≤ i * S.mult := by
    simpa using Nat.mul_le_mul_right S.mult hi
  omega

/-- `Xlevel i` for `1 ≤ i < q` consists of the multiples `r*y` with `j_r = i`. -/
lemma Xlevel_eq_image_filter {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) {i : ℕ} (hi1 : 1 ≤ i) (hiq : i < S.q) :
    S.Xlevel i =
      ((Finset.Icc 1 (uu S y)).filter
        (fun r => kap S y * r + bseq S y r = i)).image (fun r => r * y) := by
  ext z
  constructor
  · intro hz
    rw [S.mem_Xlevel] at hz
    rcases hz with ⟨hzAp, hzlev⟩
    rcases apery_cover (S := S) hyP hym hyc hprim hmc hzAp with h0 | hP | hM
    · subst h0
      exact absurd hzlev (zero_not_inLevel hi1)
    · have hqlev : S.inLevel S.q z := ((S.mem_Plevel).1 hP).2.1
      exact absurd (inLevel_unique hzlev hqlev) (by omega)
    · rcases hM with ⟨r, hr1, hru, hzr⟩
      have hlevEq : S.inLevel (kap S y * r + bseq S y r) (r * y) :=
        inLevel_mul_y hyP hym hyc hprim hr1 hru
      have hzlev' : S.inLevel i (r * y) := by rwa [← hzr]
      have hjeq : kap S y * r + bseq S y r = i :=
        inLevel_unique hlevEq hzlev'
      refine Finset.mem_image.mpr ⟨r, ?_, hzr.symm⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hr1, hru⟩, hjeq⟩
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rcases hr with ⟨⟨hr1, hru⟩, hrj⟩
    rw [S.mem_Xlevel]
    refine ⟨mul_y_apery hyP hym hyc hprim hr1 hru, ?_⟩
    rw [← hrj]
    exact inLevel_mul_y hyP hym hyc hprim hr1 hru

/-- The `alpha i` count for `1 ≤ i < q`. -/
lemma alpha_eq_filter_card {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) {i : ℕ} (hi1 : 1 ≤ i) (hiq : i < S.q) :
    S.alpha i =
      ((Finset.Icc 1 (uu S y)).filter
        (fun r => kap S y * r + bseq S y r = i)).card := by
  unfold NS.alpha
  rw [if_pos hiq]
  rw [Xlevel_eq_image_filter hyP hym hyc hprim hmc hi1 hiq]
  have hinj : Function.Injective (fun r : ℕ => r * y) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hprim.2.1 hab
  rw [Finset.card_image_of_injective _ hinj]


lemma j_ge_one {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    {r : ℕ} (hr1 : 1 ≤ r) (hru : r ≤ uu S y) :
    1 ≤ kap S y * r + bseq S y r := by
  by_contra h
  have hj0 : kap S y * r + bseq S y r = 0 := by omega
  have hlev := inLevel_mul_y hyP hym hyc hprim hr1 hru
  rw [hj0] at hlev
  unfold NS.inLevel at hlev
  have hypos : 0 < y := hprim.2.1
  have hge : y ≤ r * y := by
    have : 1 * y ≤ r * y := Nat.mul_le_mul_right y hr1
    simpa using this
  have hup : r * y < 1 * S.mult - S.rho := by simpa using hlev.2
  have hrlt : r * y < S.mult := by
    have := S.rho_lt_mult
    omega
  omega

lemma two_mul_sum_Icc_one (u : ℕ) :
    2 * (∑ r ∈ Finset.Icc 1 u, (r : ℤ)) = (u : ℤ) * ((u : ℤ) + 1) := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ u + 1)]
      push_cast at ih ⊢
      rw [mul_add, ih]
      ring

/-- The exact formula `|L| = q + Σ_{r=1}^u (q - j_r)`. -/
lemma L_card_formula {y : ℕ} (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) :
    S.L.card = S.q + ∑ r ∈ Finset.Icc 1 (uu S y),
      (S.q - (kap S y * r + bseq S y r)) := by
  have hq2 := q_ge_two_of_mult_lt_conductor (S := S) hmc
  let B := Finset.Icc 1 (uu S y)
  let φ : ℕ → ℕ := fun r => kap S y * r + bseq S y r
  have hφB : ∀ r ∈ B, φ r ∈ Finset.Icc 1 S.q := by
    intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨j_ge_one hyP hym hyc hprim hr.1 hr.2,
      j_le_q hyP hym hyc hprim hr.1 hr.2⟩
  have hL := L_card_eq_sum_alpha S hq2
  have hLZ : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q,
        ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hL]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_sub hiq]
  have hsplit : Finset.range S.q = insert 0 (Finset.Icc 1 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 1) := by
    simp
  have hLsplit : (S.L.card : ℤ) =
      (S.q : ℤ) + ∑ i ∈ Finset.Icc 1 (S.q - 1),
        ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hLZ, hsplit, Finset.sum_insert h0not]
    have hα0 := alpha_zero_NS S (by omega : 1 ≤ S.q)
    simp [hα0]
  -- replace `alpha i` by the filter cardinality for `1 ≤ i < q`
  have hstep1 : ∑ i ∈ Finset.Icc 1 (S.q - 1),
        ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) =
      ∑ i ∈ Finset.Icc 1 (S.q - 1),
        ((S.q : ℤ) - (i : ℤ)) *
          (((B.filter (fun r => φ r = i)).card : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [alpha_eq_filter_card hyP hym hyc hprim hmc (by omega) (by omega)]
  -- extend to `Icc 1 q`; the extra `i = q` term vanishes
  have hIcc_split : Finset.Icc 1 S.q =
      Finset.Icc 1 (S.q - 1) ∪ {S.q} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (S.q - 1)) ({S.q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hi hj
    omega
  have hstep2 : ∑ i ∈ Finset.Icc 1 (S.q - 1),
        ((S.q : ℤ) - (i : ℤ)) *
          (((B.filter (fun r => φ r = i)).card : ℕ) : ℤ) =
      ∑ i ∈ Finset.Icc 1 S.q,
        ((S.q : ℤ) - (i : ℤ)) *
          (((B.filter (fun r => φ r = i)).card : ℕ) : ℤ) := by
    rw [hIcc_split, Finset.sum_union hdisj, Finset.sum_singleton]
    ring
  have hfiber := sum_card_fiber (Finset.Icc 1 S.q) B φ
    (fun j : ℕ => (S.q : ℤ) - (j : ℤ)) hφB
  have hLfinal : (S.L.card : ℤ) =
      (S.q : ℤ) + ∑ r ∈ B, ((S.q : ℤ) - (φ r : ℤ)) := by
    rw [hLsplit, hstep1, hstep2]
    rw [← hfiber]
  have hRcast : ((S.q + ∑ r ∈ B, (S.q - φ r) : ℕ) : ℤ) =
      (S.q : ℤ) + ∑ r ∈ B, ((S.q : ℤ) - (φ r : ℤ)) := by
    rw [Nat.cast_add]
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Nat.cast_sub (j_le_q hyP hym hyc hprim hr.1 hr.2)]
  have : (S.L.card : ℤ) = ((S.q + ∑ r ∈ B, (S.q - φ r) : ℕ) : ℤ) := by
    rw [hRcast]; exact hLfinal
  exact_mod_cast this


/-- The exact `W₀` formula:
`W₀ = ρ + (u+1)(q - κ u) - 2 Σ_{r=1}^u b_r`. -/
lemma W0_formula {y : ℕ} (hn : S.Pleft.card = 2)
    (hyP : S.Pleft = {S.mult, y})
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y)
    (hmc : S.mult < S.conductor) :
    S.W0 = (S.rho : ℤ) +
      ((uu S y : ℤ) + 1) * ((S.q : ℤ) - (kap S y : ℤ) * (uu S y : ℤ)) -
      2 * ∑ r ∈ Finset.Icc 1 (uu S y), (bseq S y r : ℤ) := by
  let B := Finset.Icc 1 (uu S y)
  let φ : ℕ → ℕ := fun r => kap S y * r + bseq S y r
  have hL := L_card_formula (S := S) hyP hym hyc hprim hmc
  have hdq := dq_eq_uu_add_one (S := S) hyP hym hyc hprim hmc
  have hLZ : (S.L.card : ℤ) =
      (S.q : ℤ) + ∑ r ∈ B, ((S.q : ℤ) - (φ r : ℤ)) := by
    rw [hL]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Nat.cast_sub (j_le_q hyP hym hyc hprim hr.1 hr.2)]
  have hsum : ∑ r ∈ B, ((S.q : ℤ) - (φ r : ℤ)) =
      (uu S y : ℤ) * (S.q : ℤ) -
        (kap S y : ℤ) * (∑ r ∈ B, (r : ℤ)) -
        ∑ r ∈ B, (bseq S y r : ℤ) := by
    have hterm : ∀ r ∈ B, ((S.q : ℤ) - (φ r : ℤ)) =
        ((S.q : ℤ) - (kap S y : ℤ) * (r : ℤ)) - (bseq S y r : ℤ) := by
      intro r hr; dsimp [φ]; push_cast; ring
    have hBcard : B.card = uu S y := by
      dsimp [B]
      rw [Nat.card_Icc]
      have hu := (uu_props hym hyc hprim).1
      omega
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_const, hBcard]
    rw [← Finset.mul_sum]
    simp [nsmul_eq_mul]
  have hsumIcc := two_mul_sum_Icc_one (uu S y)
  unfold NS.W0
  rw [hn, hdq, hLZ]
  rw [hsum]
  have hBcard : B.card = uu S y := by
    dsimp [B]
    rw [Nat.card_Icc]
    have hu := (uu_props hym hyc hprim).1
    omega
  -- now a polynomial identity in `u`, `q`, `kap`, sums
  dsimp [B] at hsum ⊢
  push_cast at hsumIcc
  push_cast
  nlinarith [hsumIcc, hsum]


/-- Main theorem: every numerical semigroup with `|P ∩ L| = 2` (all profiles)
satisfies `W₀(S) ≥ 0`. -/
theorem n2_general_W0_nonneg (S : NS) (hn : S.Pleft.card = 2) : 0 ≤ S.W0 := by
  obtain ⟨y, hyne, hyP, hym, hyc, hprim⟩ := exists_second_primitive (S := S) hn
  have hmc : S.mult < S.conductor := mult_lt_conductor_of_Pleft_card_two hn
  have W0f := W0_formula (S := S) hn hyP hym hyc hprim hmc
  have hu := uu_props (S := S) (y := y) hym hyc hprim
  have hu1 : 1 ≤ uu S y := hu.1
  have hu_le : uu S y ≤ dd S y - 1 := hu.2.1
  have huy : uu S y * y < S.conductor + S.mult := hu.2.2
  -- `D ≥ b_u`
  have hDbu : (bseq S y (uu S y) : ℤ) ≤
      (S.q : ℤ) - (kap S y : ℤ) * (uu S y : ℤ) := by
    have hj := j_le_q (S := S) hyP hym hyc hprim hu1 le_rfl
    have hjZ : (kap S y : ℤ) * (uu S y : ℤ) +
        (bseq S y (uu S y) : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hj
    linarith
  by_cases hu_eq : uu S y = 1
  · rw [hu_eq] at W0f hDbu
    push_cast at W0f hDbu
    rw [W0f]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hD1 : (0 : ℤ) ≤ (S.q : ℤ) - (kap S y : ℤ) * 1 - (bseq S y 1 : ℤ) := by
      linarith [hDbu]
    have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    nlinarith
  · have hu2 : 2 ≤ uu S y := by omega
    have hd : uu S y < dd S y := by omega
    have hpair := WilfCompletion.pairing_sum_le (m := S.mult) (a := aa S y) (rho := S.rho)
      (u := uu S y) S.mult_pos S.rho_lt_mult (aa_lt S y) hu2 (by simpa [dd] using hd)
    -- the pairing lemma is stated with `b m a rho r = bseq S y r`
    have hdouble : 2 * ∑ r ∈ Finset.Ico 1 (uu S y), bseq S y r =
        ∑ r ∈ Finset.Ico 1 (uu S y), (bseq S y r + bseq S y (uu S y - r)) := by
      have hrefl : ∑ r ∈ Finset.Ico 1 (uu S y), bseq S y (uu S y - r) =
          ∑ r ∈ Finset.Ico 1 (uu S y), bseq S y r := by
        have h := Finset.sum_Ico_reflect (fun r => bseq S y r) 1
          (m := uu S y) (n := uu S y) (by omega)
        simpa using h
      rw [Finset.sum_add_distrib, hrefl]
      ring
    have hbound_nat : 2 * ∑ r ∈ Finset.Ico 1 (uu S y), bseq S y r ≤
        (uu S y - 1) * bseq S y (uu S y) + S.rho := by
      rw [hdouble]
      exact hpair
    have hIcoIcc : Finset.Ico 1 (uu S y) = Finset.Icc 1 (uu S y - 1) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hboundZ : 2 * (∑ r ∈ Finset.Icc 1 (uu S y - 1), (bseq S y r : ℤ)) ≤
        ((uu S y : ℤ) - 1) * (bseq S y (uu S y) : ℤ) + (S.rho : ℤ) := by
      rw [← hIcoIcc]
      have hcast : ((2 * ∑ r ∈ Finset.Ico 1 (uu S y), bseq S y r : ℕ) : ℤ) ≤
          (((uu S y - 1) * bseq S y (uu S y) + S.rho : ℕ) : ℤ) := by
        exact_mod_cast hbound_nat
      have hsub : ((uu S y - 1 : ℕ) : ℤ) = (uu S y : ℤ) - 1 := Nat.cast_sub hu1
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    have hsplit : ∑ r ∈ Finset.Icc 1 (uu S y), (bseq S y r : ℤ) =
        (∑ r ∈ Finset.Icc 1 (uu S y - 1), (bseq S y r : ℤ)) +
          (bseq S y (uu S y) : ℤ) := by
      have h := Finset.sum_Icc_succ_top (a := 1) (b := uu S y - 1)
        (by omega : 1 ≤ uu S y - 1 + 1) (fun r => (bseq S y r : ℤ))
      have hb : uu S y - 1 + 1 = uu S y := by omega
      simpa [hb] using h
    rw [W0f, hsplit]
    -- reduce to `(u+1)(D - b_u) ≥ 0`
    have hu1Z : (1 : ℤ) ≤ (uu S y : ℤ) := by exact_mod_cast hu1
    have hnonneg : 0 ≤ ((uu S y : ℤ) + 1) *
        ((S.q : ℤ) - (kap S y : ℤ) * (uu S y : ℤ) - (bseq S y (uu S y) : ℤ)) := by
      apply mul_nonneg
      · linarith
      · linarith
    have hkey : 2 * (∑ r ∈ Finset.Icc 1 (uu S y - 1), (bseq S y r : ℤ)) +
        2 * (bseq S y (uu S y) : ℤ) ≤
        ((uu S y : ℤ) + 1) * (bseq S y (uu S y) : ℤ) + (S.rho : ℤ) := by
      nlinarith [hboundZ, hu1Z]
    linarith


#print axioms n2_general_W0_nonneg

/-- `n = 2` gives `W ≥ 0` on the `NS` base. -/
theorem n2_general_W_nonneg (S : NS) (hn : S.Pleft.card = 2) : 0 ≤ S.W :=
  NumericalSemigroup.FinalConditional.W_nonneg_of_W0_nonneg S (n2_general_W0_nonneg S hn)

/-- The top additive submonoid has empty left-primitive set. -/
lemma Pleft_top_eq_empty : TauCetiPath.Pleft (⊤ : AddSubmonoid ℕ) = ∅ := by
  ext x
  simp only [TauCetiPath.Pleft, Finset.mem_filter]
  constructor
  · rintro ⟨-, hxlt⟩
    have hc : TauCetiPath.conductor (⊤ : AddSubmonoid ℕ) = 0 :=
      AddSubmonoid.numericalConductor_top
    omega
  · intro h
    exact absurd h (Finset.notMem_empty x)

/-- `n = 2` gives `W₀ ≥ 0` on the TauCeti `AddSubmonoid ℕ` base. -/
theorem n2_general_W0_nonneg_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hn : (TauCetiPath.Pleft S).card = 2) : 0 ≤ TauCetiPath.W0 S := by
  have hproper : S ≠ ⊤ := by
    intro htop
    rw [htop, Pleft_top_eq_empty] at hn
    simp at hn
  let T := TauCetiPath.toNS S hS hproper
  have hnT : T.Pleft.card = 2 := by
    rw [TauCetiPath.Pleft_toNS]
    exact hn
  have h := n2_general_W0_nonneg T hnT
  rwa [TauCetiPath.W0_toNS] at h

/-- `n = 2` gives `W ≥ 0` on the TauCeti `AddSubmonoid ℕ` base. -/
theorem n2_general_W_nonneg_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hn : (TauCetiPath.Pleft S).card = 2) : 0 ≤ TauCetiPath.W S := by
  have hproper : S ≠ ⊤ := by
    intro htop
    rw [htop, Pleft_top_eq_empty] at hn
    simp at hn
  let T := TauCetiPath.toNS S hS hproper
  have hnT : T.Pleft.card = 2 := by
    rw [TauCetiPath.Pleft_toNS]
    exact hn
  have h := n2_general_W_nonneg T hnT
  rwa [NumericalSemigroup.FinalConditional.W_toNS S hS hproper] at h

/-- The completion inequality holds automatically for every `n = 2` semigroup. -/
theorem completion_inequality_n2_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hn : (TauCetiPath.Pleft S).card = 2) :
    TauCetiPath.W0 S < 0 →
      ((TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ))) ≥ -TauCetiPath.W0 S := by
  intro hlt
  have h := n2_general_W0_nonneg_tauCeti S hS hn
  linarith

/-- The completion inequality on the `NS` base holds automatically for `n = 2`. -/
theorem completion_inequality_n2_NS (S : NS) (hn : S.Pleft.card = 2) :
    S.W0 < 0 →
      ((S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ))) ≥ -S.W0 := by
  intro hlt
  have h := n2_general_W0_nonneg S hn
  linarith

/-- **Final conditional theorem, with the `n = 2` case eliminated**:
`CompletionInequality` is only needed for semigroups with `|P ∩ L| ≠ 2`. -/
theorem wilf_nonneg_of_completion_all_but_n2 (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup)
    (hcomp : (TauCetiPath.Pleft S).card ≠ 2 → TauCetiPath.W0 S < 0 →
      (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) ≥ -TauCetiPath.W0 S) :
    0 ≤ TauCetiPath.W S := by
  by_cases hn : (TauCetiPath.Pleft S).card = 2
  · exact n2_general_W_nonneg_tauCeti S hS hn
  · exact NumericalSemigroup.FinalConditional.wilf_nonneg_of_completion_tauCeti_all S hS
      (fun hlt => hcomp hn hlt)

/-- The same elimination of `n = 2` on the project `NS` base. -/
theorem wilf_nonneg_of_completion_all_but_n2_NS (S : NS)
    (hcomp : S.Pleft.card ≠ 2 → S.W0 < 0 →
      ((S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ))) ≥ -S.W0) :
    0 ≤ S.W := by
  by_cases hn : S.Pleft.card = 2
  · exact n2_general_W_nonneg S hn
  · exact NumericalSemigroup.FinalConditional.wilf_nonneg_of_completion S
      (fun hlt => hcomp hn hlt)

#print axioms n2_general_W_nonneg
#print axioms n2_general_W0_nonneg_tauCeti
#print axioms n2_general_W_nonneg_tauCeti
#print axioms completion_inequality_n2_tauCeti
#print axioms completion_inequality_n2_NS
#print axioms wilf_nonneg_of_completion_all_but_n2
#print axioms wilf_nonneg_of_completion_all_but_n2_NS


/-- Helper: if `P ∩ L` is nonempty then `m ∈ P ∩ L`. -/
lemma mult_mem_Pleft_of_pos_card (hn : 0 < S.Pleft.card) : S.mult ∈ S.Pleft := by
  have hne : S.Pleft.Nonempty := Finset.card_pos.mp hn
  obtain ⟨x, hx⟩ := hne
  have hx' := (S.mem_Pleft).1 hx
  have hxprim := (S.mem_primitives).1 hx'.1
  have hxge : S.mult ≤ x := S.mult_le hxprim.1 hxprim.2.1
  have hmc : S.mult < S.conductor := lt_of_le_of_lt hxge hx'.2
  exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (mult_isPrimitive_gen S), hmc⟩

lemma list_sum_eq_length_mul {l : List ℕ} {m : ℕ} (h : ∀ p ∈ l, p = m) :
    l.sum = l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : a = m := h a (by simp)
      have ht : ∀ p ∈ t, p = m := fun p hp => h p (by simp [hp])
      rw [List.sum_cons, ih ht, ha, List.length_cons, Nat.add_mul, Nat.one_mul, add_comm]

/-- If `P ∩ L = {m}`, every `S`-element below the conductor is a multiple of `m`. -/
lemma mult_dvd_of_mem_lt_conductor_single (hPeq : S.Pleft = {S.mult})
    {x : ℕ} (hx : x ∈ S) (hxc : x < S.conductor) : S.mult ∣ x := by
  obtain ⟨l, hlprim, hlsum⟩ := exists_list_primitives S hx
  have hmem : ∀ p ∈ l, p = S.mult := by
    intro p hp
    have hpprim : S.IsPrimitive p := hlprim p hp
    have hple : p ≤ l.sum := list_le_sum_of_mem hp
    have hpc : p < S.conductor := by omega
    have hpP : p ∈ S.Pleft := (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpprim, hpc⟩
    rw [hPeq] at hpP
    simpa using hpP
  have hsum : l.sum = l.length * S.mult := list_sum_eq_length_mul hmem
  rw [← hlsum, hsum]
  exact ⟨l.length, Nat.mul_comm _ _⟩

/-- If `P ∩ L = {m}` and `1 ≤ i < q`, then `α_i = 0`. -/
lemma alpha_eq_zero_single (hPeq : S.Pleft = {S.mult}) (hmc : S.mult < S.conductor)
    {i : ℕ} (hi1 : 1 ≤ i) (hiq : i < S.q) : S.alpha i = 0 := by
  unfold NS.alpha
  rw [if_pos hiq]
  have hempty : S.Xlevel i = ∅ := by
    ext z
    simp only [Finset.notMem_empty, iff_false]
    intro hz
    rw [S.mem_Xlevel] at hz
    rcases hz with ⟨hzAp, hzlev⟩
    have hzltc : z < S.conductor := by
      have hup := hzlev.2
      have hcle : (i + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho := by
        apply Nat.sub_le_sub_right
        exact Nat.mul_le_mul_right S.mult (by omega)
      rw [S.conductor_eq_q_mul_sub_rho]
      omega
    have hzS : z ∈ S := ((S.mem_apery).1 hzAp).1
    have hzpos : 0 < z := by
      by_contra h0
      have hz0 : z = 0 := by omega
      subst hz0
      exact zero_not_inLevel hi1 hzlev
    have hdvd : S.mult ∣ z := mult_dvd_of_mem_lt_conductor_single hPeq hzS hzltc
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      have hz0 : z = 0 := by rw [hk, hk0, Nat.mul_zero]
      omega
    have hzge : S.mult ≤ z := by
      rw [hk]
      have : S.mult * 1 ≤ S.mult * k := Nat.mul_le_mul_left S.mult hkpos
      simpa using this
    have hzAp' : S.IsApery z := (S.mem_apery).1 hzAp
    rcases hzAp'.2 with hlt | hnot
    · omega
    · apply hnot
      have hsub : z - S.mult = (k - 1) * S.mult := by
        rw [hk]
        cases k with
        | zero => contradiction
        | succ k' =>
            rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.succ_sub_one]
            ring
      rw [hsub]
      exact S.mul_mult_mem (k - 1)
  rw [hempty]
  simp

/-- If `P ∩ L = {m}` then `|L| = q`. -/
lemma L_card_eq_q_single (hPeq : S.Pleft = {S.mult}) (hmc : S.mult < S.conductor) :
    S.L.card = S.q := by
  have hq2 := q_ge_two_of_mult_lt_conductor (S := S) hmc
  rw [L_card_eq_sum_alpha S hq2]
  have hzero : ∀ i ∈ Finset.range S.q, i ≠ 0 → (S.q - i) * S.alpha i = 0 := by
    intro i hi hi0
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
    have hiq : i < S.q := Finset.mem_range.mp hi
    rw [alpha_eq_zero_single hPeq hmc hi1 hiq, Nat.mul_zero]
  rw [Finset.sum_eq_single 0]
  · have h0 := alpha_zero_NS S (by omega : 1 ≤ S.q)
    simp [h0]
  · intro i hi hi0
    exact hzero i hi hi0
  · intro hnot
    exact absurd S.q_pos (by simpa using hnot)

/-- If `P ∩ L = {m}` then `D_q = {q m}` and `d_q = 1`. -/
lemma Dq_eq_single_and_dq (hPeq : S.Pleft = {S.mult}) (hmc : S.mult < S.conductor) :
    S.Dq = {S.q * S.mult} ∧ S.dq = 1 := by
  have hq2 := q_ge_two_of_mult_lt_conductor (S := S) hmc
  have hqpos : 0 < S.q := S.q_pos
  have hDq : S.Dq = {S.q * S.mult} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      rw [S.mem_Dq] at hx
      rcases hx with ⟨hxS, hxlev, hxnp⟩
      have hxge : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxlev).1
      have hxcm : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hxlev).2
      have hxgt : S.mult < x := lt_of_lt_of_le hmc hxge
      have hxpos : 0 < x := by omega
      have hxnp' : ¬ S.IsPrimitive x := fun hp => hxnp ((S.mem_primitives).2 hp)
      have hdec : ∃ u v, u ∈ S ∧ v ∈ S ∧ 0 < u ∧ 0 < v ∧ x = u + v := by
        by_contra h
        apply hxnp'
        refine ⟨hxS, hxpos, ?_⟩
        intro u v hu hv hupos hvpos hxy
        exact h ⟨u, v, hu, hv, hupos, hvpos, hxy⟩
      rcases hdec with ⟨u, v, huS, hvS, hupos, hvpos, hxeq⟩
      have hu_lt : u < S.conductor := by
        by_contra hge
        have hvge : S.mult ≤ v := S.mult_le hvS hvpos
        omega
      have hv_lt : v < S.conductor := by
        by_contra hge
        have huge : S.mult ≤ u := S.mult_le huS hupos
        omega
      have hud : S.mult ∣ u := mult_dvd_of_mem_lt_conductor_single hPeq huS hu_lt
      have hvd : S.mult ∣ v := mult_dvd_of_mem_lt_conductor_single hPeq hvS hv_lt
      obtain ⟨a, ha⟩ := hud
      obtain ⟨b, hb⟩ := hvd
      have hxmul : S.mult ∣ x := by
        rw [hxeq]
        exact ⟨a + b, by rw [ha, hb, Nat.mul_add]⟩
      obtain ⟨k, hk⟩ := hxmul
      have hk_eq : k = S.q := by
        have hlow0 : S.q * S.mult - S.rho ≤ S.mult * k := by
          have h := hxlev.1
          rwa [hk] at h
        have hup0 : S.mult * k < (S.q + 1) * S.mult - S.rho := by
          have h := hxlev.2
          rwa [hk] at h
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        have h1 : S.q ≤ k := by
          by_contra hlt
          have hkq : k ≤ S.q - 1 := by omega
          have hkm : S.mult * k ≤ S.mult * (S.q - 1) := Nat.mul_le_mul_left S.mult hkq
          have hsub : S.mult * (S.q - 1) = S.q * S.mult - S.mult := by
            rw [Nat.mul_sub_one, Nat.mul_comm S.mult S.q]
          omega
        have h2 : k ≤ S.q := by
          by_contra hgt
          have hkq : S.q + 1 ≤ k := by omega
          have hkm : S.mult * (S.q + 1) ≤ S.mult * k := Nat.mul_le_mul_left S.mult hkq
          have hsub : S.mult * (S.q + 1) = (S.q + 1) * S.mult := Nat.mul_comm _ _
          omega
        omega
      rw [hk, hk_eq, Nat.mul_comm]
    · intro hx
      subst hx
      rw [S.mem_Dq]
      have hmem : S.q * S.mult ∈ S := S.mul_mult_mem S.q
      refine ⟨hmem, ?_, ?_⟩
      · refine (S.inLevel_q_iff).2 ⟨S.conductor_le_q_mul, ?_⟩
        have h := S.q_succ_mul_sub_rho
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        have he : (S.q + 1) * S.mult - S.rho =
            S.q * S.mult + (S.mult - S.rho) := by
          rw [Nat.succ_mul]
          omega
        have hpos : 0 < S.mult - S.rho := Nat.sub_pos_of_lt hr
        rw [← h, he]
        omega
      · intro hmemP
        have hprim : S.IsPrimitive (S.q * S.mult) := (S.mem_primitives).1 hmemP
        have h1 : 0 < S.mult := S.mult_pos
        have h2 : 0 < (S.q - 1) * S.mult := by
          have hq1 : 1 ≤ S.q - 1 := by omega
          exact Nat.mul_pos hq1 h1
        have hdecomp : S.q * S.mult = S.mult + (S.q - 1) * S.mult := by
          calc S.q * S.mult = (1 + (S.q - 1)) * S.mult := by congr 1; omega
            _ = 1 * S.mult + (S.q - 1) * S.mult := Nat.add_mul _ _ _
            _ = S.mult + (S.q - 1) * S.mult := by rw [Nat.one_mul]
        exact hprim.2.2 S.mult ((S.q - 1) * S.mult) S.mult_mem
          (S.mul_mult_mem (S.q - 1)) h1 h2 hdecomp
  refine ⟨hDq, ?_⟩
  unfold NS.dq
  rw [hDq]
  simp

/-- `n = 1`: every semigroup with `|P ∩ L| = 1` has `W₀(S) = ρ ≥ 0`. -/
theorem n1_W0_eq_rho (S : NS) (hn : S.Pleft.card = 1) : S.W0 = (S.rho : ℤ) := by
  have hpos : 0 < S.Pleft.card := by omega
  have hm := mult_mem_Pleft_of_pos_card (S := S) hpos
  have hPeq : S.Pleft = {S.mult} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn
    have ha_eq : a = S.mult := by
      have hm' : S.mult ∈ ({a} : Finset ℕ) := by rwa [← ha]
      have hma : S.mult = a := by simpa using hm'
      exact hma.symm
    rw [ha, ha_eq]
  have hmc : S.mult < S.conductor := ((S.mem_Pleft).1 hm).2
  have hL := L_card_eq_q_single hPeq hmc
  have hD := Dq_eq_single_and_dq hPeq hmc
  unfold NS.W0
  rw [hn, hL, hD.2]
  have hqpos := S.q_pos
  push_cast
  ring

/-- `n = 1`: unconditional `W ≥ 0` (and `W₀ = ρ ≥ 0`). -/
theorem n1_general_W0_nonneg (S : NS) (hn : S.Pleft.card = 1) : 0 ≤ S.W0 := by
  rw [n1_W0_eq_rho S hn]
  positivity


/-- `n = 0`: `P ∩ L = ∅` forces `S = {0} ∪ [m,∞)`, `W₀ = W = 0`. -/
theorem n0_W0_eq_zero (S : NS) (hn : S.Pleft.card = 0) : S.W0 = 0 := by
  have hempty : S.Pleft = ∅ := Finset.card_eq_zero.mp hn
  have hmc : ¬ S.mult < S.conductor := by
    intro hlt
    have hm : S.mult ∈ S.Pleft :=
      (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (mult_isPrimitive_gen S), hlt⟩
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm
  have hcm : S.conductor ≤ S.mult := le_of_not_gt hmc
  have hmc_le : S.mult ≤ S.conductor := by
    have hcpos : 0 < S.conductor := S.conductor_pos
    exact S.mult_le S.conductor_mem hcpos
  have hceq : S.conductor = S.mult := le_antisymm hcm hmc_le
  have hq1 : S.q = 1 := by
    unfold NS.q
    rw [hceq]
    have hm : 0 < S.mult := S.mult_pos
    have hlt : S.mult + S.mult - 1 < 2 * S.mult := by omega
    have hle : S.mult ≤ S.mult + S.mult - 1 := by omega
    have hge1 : 1 ≤ (S.mult + S.mult - 1) / S.mult := by
      rw [Nat.le_div_iff_mul_le hm]
      omega
    have hlt2 : (S.mult + S.mult - 1) / S.mult < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    omega
  have hL : S.L = {0} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      rw [S.mem_L] at hx
      by_contra hx0
      have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hxge : S.mult ≤ x := S.mult_le hx.1 hxpos
      omega
    · intro hx
      subst hx
      exact (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩
  have hDq : S.Dq = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    rw [S.mem_Dq] at hx
    rcases hx with ⟨hxS, hxlev, hxnp⟩
    have hxge : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxlev).1
    have hxcm : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hxlev).2
    have hxpos : 0 < x := by omega
    have hxprim : S.IsPrimitive x := by
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hypos hzpos hxy
      have hyge : S.mult ≤ y := S.mult_le hy hypos
      have hzge : S.mult ≤ z := S.mult_le hz hzpos
      omega
    exact hxnp ((S.mem_primitives).2 hxprim)
  have hdq : S.dq = 0 := by
    unfold NS.dq
    rw [hDq]
    simp
  have hrho : S.rho = 0 := by
    unfold NS.rho
    rw [hq1, hceq]
    simp
  unfold NS.W0
  rw [hn, hL, hdq, hrho]
  simp


/-- `n ≤ 1`: `W₀ ≥ 0` unconditionally on the `NS` base. -/
theorem n_le_one_W0_nonneg (S : NS) (hn : S.Pleft.card ≤ 1) : 0 ≤ S.W0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h0 | h1
  · rw [n0_W0_eq_zero S h0]
  · exact n1_general_W0_nonneg S h1

/-- `n ≤ 1`: `W ≥ 0` unconditionally on the `NS` base. -/
theorem n_le_one_W_nonneg (S : NS) (hn : S.Pleft.card ≤ 1) : 0 ≤ S.W :=
  NumericalSemigroup.FinalConditional.W_nonneg_of_W0_nonneg S (n_le_one_W0_nonneg S hn)

/-- `n ≤ 1` on proper TauCeti semigroups gives `W₀ ≥ 0`. -/
theorem n_le_one_W0_nonneg_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (hn : (TauCetiPath.Pleft S).card ≤ 1) :
    0 ≤ TauCetiPath.W0 S := by
  let T := TauCetiPath.toNS S hS hproper
  have hnT : T.Pleft.card ≤ 1 := by
    rw [TauCetiPath.Pleft_toNS]
    exact hn
  have h := n_le_one_W0_nonneg T hnT
  rwa [TauCetiPath.W0_toNS] at h

/-- **Final conditional theorem, with `n ≤ 2` eliminated**: only
semigroups with `|P ∩ L| ≥ 3` need the completion inequality. -/
theorem wilf_nonneg_of_completion_ge_three (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup)
    (hcomp : 3 ≤ (TauCetiPath.Pleft S).card → TauCetiPath.W0 S < 0 →
      (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) ≥ -TauCetiPath.W0 S) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    rw [NumericalSemigroup.FinalConditional.W_top]
  · by_cases hle1 : (TauCetiPath.Pleft S).card ≤ 1
    · let T := TauCetiPath.toNS S hS htop
      have hnT : T.Pleft.card ≤ 1 := by
        rw [TauCetiPath.Pleft_toNS]; exact hle1
      have hW0 := n_le_one_W0_nonneg T hnT
      have hW := NumericalSemigroup.FinalConditional.W_nonneg_of_W0_nonneg T hW0
      rwa [NumericalSemigroup.FinalConditional.W_toNS S hS htop] at hW
    · by_cases h2 : (TauCetiPath.Pleft S).card = 2
      · exact n2_general_W_nonneg_tauCeti S hS h2
      · have hge : 3 ≤ (TauCetiPath.Pleft S).card := by omega
        exact NumericalSemigroup.FinalConditional.wilf_nonneg_of_completion_tauCeti_all S hS
          (fun hlt => hcomp hge hlt)

/-- The same `n ≤ 2` elimination on the project `NS` base. -/
theorem wilf_nonneg_of_completion_ge_three_NS (S : NS)
    (hcomp : 3 ≤ S.Pleft.card → S.W0 < 0 →
      ((S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ))) ≥ -S.W0) :
    0 ≤ S.W := by
  by_cases hle1 : S.Pleft.card ≤ 1
  · exact n_le_one_W_nonneg S hle1
  · by_cases h2 : S.Pleft.card = 2
    · exact n2_general_W_nonneg S h2
    · have hge : 3 ≤ S.Pleft.card := by omega
      exact NumericalSemigroup.FinalConditional.wilf_nonneg_of_completion S
        (fun hlt => hcomp hge hlt)

#print axioms n_le_one_W0_nonneg
#print axioms n_le_one_W_nonneg
#print axioms n_le_one_W0_nonneg_tauCeti
#print axioms wilf_nonneg_of_completion_ge_three
#print axioms wilf_nonneg_of_completion_ge_three_NS

#print axioms n1_W0_eq_rho
#print axioms n1_general_W0_nonneg
#print axioms n0_W0_eq_zero

end N2General
end NumericalSemigroup

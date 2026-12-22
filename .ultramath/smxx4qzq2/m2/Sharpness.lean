import Exclusion
import Mathlib

/-!
# Sharp boundary of the dominance-failing partner bound

Extends Lemma 3.2.6 from `Δ ≤ 2q+1` to `Δ ≤ 2q+2`: for q ≥ 41 and
dominance failing, the partner bound is at most 15.  The arithmetic
tuples `(A1,A2,σ) = (2,2,6)` and `(2,6,10)` attain 15 (formal sharpness;
not claimed realisable).  Combined with `Exclusion.lean` (bound ≤ 13 for
`Δ ≤ 2q+1`), this identifies `Δ = 2q+2` (i.e. `|L| = 3q+2`) as the sharp
boundary at which the partner bound first reaches 14.
-/

namespace PartnerBound

open CarryKunz
open scoped BigOperators

variable {m q rho : ℕ} {x : ℕ → ℕ}

lemma sigma_relation_delta2 (h : Admissible m q rho x)
    (hDelta : Delta m q rho x ≤ 2 * q + 2) :
    (Lset m q rho x).card * q + sigmaSum m q rho x ≤
      (∑ u ∈ Lset m q rho x, Acoef m rho x u) + 2 * q + 2 := by
  have hsplit := Delta_eq_sum_L_add_sigma h
  have hsumL := sum_L_deficit_eq h
  have hSAle := sum_L_Acoef_le_card_mul_q h
  omega

/-- Polynomial inequality for the two-floor estimate with `σ ≤ u+v+4`. -/
lemma two_floor_poly_delta2 (u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 2 * u + 3) :
    (u + v + 4) * (u + v) ≤ 12 * u * v := by
  set w := v - u with hw
  have hv_eq : v = u + w := by omega
  have hw_le : w ≤ u + 3 := by omega
  rw [hv_eq]
  have hE0 : (0 : ℤ) ≤ 8 * (u : ℤ) ^ 2 - 8 * (u : ℤ) := by
    have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (u : ℤ)) (by linarith : (0 : ℤ) ≤ (u : ℤ) - 1)]
  have hEW : (0 : ℤ) ≤
      8 * (u : ℤ) ^ 2 + 8 * (u : ℤ) * ((u : ℤ) + 3) -
        ((u : ℤ) + 3) ^ 2 - 8 * (u : ℤ) - 4 * ((u : ℤ) + 3) := by
    have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (u : ℤ) - 1)
      (by linarith : (0 : ℤ) ≤ 5 * (u : ℤ) + 7)]
  have hwZ0 : (0 : ℤ) ≤ (w : ℤ) := by positivity
  have hwZle : (w : ℤ) ≤ (u : ℤ) + 3 := by exact_mod_cast hw_le
  have hconcat : (((u : ℤ) + 3) - (w : ℤ)) * (8 * (u : ℤ) ^ 2 - 8 * (u : ℤ)) +
      (w : ℤ) * (8 * (u : ℤ) ^ 2 + 8 * (u : ℤ) * ((u : ℤ) + 3) -
        ((u : ℤ) + 3) ^ 2 - 8 * (u : ℤ) - 4 * ((u : ℤ) + 3)) +
      ((u : ℤ) + 3) * (w : ℤ) * (((u : ℤ) + 3) - (w : ℤ)) =
      ((u : ℤ) + 3) * (12 * (u : ℤ) * ((u : ℤ) + (w : ℤ)) -
        (2 * (u : ℤ) + (w : ℤ) + 4) * (2 * (u : ℤ) + (w : ℤ))) := by
    ring
  have hEw : (0 : ℤ) ≤ 12 * (u : ℤ) * ((u : ℤ) + (w : ℤ)) -
      (2 * (u : ℤ) + (w : ℤ) + 4) * (2 * (u : ℤ) + (w : ℤ)) := by
    have h1 : 0 ≤ (((u : ℤ) + 3) - (w : ℤ)) * (8 * (u : ℤ) ^ 2 - 8 * (u : ℤ)) :=
      mul_nonneg (by linarith) hE0
    have h2 : 0 ≤ (w : ℤ) * (8 * (u : ℤ) ^ 2 + 8 * (u : ℤ) * ((u : ℤ) + 3) -
        ((u : ℤ) + 3) ^ 2 - 8 * (u : ℤ) - 4 * ((u : ℤ) + 3)) :=
      mul_nonneg hwZ0 hEW
    have h3 : 0 ≤ ((u : ℤ) + 3) * (w : ℤ) * (((u : ℤ) + 3) - (w : ℤ)) := by
      have h1' : (0 : ℤ) ≤ ((u : ℤ) + 3) := by linarith
      have h3' : (0 : ℤ) ≤ ((u : ℤ) + 3) - (w : ℤ) := by linarith
      positivity
    have hsum : 0 ≤ (((u : ℤ) + 3) - (w : ℤ)) * (8 * (u : ℤ) ^ 2 - 8 * (u : ℤ)) +
        (w : ℤ) * (8 * (u : ℤ) ^ 2 + 8 * (u : ℤ) * ((u : ℤ) + 3) -
          ((u : ℤ) + 3) ^ 2 - 8 * (u : ℤ) - 4 * ((u : ℤ) + 3)) +
        ((u : ℤ) + 3) * (w : ℤ) * (((u : ℤ) + 3) - (w : ℤ)) := by
      nlinarith
    rw [hconcat] at hsum
    have hWpos : (0 : ℤ) < (u : ℤ) + 3 := by linarith
    nlinarith
  have hgoalZ : (((u + (u + w) + 4) * (u + (u + w)) : ℕ) : ℤ) ≤
      ((12 * u * (u + w) : ℕ) : ℤ) := by
    push_cast
    have huZ : (0 : ℤ) ≤ (u : ℤ) := by positivity
    nlinarith [mul_nonneg huZ hEw]
  exact_mod_cast hgoalZ

/-- Two-floor estimate with `σ ≤ u+v+4`: `⌊σ/u⌋+⌊σ/v⌋ ≤ 12`. -/
lemma two_floor_sum_le_delta2 {u v σ : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 2 * u + 3) (hσ : σ ≤ u + v + 4) :
    σ / u + σ / v ≤ 12 := by
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have h1 : u * (σ / u) ≤ σ := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self σ u
  have h2 : v * (σ / v) ≤ σ := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self σ v
  have hpoly := two_floor_poly_delta2 u v hu huv hv
  have hmul : u * v * (σ / u + σ / v) ≤ (u + v) * (u + v + 4) := by
    have ha : v * (u * (σ / u)) ≤ v * σ := Nat.mul_le_mul_left v h1
    have hb : u * (v * (σ / v)) ≤ u * σ := Nat.mul_le_mul_left u h2
    have hsum : u * v * (σ / u) + u * v * (σ / v) ≤ v * σ + u * σ := by
      have ha' : u * v * (σ / u) = v * (u * (σ / u)) := by ring
      have hb' : u * v * (σ / v) = u * (v * (σ / v)) := by ring
      rw [ha', hb']
      exact Nat.add_le_add ha hb
    have hleft : u * v * (σ / u + σ / v) =
        u * v * (σ / u) + u * v * (σ / v) := by ring
    have hright : v * σ + u * σ = (u + v) * σ := by ring
    have hσ' : (u + v) * σ ≤ (u + v) * (u + v + 4) :=
      Nat.mul_le_mul_left (u + v) hσ
    omega
  have h12 : 12 * (u * v * (σ / u + σ / v)) ≤ 12 * ((u + v) * (u + v + 4)) :=
    Nat.mul_le_mul_left 12 hmul
  have h12' : 12 * ((u + v) * (u + v + 4)) ≤ 144 * u * v := by
    have := two_floor_poly_delta2 u v hu huv hv
    nlinarith
  have hfin : 12 * (σ / u + σ / v) ≤ 144 := by
    have hprod : 12 * (u * v * (σ / u + σ / v)) =
        u * v * (12 * (σ / u + σ / v)) := by ring
    have hchain : u * v * (12 * (σ / u + σ / v)) ≤ 144 * u * v := by
      rw [← hprod]
      exact le_trans h12 h12'
    have hchain' : u * v * (12 * (σ / u + σ / v)) ≤ u * v * 144 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hchain
    exact Nat.le_of_mul_le_mul_left hchain' (Nat.mul_pos hu0 hv0)
  omega

/-- Arithmetic core of the `k=2`, `Δ ≤ 2q+2` partner bound: terms sum ≤12. -/
lemma two_terms_bound_delta2 (A1 A2 σ : ℕ) (hA1pos : 1 ≤ A1)
    (h12 : A1 ≤ A2) (hdom : A2 ≤ 2 * A1 + 2)
    (hσ : σ ≤ A1 + A2 + 2) :
    (if A1 = 1 then σ else σ / (A1 - 1)) +
      (if A2 = 1 then σ else σ / (A2 - 1)) ≤ 12 := by
  by_cases h1 : A1 = 1
  · subst A1
    have hA2le : A2 ≤ 4 := by omega
    by_cases h2 : A2 = 1
    · subst A2
      simp
      omega
    · have hA2ge2 : 2 ≤ A2 := by omega
      rw [if_pos rfl, if_neg h2]
      interval_cases A2
      · simp; omega
      · have hdiv : σ / 2 ≤ 3 := by
          -- σ ≤ 6
          omega
        omega
      · -- A2 = 4
        have hdiv : σ / 3 ≤ 2 :=
          div_le_two_of_lt_three_mul (by norm_num) (by omega)
        omega
  · have h1ge2 : 2 ≤ A1 := by omega
    have h2ge2 : 2 ≤ A2 := le_trans h1ge2 h12
    have h2ne : A2 ≠ 1 := by omega
    rw [if_neg h1, if_neg h2ne]
    have hu : 1 ≤ A1 - 1 := by omega
    have huv : A1 - 1 ≤ A2 - 1 := by omega
    have hv : A2 - 1 ≤ 2 * (A1 - 1) + 3 := by omega
    have hσ' : σ ≤ (A1 - 1) + (A2 - 1) + 4 := by omega
    exact two_floor_sum_le_delta2 hu huv hv hσ'

/-- Case `k = 4` for `Δ ≤ 2q+2`: partner bound at most 10. -/
lemma partnerBound_le_card_four_delta2 (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 2)
    (hk : (Lset m q rho x).card = 4) :
    partnerBound m q rho x ≤ 15 := by
  classical
  set L := Lset m q rho x with hL
  set SA := ∑ u ∈ L, Acoef m rho x u with hSA
  set sig := sigmaSum m q rho x with hsig
  set c := (q + 1) / 2 with hc
  have h2c : 2 * c ≤ q + 1 := by
    rw [hc]
    simpa [Nat.mul_comm] using Nat.mul_div_le (q + 1) 2
  have hSAle : SA ≤ 4 * c := by
    have := sum_L_Acoef_le (m := m) (q := q) (rho := rho) (x := x) h
    rw [hk] at this
    simpa [L, SA, hL, hc] using this
  have hrel0 := sigma_relation_delta2 h hDelta
  have hrel : 4 * q + sig ≤ SA + 2 * q + 2 := by
    simpa [L, SA, sig, hL, hsig, hk] using hrel0
  have hs : sig ≤ 4 := by
    have h4c : 4 * c ≤ 2 * q + 2 := by omega
    omega
  have hSA_low : 2 * q - 2 ≤ SA := by omega
  have hAlarge : ∀ u ∈ L, 6 ≤ Acoef m rho x u := by
    intro u hu
    have herase_card : (L.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu, hk]
    have hsum_erase : ∑ w ∈ L.erase u, Acoef m rho x w ≤ 3 * c := by
      calc ∑ w ∈ L.erase u, Acoef m rho x w
          ≤ ∑ _w ∈ L.erase u, c := by
              apply Finset.sum_le_sum
              intro w hw
              exact Acoef_le_half_div h (Finset.mem_of_mem_erase hw)
        _ = (L.erase u).card * c := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * c := by rw [herase_card]
    have hsplitA : SA = Acoef m rho x u + ∑ w ∈ L.erase u, Acoef m rho x w := by
      dsimp [SA]
      rw [← Finset.sum_erase_add (s := L) (f := fun w => Acoef m rho x w) (a := u) hu]
      exact Nat.add_comm _ _
    rw [hsplitA] at hSA_low
    omega
  have hterms : ∀ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) = 0 := by
    intro u hu
    have hAu := hAlarge u hu
    have hAu6 : 6 ≤ lev m rho x u := by simpa [Acoef] using hAu
    have hAu_ne : lev m rho x u ≠ 1 := by omega
    rw [if_neg hAu_ne]
    apply Nat.div_eq_of_lt
    omega
  have hsumzero : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) = 0 :=
    Finset.sum_eq_zero hterms
  have hsumzero' : ∑ u ∈ Lset m q rho x,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) = 0 := by
    simpa [L, hL] using hsumzero
  unfold partnerBound
  dsimp only
  rw [hsumzero', hk]
  decide

/-- Case `k = 3` for `Δ ≤ 2q+2` (dominance failing): partner bound at most 12. -/
lemma partnerBound_le_card_three_delta2 (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 2)
    (hk : (Lset m q rho x).card = 3)
    (hdom : DominanceFailing m q rho x) :
    partnerBound m q rho x ≤ 15 := by
  classical
  rcases hdom with ⟨u0, hu0, v0, hv0, huv, huv_le, hv_dom, hmin⟩
  set L := Lset m q rho x with hL
  set SA := ∑ u ∈ L, Acoef m rho x u with hSA
  set sig := sigmaSum m q rho x with hsig
  set A1 := Acoef m rho x u0 with hA1
  set c := (q + 1) / 2 with hc
  have h2c : 2 * c ≤ q + 1 := by
    rw [hc]
    simpa [Nat.mul_comm] using Nat.mul_div_le (q + 1) 2
  have hSA_le : SA ≤ 3 * A1 + 2 + c := by
    have := sum_L_le_card_three_dom h hk hu0 hv0 huv hv_dom
    simpa [L, SA, A1, c, hL] using this
  have hrel0 := sigma_relation_delta2 h hDelta
  have hrel : 3 * q + sig ≤ SA + 2 * q + 2 := by
    simpa [L, SA, sig, hL, hsig, hk] using hrel0
  have hA1pos : 1 ≤ A1 := by
    dsimp [A1]
    exact Acoef_pos h hu0
  have hA1_ne_one : A1 ≠ 1 := by
    intro hAone
    have hSAle' : SA ≤ 5 + c := by omega
    have hq_le : q ≤ 7 + c := by omega
    have hc_le : c ≤ (q + 1) / 2 := le_rfl
    omega
  have hA1_ge_two : 2 ≤ A1 := by omega
  set t := A1 - 1 with ht
  have ht_pos : 1 ≤ t := by omega
  have hSA_le_t : SA ≤ 3 * t + 5 + c := by
    have : A1 = t + 1 := by omega
    omega
  have hsig_lt : sig < 3 * t := by
    have hq_sig : q + sig ≤ SA + 2 := by omega
    have hq_sig' : q + sig ≤ 3 * t + 7 + c := by omega
    have hdouble : 2 * (q + sig) ≤ 2 * (3 * t + 7 + c) :=
      Nat.mul_le_mul_left 2 hq_sig'
    have h2c' : 2 * c ≤ q + 1 := h2c
    omega
  have hterms : ∀ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 2 := by
    intro u hu
    have hA_u_ge : A1 ≤ Acoef m rho x u := by
      dsimp [A1]
      exact hmin u (by simpa [L, hL] using hu)
    have hA_u_ge2 : 2 ≤ Acoef m rho x u := le_trans hA1_ge_two hA_u_ge
    have hlev_ne : lev m rho x u ≠ 1 := by
      unfold Acoef at hA_u_ge2
      omega
    rw [if_neg hlev_ne]
    have hAu1_ge_t : t ≤ lev m rho x u - 1 := by
      unfold Acoef at hA_u_ge
      omega
    have hbpos : 0 < lev m rho x u - 1 := by omega
    apply div_le_two_of_lt_three_mul hbpos
    have : 3 * t ≤ 3 * (lev m rho x u - 1) :=
      Nat.mul_le_mul_left 3 hAu1_ge_t
    omega
  have hsum_le : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 6 := by
    calc ∑ u ∈ L, (if lev m rho x u = 1 then sigmaSum m q rho x
          else sigmaSum m q rho x / (lev m rho x u - 1))
        ≤ ∑ _u ∈ L, 2 := by
            apply Finset.sum_le_sum
            intro u hu
            exact hterms u hu
      _ = L.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 6 := by rw [hk]
  have hsum_le' : ∑ u ∈ Lset m q rho x,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 6 := by
    simpa [L, hL] using hsum_le
  unfold partnerBound
  dsimp only
  rw [hk]
  have hchoose : Nat.choose (3 + 1) 2 = 6 := by decide
  rw [hchoose]
  omega

/-- Case `k = 2` for `Δ ≤ 2q+2`: partner bound at most 15. -/
lemma partnerBound_le_card_two_delta2 (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 2)
    (hk : (Lset m q rho x).card = 2)
    (hdom : DominanceFailing m q rho x) :
    partnerBound m q rho x ≤ 15 := by
  classical
  rcases hdom with ⟨u0, hu0, v0, hv0, huv, huv_le, hv_dom, hmin⟩
  set L := Lset m q rho x with hL
  set SA := ∑ u ∈ L, Acoef m rho x u with hSA
  set sig := sigmaSum m q rho x with hsig
  set A1 := Acoef m rho x u0 with hA1
  set A2 := Acoef m rho x v0 with hA2
  have hsumA : SA = A1 + A2 := by
    dsimp [SA, A1, A2]
    exact sum_eq_two_of_card_two L (fun u => Acoef m rho x u) hu0 hv0 huv hk
  have hrel0 := sigma_relation_delta2 h hDelta
  have hrel : 2 * q + sig ≤ SA + 2 * q + 2 := by
    simpa [L, SA, sig, hL, hsig, hk] using hrel0
  have hsig_le : sig ≤ A1 + A2 + 2 := by
    rw [hsumA] at hrel
    omega
  have hA12 : A1 ≤ A2 := by simpa [A1, A2] using huv_le
  have hAdom : A2 ≤ 2 * A1 + 2 := by simpa [A1, A2] using hv_dom
  have hA1pos : 1 ≤ A1 := by
    dsimp [A1]
    exact Acoef_pos h hu0
  have hterms : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) =
      (if A1 = 1 then sig else sig / (A1 - 1)) +
      (if A2 = 1 then sig else sig / (A2 - 1)) := by
    have := sum_eq_two_of_card_two L
      (fun u => if lev m rho x u = 1 then sigmaSum m q rho x
        else sigmaSum m q rho x / (lev m rho x u - 1))
      hu0 hv0 huv hk
    simpa [A1, A2, sig, Acoef] using this
  have hbound_terms := two_terms_bound_delta2 A1 A2 sig hA1pos hA12 hAdom hsig_le
  have hsum_le : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 12 := by
    rw [hterms]
    exact hbound_terms
  have hsum_le' : ∑ u ∈ Lset m q rho x,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 12 := by
    simpa [L, hL] using hsum_le
  unfold partnerBound
  dsimp only
  rw [hk]
  have hchoose : Nat.choose (2 + 1) 2 = 3 := by decide
  rw [hchoose]
  omega

/-- The large-deficit set has cardinality at most 4 also under `Δ ≤ 2q+2`. -/
lemma L_card_le_four_delta2 (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 2) :
    (Lset m q rho x).card ≤ 4 := by
  classical
  by_contra hgt
  have hk5 : 5 ≤ (Lset m q rho x).card := by omega
  have hsum1 : ∑ u ∈ Lset m q rho x, (q - 1) ≤
      ∑ u ∈ Lset m q rho x, (2 * deficit m q rho x u) := by
    apply Finset.sum_le_sum
    intro u hu
    exact ((mem_Lset).mp hu).2.2
  have hsum_const : ∑ u ∈ Lset m q rho x, (q - 1) =
      (Lset m q rho x).card * (q - 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ u ∈ Lset m q rho x, (2 * deficit m q rho x u) =
      2 * ∑ u ∈ Lset m q rho x, deficit m q rho x u := by
    rw [Finset.mul_sum]
  have hsplit := Delta_eq_sum_L_add_sigma h
  have hpart : ∑ u ∈ Lset m q rho x, deficit m q rho x u ≤ Delta m q rho x := by
    omega
  rw [hsum_const, hsum2] at hsum1
  have hkq : 5 * (q - 1) ≤ (Lset m q rho x).card * (q - 1) :=
    Nat.mul_le_mul_right (q - 1) hk5
  have h1 : (Lset m q rho x).card * (q - 1) ≤ 2 * Delta m q rho x :=
    le_trans hsum1 (Nat.mul_le_mul_left 2 hpart)
  have h2 : 5 * (q - 1) ≤ 2 * Delta m q rho x := le_trans hkq h1
  have h3 : 2 * Delta m q rho x ≤ 2 * (2 * q + 2) :=
    Nat.mul_le_mul_left 2 hDelta
  omega

/-- **Sharp partner bound at `Δ ≤ 2q+2`**: for q ≥ 41 and dominance failing,
the partner bound is at most 15. -/
theorem dominance_failing_partnerBound_le_15 (h : Admissible m q rho x)
    (hq : 41 ≤ q) (hDelta : Delta m q rho x ≤ 2 * q + 2)
    (hk2 : 2 ≤ (Lset m q rho x).card)
    (hdom : DominanceFailing m q rho x) :
    partnerBound m q rho x ≤ 15 := by
  have hk4 := L_card_le_four_delta2 h hq hDelta
  have hcases : (Lset m q rho x).card = 2 ∨ (Lset m q rho x).card = 3 ∨
      (Lset m q rho x).card = 4 := by omega
  rcases hcases with hk | hk | hk
  · exact partnerBound_le_card_two_delta2 h hq hDelta hk hdom
  · exact partnerBound_le_card_three_delta2 h hq hDelta hk hdom
  · exact partnerBound_le_card_four_delta2 h hq hDelta hk

/-- **Sharpness**: at `Δ = 2q+2` the formal tuples `(2,2,6)` and `(2,6,10)`
both give partner bound `15`, exceeding the `14` threshold. -/
theorem partnerBound_arithmetic_sharpness :
    (3 + (if (2 : ℕ) = 1 then 6 else 6 / ((2 : ℕ) - 1)) +
        (if (2 : ℕ) = 1 then 6 else 6 / ((2 : ℕ) - 1)) = 15) ∧
    (3 + (if (2 : ℕ) = 1 then 10 else 10 / ((2 : ℕ) - 1)) +
        (if (6 : ℕ) = 1 then 10 else 10 / ((6 : ℕ) - 1)) = 15) := by
  decide

end PartnerBound

import NumericalSemigroup.Q7SmallLists
import NumericalSemigroup.Q7SmallDual

/-!
# Primal feasibility and objective identity for the `q = 7` small-`n` relaxation
-/

set_option maxHeartbeats 800000

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-- The rational `α = ρ/m` of a semigroup. -/
def alphaQ (S : NS) : ℚ := (S.rho : ℚ) / (S.mult : ℚ)

section CellProperties

variable {S : NS} {c : Cell}

lemma cell_ld_Q_pos (hcell : c ∈ cells) : (0 : ℚ) < (c.ld : ℚ) := by
  exact_mod_cast cells_ld_pos c hcell

lemma cell_rd_Q_pos (hcell : c ∈ cells) : (0 : ℚ) < (c.rd : ℚ) := by
  exact_mod_cast cells_rd_pos c hcell

lemma cell_ed_Q_pos (hcell : c ∈ cells) : (0 : ℚ) < (c.ed : ℚ) := by
  exact_mod_cast cells_ed_pos c hcell

lemma mult_Q_pos (S : NS) : (0 : ℚ) < (S.mult : ℚ) := by
  exact_mod_cast S.mult_pos

lemma cell_lam_le_alpha (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult) :
    c.lam ≤ alphaQ S := by
  unfold Cell.lam alphaQ
  have hm := mult_Q_pos S
  have hld := cell_ld_Q_pos hcell
  rw [div_le_div_iff₀ hld hm]
  by_cases hop : c.isOpen
  · have hpair : c.ln * S.mult < S.rho * c.ld ∧ S.rho * c.rd < c.rn * S.mult := by
      unfold Cell.Contains at hc
      rwa [if_pos hop] at hc
    exact_mod_cast (le_of_lt hpair.1 : c.ln * S.mult ≤ S.rho * c.ld)
  · have heq : S.rho * c.ld = c.ln * S.mult := by
      unfold Cell.Contains at hc
      rwa [if_neg hop] at hc
    exact_mod_cast (le_of_eq heq.symm : c.ln * S.mult ≤ S.rho * c.ld)

lemma cell_alpha_le_mu (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult) :
    alphaQ S ≤ c.mu := by
  unfold Cell.mu alphaQ
  have hm := mult_Q_pos S
  have hrd := cell_rd_Q_pos hcell
  rw [div_le_div_iff₀ hm hrd]
  by_cases hop : c.isOpen
  · have hpair : c.ln * S.mult < S.rho * c.ld ∧ S.rho * c.rd < c.rn * S.mult := by
      unfold Cell.Contains at hc
      rwa [if_pos hop] at hc
    exact_mod_cast (le_of_lt hpair.2 : S.rho * c.rd ≤ c.rn * S.mult)
  · have heq : S.rho * c.ld = c.ln * S.mult := by
      unfold Cell.Contains at hc
      rwa [if_neg hop] at hc
    have hpt := cells_point_eq c hcell (by simpa using hop)
    rw [hpt.1, hpt.2]
    exact_mod_cast (le_of_eq heq : S.rho * c.ld ≤ c.ln * S.mult)

lemma cell_open_lam_lt_alpha (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hop : c.isOpen = true) : c.lam < alphaQ S := by
  unfold Cell.lam alphaQ
  have hm := mult_Q_pos S
  have hld := cell_ld_Q_pos hcell
  rw [div_lt_div_iff₀ hld hm]
  have hpair : c.ln * S.mult < S.rho * c.ld ∧ S.rho * c.rd < c.rn * S.mult := by
    unfold Cell.Contains at hc
    rwa [if_pos hop] at hc
  exact_mod_cast hpair.1

lemma cell_point_alpha_eq_lam (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hop : c.isOpen = false) : alphaQ S = c.lam := by
  unfold Cell.lam alphaQ
  have hm := mult_Q_pos S
  have hld := cell_ld_Q_pos hcell
  rw [div_eq_div_iff (ne_of_gt hm) (ne_of_gt hld)]
  have heq : S.rho * c.ld = c.ln * S.mult := by
    unfold Cell.Contains at hc
    rwa [if_neg (by simpa using hop)] at hc
  exact_mod_cast heq

lemma cell_point_extra_zero (hcell : c ∈ cells) (hop : c.isOpen = false) :
    c.extra = 0 := by
  unfold Cell.extra
  rw [cells_extra_point c hcell hop]
  simp

lemma cell_open_extra_eq (hcell : c ∈ cells) (hop : c.isOpen = true) :
    c.extra = 1 / (c.ld : ℚ) := by
  unfold Cell.extra
  rcases cells_extra_open c hcell hop with ⟨hen, hed⟩
  rw [hen, hed]
  simp [one_div]

lemma cell_lam_lt_one (hcell : c ∈ cells) : c.lam < 1 := by
  unfold Cell.lam
  have hld := cell_ld_Q_pos hcell
  rw [div_lt_one hld]
  exact_mod_cast cells_ln_lt_ld c hcell

end CellProperties


/-! ## Representation-list level sums and the type cutoff bounds -/

lemma list_sum_map_cast_nat (l : List Nat) :
    ((l.map (Nat.cast : Nat → ℚ)).sum) = (l.sum : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast
      ring

lemma list_sum_map_affine (S : NS) (l : List Nat) (m ρ : ℚ) :
    (l.map (fun a => (levelOf S a : ℚ) * m - ρ)).sum =
      (l.map (fun a => (levelOf S a : ℚ))).sum * m - (l.length : ℚ) * ρ := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring

lemma list_sum_map_upper (S : NS) (l : List Nat) (m ρ : ℚ) :
    (l.map (fun a => ((levelOf S a : ℚ) + 1) * m - ρ - 1)).sum =
      ((l.map (fun a => (levelOf S a : ℚ))).sum + (l.length : ℚ)) * m -
        (l.length : ℚ) * ρ - (l.length : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring

lemma cuOf_sum_cast (S : NS) (r z : Nat) :
    ((cuOf S r z).sum : ℚ) =
      ((repList S r z).map (fun a => (levelOf S a : ℚ))).sum := by
  unfold cuOf
  have hperm := List.perm_insertionSort (· ≤ ·) ((repList S r z).map (levelOf S))
  have hsumNat : (List.insertionSort (· ≤ ·) ((repList S r z).map (levelOf S))).sum =
      ((repList S r z).map (levelOf S)).sum := hperm.sum_eq
  rw [hsumNat]
  have h2 := (list_sum_map_cast_nat ((repList S r z).map (levelOf S))).symm
  simpa [List.map_map, Function.comp_def] using h2

lemma repList_lower_sum (S : NS) {r z : Nat}
    (hz : z ∈ sumExact (Bset S) r) :
    ((cuOf S r z).sum : ℚ) * (S.mult : ℚ) - (r : ℚ) * (S.rho : ℚ) ≤ (z : ℚ) := by
  let l := repList S r z
  have hspec := repList_spec S hz
  have hlen : l.length = r := hspec.1
  have hmem : ∀ a ∈ l, a ∈ Bset S := hspec.2.1
  have hsum : l.sum = z := hspec.2.2
  have hineq : ∀ a ∈ l,
      (levelOf S a : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) ≤ (a : ℚ) := by
    intro a ha
    have haB := hmem a ha
    have hin := (levelOf_inLevel S haB).1
    have hge := Bset_ge_mult S a haB
    have hposlevel : 1 ≤ levelOf S a := by
      by_contra hnot
      have h0 : levelOf S a = 0 := by omega
      have hup := hin.2
      rw [h0] at hup
      simp at hup
      omega
    have hxge : S.rho ≤ levelOf S a * S.mult := by
      have hrm := S.rho_lt_mult
      have hm := S.mult_pos
      have hmul : S.mult ≤ levelOf S a * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult hposlevel
      omega
    have hle : levelOf S a * S.mult ≤ a + S.rho := Nat.sub_le_iff_le_add.mp hin.1
    have hQ : ((levelOf S a * S.mult : Nat) : ℚ) ≤ ((a + S.rho : Nat) : ℚ) := by
      exact_mod_cast hle
    push_cast at hQ
    linarith
  have hlist := List.sum_le_sum hineq
  rw [list_sum_map_affine, list_sum_map_cast_nat, hsum, hlen] at hlist
  rw [cuOf_sum_cast]
  exact hlist

lemma list_sum_map_ite_indicator (S : NS) (l : List Nat) (ρ : ℚ) :
    (l.map (fun a => if levelOf S a = 1 then ρ else 0)).sum =
      ((l.filter (fun a => levelOf S a = 1)).length : ℚ) * ρ := by
  induction l with
  | nil => simp
  | cons a t ih =>
      by_cases h : levelOf S a = 1
      · simp [List.sum_cons, h, ih]
        push_cast
        ring
      · simp [List.sum_cons, h, ih]

lemma list_sum_map_lower_strong (S : NS) (l : List Nat) (m ρ : ℚ) :
    (l.map (fun a => (levelOf S a : ℚ) * m - ρ +
      (if levelOf S a = 1 then ρ else 0))).sum =
      (l.map (fun a => (levelOf S a : ℚ))).sum * m - (l.length : ℚ) * ρ +
        ((l.filter (fun a => levelOf S a = 1)).length : ℚ) * ρ := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      by_cases h : levelOf S a = 1 <;> simp [h]
      · ring
      · ring

lemma repList_lower_sum_strong (S : NS) {r z : Nat}
    (hz : z ∈ sumExact (Bset S) r) :
    ((cuOf S r z).sum : ℚ) * (S.mult : ℚ) - (r : ℚ) * (S.rho : ℚ) +
      ((cuOf S r z).count 1 : ℚ) * (S.rho : ℚ) ≤ (z : ℚ) := by
  let l := repList S r z
  have hspec := repList_spec S hz
  have hlen : l.length = r := hspec.1
  have hmem : ∀ a ∈ l, a ∈ Bset S := hspec.2.1
  have hsum : l.sum = z := hspec.2.2
  have hineq : ∀ a ∈ l,
      (levelOf S a : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) +
        (if levelOf S a = 1 then (S.rho : ℚ) else 0) ≤ (a : ℚ) := by
    intro a ha
    have haB := hmem a ha
    have hin := (levelOf_inLevel S haB).1
    have hge := Bset_ge_mult S a haB
    by_cases h1 : levelOf S a = 1
    · have hQ : (S.mult : ℚ) ≤ (a : ℚ) := by exact_mod_cast hge
      have hlevQ : (levelOf S a : ℚ) = 1 := by exact_mod_cast h1
      rw [if_pos h1, hlevQ]
      linarith
    · have hposlevel : 1 ≤ levelOf S a := by
        by_contra hnot
        have h0 : levelOf S a = 0 := by omega
        have hup := hin.2
        rw [h0] at hup
        simp at hup
        omega
      have hxge : S.rho ≤ levelOf S a * S.mult := by
        have hrm := S.rho_lt_mult
        have hm := S.mult_pos
        have hmul : S.mult ≤ levelOf S a * S.mult := by
          simpa using Nat.mul_le_mul_right S.mult hposlevel
        omega
      have hle : levelOf S a * S.mult ≤ a + S.rho := Nat.sub_le_iff_le_add.mp hin.1
      have hQ : ((levelOf S a * S.mult : Nat) : ℚ) ≤ ((a + S.rho : Nat) : ℚ) := by
        exact_mod_cast hle
      push_cast at hQ
      rw [if_neg h1]
      linarith
  have hlist := List.sum_le_sum hineq
  rw [list_sum_map_lower_strong, list_sum_map_cast_nat, hsum, hlen] at hlist
  have hcnt : (l.filter (fun a => levelOf S a = 1)).length =
      (cuOf S r z).count 1 := (cuOf_count_eq_filter_length S r z 1).symm
  rw [hcnt] at hlist
  rw [cuOf_sum_cast]
  exact hlist

lemma repList_upper_sum (S : NS) {r z : Nat}
    (hz : z ∈ sumExact (Bset S) r) :
    (z : ℚ) ≤ ((cuOf S r z).sum : ℚ) * (S.mult : ℚ) +
      (r : ℚ) * (S.mult : ℚ) - (r : ℚ) * (S.rho : ℚ) - (r : ℚ) := by
  let l := repList S r z
  have hspec := repList_spec S hz
  have hlen : l.length = r := hspec.1
  have hmem : ∀ a ∈ l, a ∈ Bset S := hspec.2.1
  have hsum : l.sum = z := hspec.2.2
  have hineq : ∀ a ∈ l,
      (a : ℚ) ≤ ((levelOf S a : ℚ) + 1) * (S.mult : ℚ) -
        (S.rho : ℚ) - 1 := by
    intro a ha
    have haB := hmem a ha
    have hin := (levelOf_inLevel S haB).1
    have hZ : a < (levelOf S a + 1) * S.mult - S.rho := hin.2
    have hbig : S.rho ≤ (levelOf S a + 1) * S.mult := by omega
    have hQZ : (a : ℚ) + 1 ≤
        (((levelOf S a + 1) * S.mult - S.rho : Nat) : ℚ) := by
      exact_mod_cast (Nat.succ_le_of_lt hZ)
    have hQZeq : (((levelOf S a + 1) * S.mult - S.rho : Nat) : ℚ) =
        ((levelOf S a : ℚ) + 1) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hbig]
      push_cast
      ring
    rw [hQZeq] at hQZ
    linarith
  have hlist := List.sum_le_sum hineq
  rw [list_sum_map_cast_nat, hsum, list_sum_map_upper, hlen] at hlist
  rw [← cuOf_sum_cast] at hlist
  calc (z : ℚ) ≤ ((cuOf S r z).sum + (r : ℚ)) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ) - (r : ℚ) := hlist
    _ = (cuOf S r z).sum * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ) - (r : ℚ) := by ring


lemma floorMul_lam_le_alpha (S : NS) {c : Cell} (hcell : c ∈ cells)
    (hc : c.Contains S.rho S.mult) (c1 : Int) (hc1 : 0 ≤ c1) :
    (floorMul c.ln c.ld c1 : ℚ) ≤ (c1 : ℚ) * alphaQ S := by
  have h1 := floorMul_le_rat c.ln c.ld (cells_ld_pos c hcell) c1
  have hlam := cell_lam_le_alpha (S := S) hcell hc
  have hc1Q : (0 : ℚ) ≤ (c1 : ℚ) := by exact_mod_cast hc1
  have hR : (c1 : ℚ) * (c.ln : ℚ) / (c.ld : ℚ) = (c1 : ℚ) * c.lam := by
    unfold Cell.lam
    ring
  rw [hR] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hlam hc1Q)

lemma floorMul_mu_le_alpha (S : NS) {c : Cell} (hcell : c ∈ cells)
    (hc : c.Contains S.rho S.mult) (c1 : Int) (hc1 : c1 ≤ 0) :
    (floorMul c.rn c.rd c1 : ℚ) ≤ (c1 : ℚ) * alphaQ S := by
  have h1 := floorMul_le_rat c.rn c.rd (cells_rd_pos c hcell) c1
  have hmu := cell_alpha_le_mu (S := S) hcell hc
  have hc1Q : (c1 : ℚ) ≤ 0 := by exact_mod_cast hc1
  have hR : (c1 : ℚ) * (c.rn : ℚ) / (c.rd : ℚ) = (c1 : ℚ) * c.mu := by
    unfold Cell.mu
    ring
  rw [hR] at h1
  have hmul : (c1 : ℚ) * c.mu ≤ (c1 : ℚ) * alphaQ S := by
    have h := mul_le_mul_of_nonpos_left hmu hc1Q
    -- h : c1 * mu ≤ c1 * alpha
    exact h
  exact h1.trans hmul

lemma type_hi_rat_le (c : Cell) (hcell : c ∈ cells) (r : Nat) (hr : 2 ≤ r) :
    (r : ℚ) - ((r : ℚ) - 1) * c.lam ≤
      (ceilPos (r * c.ld - (r - 1) * c.ln) c.ld : ℚ) := by
  have hld := cells_ld_pos c hcell
  have hlnle : c.ln ≤ c.ld := le_of_lt (cells_ln_lt_ld c hcell)
  have hle : (r - 1) * c.ln ≤ r * c.ld := by
    have h1 : (r - 1) * c.ln ≤ (r - 1) * c.ld := Nat.mul_le_mul_left _ hlnle
    have h2 : (r - 1) * c.ld ≤ r * c.ld := by
      apply Nat.mul_le_mul_right
      omega
    omega
  have hceil := ceilPos_le_rat (r * c.ld - (r - 1) * c.ln) c.ld hld
  have hsubcast : (r : ℚ) - 1 = ((r - 1 : Nat) : ℚ) := by
    have hnat : (r - 1) + 1 = r := Nat.sub_add_cancel (by omega)
    have hQ : ((r - 1 : Nat) : ℚ) + 1 = (r : ℚ) := by exact_mod_cast hnat
    linarith
  have hnumcast : (((r * c.ld - (r - 1) * c.ln : Nat) : ℚ)) =
      (r : ℚ) * (c.ld : ℚ) - ((r : ℚ) - 1) * (c.ln : ℚ) := by
    rw [Nat.cast_sub hle, hsubcast]
    push_cast
    ring
  have hcast : (((r * c.ld - (r - 1) * c.ln : Nat) : ℚ) / (c.ld : ℚ)) =
      (r : ℚ) - ((r : ℚ) - 1) * c.lam := by
    rw [hnumcast]
    unfold Cell.lam
    have hldQ : (c.ld : ℚ) ≠ 0 := ne_of_gt (cell_ld_Q_pos hcell)
    field_simp [hldQ]
  rwa [hcast] at hceil

/-- The type-level cutoff bounds hold for every exact `r`-stratum element. -/
lemma type_bounds_of_AStrata (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r j z : Nat} (hr : 2 ≤ r) (hz : z ∈ AStrata S j r) :
    typeLoInt (profList S) c r (cuOf S r z) ≤ (j : Int) ∧
      (j : Int) ≤ typeHiInt (profList S) c r (cuOf S r z) := by
  set cu := cuOf S r z with hcu
  have hzex : z ∈ sumExact (Bset S) r := by
    have hxg : z ∈ Depth5Gen.gStratum S (Bset S) j r := by
      rw [← AStrata_eq_gStratum (S := S) (u := j) (r := r) (by omega)]
      exact hz
    exact (Depth5Gen.mem_gStratum.mp hxg).2.1
  have hzlev := AStrata_inLevel hz
  have hrle : r ≤ j := AStrata_r_le_level S hr hz
  have hj7 : j ≤ 7 := AStrata_level_le_seven S hq (by omega) hz
  have hlow := repList_lower_sum_strong S hzex
  have hup := repList_upper_sum S hzex
  have hm := mult_Q_pos S
  -- level inequalities in ℚ
  have hzgeQ : (j : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) ≤ (z : ℚ) := by
    have h1 : j * S.mult ≤ z + S.rho := Nat.sub_le_iff_le_add.mp hzlev.1
    have hQ : ((j * S.mult : Nat) : ℚ) ≤ ((z + S.rho : Nat) : ℚ) := by
      exact_mod_cast h1
    push_cast at hQ
    linarith
  have hzltQ : (z : ℚ) < ((j : ℚ) + 1) * (S.mult : ℚ) - (S.rho : ℚ) := by
    have hlt : z + S.rho < (j + 1) * S.mult := Nat.lt_sub_iff_add_lt.mp hzlev.2
    have hQ : ((z + S.rho : Nat) : ℚ) < (((j + 1) * S.mult : Nat) : ℚ) := by
      exact_mod_cast hlt
    push_cast at hQ
    linarith
  -- lower bound: j > cu.sum + c1 * α - 1
  let c1 : Int := Int.ofNat (cu.count 1) + 1 - Int.ofNat r
  have hc1cast : (c1 : ℚ) = (cu.count 1 : ℚ) + 1 - (r : ℚ) := by
    simp [c1]
  have hmainLower : ((cu.sum : ℚ) + (c1 : ℚ) * alphaQ S - 1) < (j : ℚ) := by
    have hmne : (S.mult : ℚ) ≠ 0 := ne_of_gt hm
    have hmul : (((cu.sum : ℚ) + (c1 : ℚ) * alphaQ S - 1) * (S.mult : ℚ)) <
        (j : ℚ) * (S.mult : ℚ) := by
      rw [hc1cast]
      have hα : alphaQ S * (S.mult : ℚ) = (S.rho : ℚ) := by
        unfold alphaQ
        field_simp [hmne]
      nlinarith [hlow, hzltQ, hα, hm]
    by_contra hnot
    have hle : (j : ℚ) ≤ (cu.sum : ℚ) + (c1 : ℚ) * alphaQ S - 1 := not_lt.mp hnot
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hm)
    nlinarith [hmul, this]
  -- component comparisons for typeLoInt
  have hfloor_le : (floorMul (if c1 ≥ 0 then c.ln else c.rn)
        (if c1 ≥ 0 then c.ld else c.rd) c1 : ℚ) ≤ (c1 : ℚ) * alphaQ S := by
    by_cases hsign : c1 ≥ 0
    · simp only [if_pos hsign]
      exact floorMul_lam_le_alpha S hcell hc c1 hsign
    · have hneg : c1 ≤ 0 := by omega
      simp only [if_neg hsign]
      exact floorMul_mu_le_alpha S hcell hc c1 hneg
  have hLo : typeLoInt (profList S) c r cu ≤ (j : Int) := by
    unfold typeLoInt
    dsimp only
    -- prove `max (max r tmin) 2 ≤ j`
    have htmin : Int.ofNat cu.sum +
        (if c1 ≥ 0 then floorMul c.ln c.ld c1 else floorMul c.rn c.rd c1) ≤ (j : Int) := by
      have hltQ : ((Int.ofNat cu.sum +
          (if c1 ≥ 0 then floorMul c.ln c.ld c1 else floorMul c.rn c.rd c1) : Int) : ℚ) <
          (j : ℚ) + 1 := by
        push_cast
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        have hfl : ((if c1 ≥ 0 then (floorMul c.ln c.ld c1 : ℚ)
              else (floorMul c.rn c.rd c1 : ℚ))) ≤ (c1 : ℚ) * alphaQ S := by
          by_cases hsign : c1 ≥ 0
          · simp only [if_pos hsign]; exact floorMul_lam_le_alpha S hcell hc c1 hsign
          · have hneg : c1 ≤ 0 := by omega
            simp only [if_neg hsign]; exact floorMul_mu_le_alpha S hcell hc c1 hneg
        linarith
      have hltInt : Int.ofNat cu.sum +
          (if c1 ≥ 0 then floorMul c.ln c.ld c1 else floorMul c.rn c.rd c1) < (j : Int) + 1 := by
        exact Int.cast_lt.mp (by simpa using hltQ)
      omega
    have h1 : (r : Int) ≤ (j : Int) := by exact_mod_cast hrle
    have h2 : (2 : Int) ≤ (j : Int) := by norm_num; omega
    exact max_le (max_le h1 htmin) h2
  -- upper bound for j
  let q := ceilPos (r * c.ld - (r - 1) * c.ln) c.ld
  have hmainUpper : (j : ℚ) < (cu.sum : ℚ) + (r : ℚ) -
      ((r : ℚ) - 1) * alphaQ S := by
    have hα : alphaQ S * (S.mult : ℚ) = (S.rho : ℚ) := by
      unfold alphaQ
      have hmne : (S.mult : ℚ) ≠ 0 := ne_of_gt hm
      field_simp [hmne]
    have hrQ : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    have hstrict : (j : ℚ) * (S.mult : ℚ) < (cu.sum : ℚ) * (S.mult : ℚ) +
        (r : ℚ) * (S.mult : ℚ) - ((r : ℚ) - 1) * (S.rho : ℚ) := by
      nlinarith [hzgeQ, hup, hrQ, show (0 : ℚ) ≤ (S.rho : ℚ) by exact_mod_cast Nat.zero_le S.rho]
    have hmul : (j : ℚ) * (S.mult : ℚ) <
        ((cu.sum : ℚ) + (r : ℚ) - ((r : ℚ) - 1) * alphaQ S) * (S.mult : ℚ) := by
      have hEq : ((cu.sum : ℚ) + (r : ℚ) - ((r : ℚ) - 1) * alphaQ S) * (S.mult : ℚ) =
          (cu.sum : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
            ((r : ℚ) - 1) * (S.rho : ℚ) := by
        rw [sub_mul, add_mul]
        have : ((r : ℚ) - 1) * alphaQ S * (S.mult : ℚ) =
            ((r : ℚ) - 1) * (S.rho : ℚ) := by
          rw [mul_assoc, hα]
        rw [this]
      rwa [hEq]
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hm)
  have hαlam : ((r : ℚ) - 1) * c.lam ≤ ((r : ℚ) - 1) * alphaQ S := by
    have hr1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith [show (2:ℚ) ≤ r by exact_mod_cast hr]
    exact mul_le_mul_of_nonneg_left (cell_lam_le_alpha (S := S) hcell hc) hr1
  have hhiRat : (j : ℚ) < (cu.sum : ℚ) + (q : ℚ) := by
    have hq := type_hi_rat_le c hcell r hr
    linarith
  have hHi : (j : Int) ≤ typeHiInt (profList S) c r cu := by
    unfold typeHiInt
    dsimp only
    have hltInt : (j : Int) < Int.ofNat cu.sum + Int.ofNat q := by
      apply (Int.cast_lt (R := ℚ)).mp
      push_cast
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      exact hhiRat
    have hA : (j : Int) ≤ Int.ofNat cu.sum + Int.ofNat q - 1 := by omega
    have hB : (j : Int) ≤ 7 := by exact_mod_cast hj7
    exact le_min hB hA
  exact ⟨hLo, hHi⟩


/-! ## Primal values `x_{τ,j}` and `z_{u,r}` -/

/-- Number of exact-`r` stratum elements represented by variable `(τ,j)`. -/
def xCount (S : NS) (c : Cell) (x : XVar (profList S) c) : Nat :=
  let t := typeAt (profList S) c x.val.1
  (Finset.filter (fun z => cuOf S t.r z = t.cu ∧ levelOf S z = x.val.2.val)
    (stratumAll S t.r)).card

/-- Primal value of an `x`-column. -/
def xVal (S : NS) (c : Cell) (x : XVar (profList S) c) : ℚ :=
  (xCount S c x : ℚ)

/-- The support indicator of the pair `(r,j)`. -/
def zBool (S : NS) (c : Cell) (k : Fin (numPairs (profList S) c)) : Bool :=
  decide (0 < Depth5Gen.gbeta S (Bset S)
    (pairAt (profList S) c k).2 (pairAt (profList S) c k).1)

/-- Primal value of a `z`-column (`0` or `1`). -/
def zVal (S : NS) (c : Cell) (k : Fin (numPairs (profList S) c)) : ℚ :=
  if zBool S c k then 1 else 0

/-- Primal value of a full column of the capacity model. -/
def primalCol (S : NS) (c : Cell) (col : Col (profList S) c) : ℚ :=
  match col with
  | Sum.inl x => xVal S c x
  | Sum.inr k => zVal S c k

lemma xVal_nonneg (S : NS) (c : Cell) (x : XVar (profList S) c) :
    0 ≤ xVal S c x := by
  unfold xVal
  exact_mod_cast Nat.zero_le _

lemma zVal_nonneg (S : NS) (c : Cell) (k : Fin (numPairs (profList S) c)) :
    0 ≤ zVal S c k := by
  unfold zVal
  split_ifs <;> norm_num

lemma zVal_le_one (S : NS) (c : Cell) (k : Fin (numPairs (profList S) c)) :
    zVal S c k ≤ 1 := by
  unfold zVal
  split_ifs <;> norm_num

lemma typeAt_spec (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    ∃ r cu, mkType p c r cu = some (typeAt p c ti) := by
  have hmem : typeAt p c ti ∈ typesOf p c := by
    unfold typeAt
    exact List.get_mem (typesOf p c) ti
  rw [mem_typesOf_iff] at hmem
  rcases hmem with ⟨i, hi, cu, hcu, hmk⟩
  exact ⟨i + 2, cu, hmk⟩

lemma typeAt_r_bounds (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    2 ≤ (typeAt p c ti).r ∧ (typeAt p c ti).r ≤ 7 :=
  typesOf_r_bounds (p := p) (c := c) (List.get_mem _ ti)

lemma typeAt_cu_enum (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    (typeAt p c ti).cu ∈ enumCWR (supp p) (typeAt p c ti).r :=
  typesOf_cu_mem_enum (p := p) (c := c) (List.get_mem _ ti)

lemma typeAt_cap_pos (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    0 < (typeAt p c ti).cap :=
  typesOf_cap_pos (p := p) (c := c) (List.get_mem _ ti)

/-- Every element of the `cu`-filter of `stratumAll r` has its level in the
type's allowable interval `[lo,hi]`. -/
lemma level_mem_type_range (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (ti : Fin (numTypes (profList S) c)) {z : Nat}
    (hz : z ∈ stratumAll S (typeAt (profList S) c ti).r)
    (hcu : cuOf S (typeAt (profList S) c ti).r z = (typeAt (profList S) c ti).cu) :
    (typeAt (profList S) c ti).lo ≤ levelOf S z ∧
      levelOf S z ≤ (typeAt (profList S) c ti).hi := by
  let p := profList S
  let t := typeAt p c ti
  have hr2 : 2 ≤ t.r := (typeAt_r_bounds p c ti).1
  rcases typeAt_spec p c ti with ⟨r0, cu, hmk⟩
  have htr : t.r = r0 := mkType_some_r hmk
  have htc : t.cu = cu := mkType_some_cu hmk
  have hinv := mkType_some_inv hmk
  have hcu' : cuOf S r0 z = cu := by
    rw [htr, htc] at hcu
    exact hcu
  have hzA : z ∈ AStrata S (levelOf S z) t.r := mem_AStrata_levelOf S hz
  have hbounds := type_bounds_of_AStrata S hq hp6 hcell hc (r := t.r)
    (j := levelOf S z) hr2 hzA
  rw [htr, hcu'] at hbounds
  have hloInt : t.lo = (typeLoInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.lo hinv.2.2
  have hhiInt : t.hi = (typeHiInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.hi hinv.2.2
  have hloNonneg : 0 ≤ typeLoInt p c r0 cu := by
    unfold typeLoInt
    exact le_trans (by norm_num : (0 : Int) ≤ 2) (le_max_right _ _)
  have hhiNonneg : 0 ≤ typeHiInt p c r0 cu :=
    le_trans (Int.natCast_nonneg _) hbounds.2
  constructor
  · have hcast : (t.lo : Int) = typeLoInt p c r0 cu := by
      rw [hloInt]
      exact Int.toNat_of_nonneg hloNonneg
    have := hbounds.1
    rw [← hcast] at this
    exact_mod_cast this
  · have hcast : (t.hi : Int) = typeHiInt p c r0 cu := by
      rw [hhiInt]
      exact Int.toNat_of_nonneg hhiNonneg
    have := hbounds.2
    rw [← hcast] at this
    exact_mod_cast this

end

end Q7Small
end GeneralProfilesD7

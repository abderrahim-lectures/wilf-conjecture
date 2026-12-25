import NumericalSemigroup.M3RawAlign

/-!
# Checker/semantic alignment of the computed type intervals

For the 24 checker cells, the precomputed ceilings `ce_k` and `to_r`
compute exactly the semantic `typeLoInt`/`typeHiInt` bounds.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma floorMul_nonneg_le_one_zero (c : Cell) (hln : c.ln < c.ld)
    (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    floorMul c.ln c.ld z = 0 := by
  unfold floorMul
  rw [if_pos h0]
  have hz : z = 0 ∨ z = 1 := by omega
  rcases hz with rfl | rfl
  · simp
  · norm_num [Nat.div_eq_of_lt hln]

lemma toNat_int_max_aux (r S q : Nat) (hr : 2 ≤ r) :
    (max (max (Int.ofNat r) (Int.ofNat S - Int.ofNat q)) 2).toNat =
      max r (S - q) := by
  by_cases hcase : (S - q) ≤ r
  · rw [max_eq_left hcase]
    by_cases hq : q ≤ S
    · have hcast : (Int.ofNat S - Int.ofNat q) = Int.ofNat (S - q) :=
        (Int.natCast_sub hq).symm
      rw [hcast]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hle1 : ((S - q : Nat) : Int) ≤ (r : Int) := by omega
      have hmax1 : max (r : Int) ((S - q : Nat) : Int) = (r : Int) := max_eq_left hle1
      have hmax2 : max (r : Int) (2 : Int) = (r : Int) := by
        rw [max_eq_left (by omega : (2 : Int) ≤ (r : Int))]
      rw [hmax1, hmax2]
      simpa using Int.toNat_of_nonneg (by omega : (0 : Int) ≤ (r : Int))
    · simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hneg : ((S : Int) - (q : Int)) ≤ 0 := by omega
      have hmax1 : max (r : Int) ((S : Int) - (q : Int)) = (r : Int) :=
        max_eq_left (le_trans hneg (by omega : (0 : Int) ≤ (r : Int)))
      have hmax2 : max (r : Int) (2 : Int) = (r : Int) := by
        rw [max_eq_left (by omega : (2 : Int) ≤ (r : Int))]
      rw [hmax1, hmax2]
      simpa using Int.toNat_of_nonneg (by omega : (0 : Int) ≤ (r : Int))
  · have hgt : r < S - q := by omega
    have hq : q ≤ S := by omega
    have hcast : (Int.ofNat S - Int.ofNat q) = Int.ofNat (S - q) :=
      (Int.natCast_sub hq).symm
    rw [hcast]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have hle1 : (r : Int) ≤ ((S - q : Nat) : Int) := by omega
    have hmax1 : max (r : Int) ((S - q : Nat) : Int) = ((S - q : Nat) : Int) :=
      max_eq_right hle1
    have hmax2 : max ((S - q : Nat) : Int) (2 : Int) = ((S - q : Nat) : Int) := by
      rw [max_eq_left (by omega : (2 : Int) ≤ ((S - q : Nat) : Int))]
    rw [hmax1, hmax2, max_eq_right (by omega : r ≤ S - q)]
    simpa using Int.toNat_of_nonneg (by omega : (0 : Int) ≤ ((S - q : Nat) : Int))

lemma toNat_int_min7 (t : Nat) :
    (min (7 : Int) (Int.ofNat t)).toNat = min 7 t := by
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  by_cases ht : t ≤ 7
  · have hle : (t : Int) ≤ (7 : Int) := by omega
    rw [min_eq_right hle, min_eq_right ht]
    simpa using Int.toNat_of_nonneg (by omega : (0 : Int) ≤ (t : Int))
  · have hle : (7 : Int) ≤ (t : Int) := by omega
    rw [min_eq_left hle, min_eq_left (by omega : 7 ≤ t)]
    norm_num

lemma int_min7_natCast (t : Nat) :
    min (7 : Int) (Int.ofNat t) = Int.ofNat (min 7 t) := by
  by_cases h : t ≤ 7
  · have hle : Int.ofNat t ≤ (7 : Int) := by
      show (t : Int) ≤ (7 : Int)
      exact_mod_cast h
    rw [min_eq_right hle, min_eq_right h]
  · have hle : (7 : Int) ≤ Int.ofNat t := by
      show (7 : Int) ≤ (t : Int)
      exact_mod_cast (by omega : 7 ≤ t)
    rw [min_eq_left hle, min_eq_left (by omega : 7 ≤ t)]
    rfl

/-- One step of the checker's `typesFromRawAux`. -/
def coreTypeStep (cc : GeneralProfilesQ7Small.Cell)
    (e : Nat × Nat × Nat × Nat) : Option GeneralProfilesQ7Small.TypeInfo :=
  match e with
  | (r, S, n1, cap) =>
      let tmin := if n1 + 1 ≥ r then S else S - ceilMult cc (r - (n1 + 1))
      let tmax := S + tmaxOff cc r
      let lo := max r tmin
      let hi := min 7 tmax
      if lo ≤ hi then some { r := r, lo := lo, hi := hi, cap := cap } else none

lemma typesFromRaw_eq_filterMap (cc : GeneralProfilesQ7Small.Cell)
    (raw : List (Nat × Nat × Nat × Nat)) :
    typesFromRaw cc raw = raw.filterMap (coreTypeStep cc) := by
  unfold typesFromRaw
  induction raw with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨r,S,n1,cap⟩
      unfold typesFromRawAux
      simp only [List.filterMap_cons, coreTypeStep]
      by_cases h : max r (if n1 + 1 ≥ r then S else S - ceilMult cc (r - (n1 + 1))) ≤
          min 7 (S + tmaxOff cc r)
      · simp [h, ih]
      · simp [h, ih]

lemma core_lo_eq_typeLoInt (i : Nat) (hi24 : i < 24) (r : Nat) (hr2 : 2 ≤ r)
    (hr7 : r ≤ 7) (cu : List Nat) (hlen : cu.length = r)
    (hge : r ≤ cu.sum) :
    max r (if cu.count 1 + 1 ≥ r then cu.sum
      else cu.sum - ceilMult (GeneralProfilesQ7Small.cellAt i) (r - (cu.count 1 + 1))) =
      (typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat := by
  unfold typeLoInt
  dsimp only
  set cc := GeneralProfilesQ7Small.cellAt i with hcc
  set mc := toModelCell cc with hmc
  set n1 := cu.count 1 with hn1
  set S := cu.sum with hS
  have hn1le : n1 ≤ r := by
    have h : cu.count 1 ≤ cu.length := List.count_le_length
    rw [hlen] at h
    simpa [hn1] using h
  have hlnltNat : mc.ln < mc.ld := by
    dsimp [mc, cc, toModelCell]
    exact cell_ln_lt_ld_model i hi24
  by_cases hpos : n1 + 1 ≥ r
  · rw [if_pos hpos]
    have hc1nonneg : (0 : Int) ≤ (Int.ofNat n1 + 1 - Int.ofNat r) := by
      have hrle : (r : Int) ≤ (n1 : Int) + 1 := by exact_mod_cast hpos
      simp only [Int.ofNat_eq_natCast]; omega
    have hc1le : (Int.ofNat n1 + 1 - Int.ofNat r) ≤ 1 := by
      have hn : (n1 : Int) ≤ (r : Int) := by exact_mod_cast hn1le
      simp only [Int.ofNat_eq_natCast]; omega
    have hfl : floorMul mc.ln mc.ld (Int.ofNat n1 + 1 - Int.ofNat r) = 0 :=
      floorMul_nonneg_le_one_zero mc hlnltNat _ hc1nonneg hc1le
    rw [if_pos hc1nonneg, hfl]
    have harg : Int.ofNat S + (0 : Int) = Int.ofNat S - Int.ofNat 0 := by simp
    rw [harg, toNat_int_max_aux r S 0 hr2]
    simp
  · rw [if_neg hpos]
    have hlt : n1 + 1 < r := by omega
    set k := r - (n1 + 1) with hk
    have hkpos : 0 < k := by omega
    have hk6 : k ≤ 6 := by omega
    have hc1 : Int.ofNat n1 + 1 - Int.ofNat r = -(k : Int) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    have hcondneg : ¬ (Int.ofNat n1 + 1 - Int.ofNat r ≥ 0) := by
      rw [hc1]; omega
    rw [if_neg hcondneg, hc1]
    have hmcrn : mc.rn = cc.mn := rfl
    have hmcrd : mc.rd = cc.md := rfl
    rw [hmcrn, hmcrd, floorMul_neg_eq cc.mn cc.md k hkpos]
    have hceil := core_ceilMult_spec i hi24 k (by omega) hk6
    rw [hceil]
    have hsubcast : Int.ofNat S + -(Int.ofNat (ceilPos (k * cc.mn) cc.md))
        = Int.ofNat S - Int.ofNat (ceilPos (k * cc.mn) cc.md) := by ring
    rw [hsubcast, toNat_int_max_aux r S (ceilPos (k * cc.mn) cc.md) hr2]

lemma core_hi_eq_typeHiInt (i : Nat) (hi24 : i < 24) (r : Nat) (hr2 : 2 ≤ r)
    (hr7 : r ≤ 7) (cu : List Nat) (hlen : cu.length = r) :
    min 7 (cu.sum + tmaxOff (GeneralProfilesQ7Small.cellAt i) r) =
      (typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat := by
  unfold typeHiInt
  dsimp only
  set cc := GeneralProfilesQ7Small.cellAt i with hcc
  set mc := toModelCell cc with hmc
  set S := cu.sum with hS
  have hto := core_tmaxOff_spec i hi24 r hr2 hr7
  have hto' : tmaxOff cc r + 1 =
      ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld := by
    simpa [cc, mc, toModelCell] using hto
  have hqpos : 1 ≤ ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld := by
    have := hto'; omega
  have hinner : Int.ofNat S +
      Int.ofNat (ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld) - 1 =
      Int.ofNat (S + tmaxOff cc r) := by
    simp only [Int.ofNat_eq_natCast]
    have hq : 1 ≤ ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld := hqpos
    have hnat : S + ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld - 1 =
        S + tmaxOff cc r := by omega
    have hsub : (((S + ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld - 1 : Nat)) : Int) =
        (S : Int) + (ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld : Nat) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S + ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld)]
      push_cast
      ring
    rw [← hnat, hsub]
  change min 7 (S + tmaxOff cc r) =
    (min (7 : Int) (Int.ofNat S +
      Int.ofNat (ceilPos (r * mc.ld - (r - 1) * mc.ln) mc.ld) - 1)).toNat
  have hmin := int_min7_natCast (S + tmaxOff cc r)
  rw [hinner, hmin]
  rfl

import NumericalSemigroup.Q7SmallPrimal

/-!
# Primal feasibility for the `q = 7`, `n = 3,4,5` relaxation model
-/

set_option maxHeartbeats 1000000

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-! ## Bounds on type intervals and the variable equivalence -/

lemma typeAt_lo_ge_two (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    2 ≤ (typeAt p c ti).lo := by
  rcases typeAt_spec p c ti with ⟨r0, cu, hmk⟩
  have hinv := mkType_some_inv hmk
  have hlo : (typeAt p c ti).lo = (typeLoInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.lo hinv.2.2
  rw [hlo]
  unfold typeLoInt
  have hrmax : (2 : Int) ≤ max (max (Int.ofNat r0)
      (Int.ofNat cu.sum + (if Int.ofNat (cu.count 1) + 1 - Int.ofNat r0 ≥ 0
        then floorMul c.ln c.ld (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)
        else floorMul c.rn c.rd (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)))) 2 :=
    le_max_right _ _
  have hnonneg : (0 : Int) ≤ max (max (Int.ofNat r0)
      (Int.ofNat cu.sum + (if Int.ofNat (cu.count 1) + 1 - Int.ofNat r0 ≥ 0
        then floorMul c.ln c.ld (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)
        else floorMul c.rn c.rd (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)))) 2 :=
    le_trans (by norm_num) hrmax
  have hcast : ((max (max (Int.ofNat r0)
      (Int.ofNat cu.sum + (if Int.ofNat (cu.count 1) + 1 - Int.ofNat r0 ≥ 0
        then floorMul c.ln c.ld (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)
        else floorMul c.rn c.rd (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)))) 2).toNat : Int)
      = max (max (Int.ofNat r0)
      (Int.ofNat cu.sum + (if Int.ofNat (cu.count 1) + 1 - Int.ofNat r0 ≥ 0
        then floorMul c.ln c.ld (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)
        else floorMul c.rn c.rd (Int.ofNat (cu.count 1) + 1 - Int.ofNat r0)))) 2 :=
    Int.toNat_of_nonneg hnonneg
  rw [← hcast] at hrmax
  exact_mod_cast hrmax

lemma typeAt_hi_le_seven (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    (typeAt p c ti).hi ≤ 7 := by
  rcases typeAt_spec p c ti with ⟨r0, cu, hmk⟩
  have hinv := mkType_some_inv hmk
  have hhi : (typeAt p c ti).hi = (typeHiInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.hi hinv.2.2
  rw [hhi]
  have hmin : typeHiInt p c r0 cu ≤ 7 := by
    unfold typeHiInt
    dsimp only
    exact min_le_left _ _
  exact Int.toNat_le.mpr hmin

lemma typeAt_lo_le_hi (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    (typeAt p c ti).lo ≤ (typeAt p c ti).hi := by
  rcases typeAt_spec p c ti with ⟨r0, cu, hmk⟩
  have hinv := mkType_some_inv hmk
  have hlo : (typeAt p c ti).lo = (typeLoInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.lo hinv.2.2
  have hhi : (typeAt p c ti).hi = (typeHiInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.hi hinv.2.2
  have hle := hinv.2.1
  have hloNonneg : 0 ≤ typeLoInt p c r0 cu := by
    unfold typeLoInt
    exact le_trans (by norm_num : (0 : Int) ≤ 2) (le_max_right _ _)
  have hhiNonneg : 0 ≤ typeHiInt p c r0 cu := le_trans hloNonneg hle
  rw [hlo, hhi]
  have hcast : ((typeLoInt p c r0 cu).toNat : Int) ≤
      ((typeHiInt p c r0 cu).toNat : Int) := by
    rw [Int.toNat_of_nonneg hloNonneg, Int.toNat_of_nonneg hhiNonneg]
    exact hle
  exact_mod_cast hcast

/-- The finite level index type for a fixed type block. -/
abbrev typeLevelFin (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :=
  Fin ((typeAt p c ti).hi + 1 - (typeAt p c ti).lo)

/-- The variable `(ti, lo + k)` at level offset `k`. -/
def xOf (p : List Nat) (c : Cell) (ti : Fin (numTypes p c))
    (k : typeLevelFin p c ti) : XVar p c :=
  let t := typeAt p c ti
  have hk := k.isLt
  have hhi := typeAt_hi_le_seven p c ti
  have hk' : k.val + t.lo < t.hi + 1 := Nat.lt_sub_iff_add_lt.mp hk
  have hle : t.lo + k.val ≤ t.hi := by omega
  have h8 : t.lo + k.val < 8 := by
    exact Nat.lt_of_le_of_lt (le_trans hle hhi) (by norm_num)
  ⟨(ti, ⟨t.lo + k.val, h8⟩), by
    show t.lo ≤ t.lo + k.val ∧ t.lo + k.val ≤ t.hi
    omega⟩

lemma xOf_type (p c ti k) : (xOf p c ti k).val.1 = ti := rfl
lemma xOf_level (p c ti k) : (xOf p c ti k).val.2.val = (typeAt p c ti).lo + k.val := rfl

lemma xOf_injective (p c ti) : Function.Injective (xOf p c ti) := by
  intro k1 k2 h
  apply Fin.ext
  have := congrArg (fun x : XVar p c => x.val.2.val) h
  simp only [xOf_level] at this
  omega

/-- Every variable is `xOf ti k` for its type index. -/
lemma xVar_eq_xOf (p c) (x : XVar p c) :
    ∃ k : typeLevelFin p c x.val.1, xOf p c x.val.1 k = x := by
  refine ⟨⟨x.val.2.val - (typeAt p c x.val.1).lo, ?_⟩, ?_⟩
  · have hx := x.property
    have hlo := typeAt_lo_le_hi p c x.val.1
    have hi := typeAt_hi_le_seven p c x.val.1
    omega
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (typeAt p c x.val.1).lo + (x.val.2.val - (typeAt p c x.val.1).lo) = x.val.2.val
      have hx := x.property
      omega

def xEquiv' (p : List Nat) (c : Cell) :
    Sigma (fun ti : Fin (numTypes p c) => typeLevelFin p c ti) ≃ XVar p c :=
  Equiv.ofBijective (fun y => xOf p c y.1 y.2) ⟨by
    intro y1 y2 h
    rcases y1 with ⟨ti1, k1⟩
    rcases y2 with ⟨ti2, k2⟩
    have ht : ti1 = ti2 := by
      have := congrArg (fun x : XVar p c => x.val.1) h
      simpa [xOf_type] using this
    subst ht
    have hk : k1 = k2 := xOf_injective p c ti1 (by simpa using h)
    subst hk
    rfl, by
    intro x
    obtain ⟨k, hk⟩ := xVar_eq_xOf p c x
    exact ⟨⟨x.val.1, k⟩, hk⟩⟩

lemma sum_xVar_eq (p : List Nat) (c : Cell) (f : XVar p c → ℚ) :
    (∑ x : XVar p c, f x) =
      ∑ ti : Fin (numTypes p c), ∑ k : typeLevelFin p c ti, f (xOf p c ti k) := by
  calc
    (∑ x : XVar p c, f x)
        = ∑ y : Sigma (fun ti : Fin (numTypes p c) => typeLevelFin p c ti),
            f (xOf p c y.1 y.2) := by
          exact (Fintype.sum_equiv (xEquiv' p c)
            (fun y => f (xOf p c y.1 y.2)) f (fun y => by rfl)).symm
    _ = ∑ ti : Fin (numTypes p c), ∑ k : typeLevelFin p c ti, f (xOf p c ti k) := by
          rw [Fintype.sum_sigma]

lemma capOf_cuOf_pos (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r z : Nat} (hz : z ∈ sumExact (Bset S) r) :
    0 < capOf (profList S) (cuOf S r z) := by
  rw [capOf_eq_prod]
  apply Finset.prod_pos
  intro u hu
  rw [cuOf_count_eq_filter_length]
  by_cases hcnt : ((repList S r z).filter (fun a => levelOf S a = u)).length = 0
  · rw [hcnt, Nat.choose_zero_right]; norm_num
  · have hpos : 0 < ((repList S r z).filter (fun a => levelOf S a = u)).length :=
      Nat.pos_of_ne_zero hcnt
    cases hfl : (repList S r z).filter (fun a => levelOf S a = u) with
    | nil => simp [hfl] at hpos
    | cons a t =>
        have ha : a ∈ (repList S r z).filter (fun a => levelOf S a = u) := by
          rw [hfl]; simp
        rw [List.mem_filter] at ha
        have haB := (repList_spec S hz).2.1 a ha.1
        have hlu : levelOf S a = u := of_decide_eq_true ha.2
        have hmemSupp := levelOf_mem_supp S hq hp6 haB
        rw [mem_supp_iff] at hmemSupp
        have hbpos : 0 < bCount (profList S) u := by
          have := hmemSupp.2.2
          rwa [hlu] at this
        apply Nat.choose_pos
        have hlenpos : 0 < (cuOf S r z).count u := by
          rw [cuOf_count_eq_filter_length]
          rw [hfl]; simp
        omega

lemma exists_typeAt_cuOf (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r z : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) (hz : z ∈ stratumAll S r) :
    ∃ ti : Fin (numTypes (profList S) c),
      (typeAt (profList S) c ti).cu = cuOf S r z ∧
        (typeAt (profList S) c ti).r = r := by
  let p := profList S
  have hzex := stratumAll_subset_sumExact S hq hr2 hz
  have hzA : z ∈ AStrata S (levelOf S z) r := mem_AStrata_levelOf S hz
  have hbounds := type_bounds_of_AStrata S hq hp6 hcell hc hr2 hzA
  have hlen := cuOf_length S hzex
  have hmem := cuOf_mem_supp S hq hp6 hzex
  have hsort := cuOf_pairwise S r z
  have hcap := capOf_cuOf_pos S hq hp6 hzex
  have hen : cuOf S r z ∈ enumCWR (supp p) r :=
    enumCWR_mem_spec (supp_pairwise_lt p) hlen hmem hsort
  have hle : typeLoInt p c r (cuOf S r z) ≤ typeHiInt p c r (cuOf S r z) :=
    le_trans hbounds.1 hbounds.2
  have hmk := mkType_eq_some p c r (cuOf S r z) (ne_of_gt hcap) hle
  let recInfo : TypeInfo :=
    { cu := cuOf S r z, r := r, lo := (typeLoInt p c r (cuOf S r z)).toNat,
      hi := (typeHiInt p c r (cuOf S r z)).toNat,
      cap := capOf p (cuOf S r z) }
  have hmk' : mkType p c r (cuOf S r z) = some recInfo := hmk
  have harg : r - 2 + 2 = r := by omega
  have hrange : r - 2 ∈ List.range 6 := by rw [List.mem_range]; omega
  have hmemT : recInfo ∈ typesOf p c := by
    rw [mem_typesOf_iff]
    exact ⟨r - 2, hrange, cuOf S r z, harg ▸ hen, by rw [harg]; exact hmk'⟩
  rcases List.mem_iff_get.mp hmemT with ⟨ti, hti⟩
  refine ⟨ti, ?_, ?_⟩
  · have htype : typeAt p c ti = recInfo := hti
    rw [htype]
  · have htype : typeAt p c ti = recInfo := hti
    rw [htype]


lemma typeAt_eq_canonical (p : List Nat) (c : Cell)
    {r z : Nat} {ti : Fin (numTypes p c)}
    (hcu : (typeAt p c ti).cu = cuOf S r z) (htr : (typeAt p c ti).r = r) :
    typeAt p c ti =
      { cu := cuOf S r z, r := r, lo := (typeLoInt p c r (cuOf S r z)).toNat,
        hi := (typeHiInt p c r (cuOf S r z)).toNat,
        cap := capOf p (cuOf S r z) } := by
  rcases typeAt_spec p c ti with ⟨r0, cu0, hmk⟩
  have hr0 : r0 = r := by
    have := mkType_some_r hmk
    omega
  have hcu0 : cu0 = cuOf S r z :=
    (mkType_some_cu hmk).symm.trans hcu
  have hEq := (mkType_some_inv hmk).2.2
  rw [hr0, hcu0] at hEq
  exact hEq

lemma typeAt_inj_cuOf (p : List Nat) (c : Cell)
    {r z : Nat} {ti1 ti2 : Fin (numTypes p c)}
    (h1 : (typeAt p c ti1).cu = cuOf S r z) (h1r : (typeAt p c ti1).r = r)
    (h2 : (typeAt p c ti2).cu = cuOf S r z) (h2r : (typeAt p c ti2).r = r) :
    ti1 = ti2 := by
  have e1 := typeAt_eq_canonical p c (S := S) h1 h1r
  have e2 := typeAt_eq_canonical p c (S := S) h2 h2r
  have heq : typeAt p c ti1 = typeAt p c ti2 := e1.trans e2.symm
  have hget : (typesOf p c).get ti1 = (typesOf p c).get ti2 := heq
  exact (List.Nodup.get_inj_iff (typesOf_nodup p c)).mp hget



end

end Q7Small
end GeneralProfilesD7

import NumericalSemigroup.M3RowSums
import NumericalSemigroup.Q7SmallPrimal

/-!
# Checker-to-semantics bridge for the direct (LP) dual certificates
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-! ## Basic facts about `typeAt` -/

lemma typeAt_r_bounds_d (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    2 ≤ (typeAt p c ti).r ∧ (typeAt p c ti).r ≤ 7 := by
  unfold typeAt
  exact typesOf_r_bounds (List.get_mem (typesOf p c) ti)

lemma typeAt_lo_ge_r (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    (typeAt p c ti).r ≤ (typeAt p c ti).lo := by
  rcases typeAt_spec p c ti with ⟨r0, cu, hmk⟩
  have hinv := mkType_some_inv hmk
  have hlo : (typeAt p c ti).lo = (typeLoInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.lo hinv.2.2
  have htr : (typeAt p c ti).r = r0 := mkType_some_r hmk
  rw [hlo, htr]
  have hr0nonneg : (0 : Int) ≤ Int.ofNat r0 := Int.natCast_nonneg r0
  have hmax : (Int.ofNat r0) ≤ typeLoInt p c r0 cu := by
    unfold typeLoInt
    dsimp only
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnonneg : (0 : Int) ≤ typeLoInt p c r0 cu := le_trans hr0nonneg hmax
  have hcast : ((typeLoInt p c r0 cu).toNat : Int) = typeLoInt p c r0 cu :=
    Int.toNat_of_nonneg hnonneg
  have : (r0 : Int) ≤ (typeLoInt p c r0 cu).toNat := by
    rw [hcast]; exact hmax
  exact_mod_cast this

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

lemma hasTypeR_typeAt (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    hasTypeR p c (typeAt p c ti).r = true := by
  unfold hasTypeR
  apply List.any_eq_true.mpr
  refine ⟨typeAt p c ti, List.get_mem _ ti, ?_⟩
  simp [typeAt]

lemma hWeight_out (hW : List (List (Nat × Nat))) (hlen : hW.length = 6)
    (w : Nat) : hWeight hW 6 w = 0 := by
  unfold hWeight hWeightList
  have hnone : hW[6]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  simp [hnone]

/-! ## Direct LP dual weights extracted from the checker -/

def lpRowY (p : List Nat) (c : Cell) (typeW rsumW : List Nat)
    (hW : List (List (Nat × Nat))) (L : Nat) : Row0 p c → ℚ :=
  fun row =>
    match row.val with
    | Sum.inl ti => -(((typeW.getD ti.val 0 : Nat) : ℚ) / (L : ℚ))
    | Sum.inr (Sum.inl ri) => -(((rsumW.getD ri.val 0 : Nat) : ℚ) / (L : ℚ))
    | Sum.inr (Sum.inr (wi, ri)) =>
        -(((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) / (L : ℚ))

lemma lpRowY_nonpos (p : List Nat) (c : Cell) (typeW rsumW : List Nat)
    (hW : List (List (Nat × Nat))) (L : Nat) (hL : 0 < L) :
    ∀ row : Row0 p c, lpRowY p c typeW rsumW hW L row ≤ 0 := by
  intro row
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  rcases row with ⟨tag, htag⟩
  cases tag with
  | inl ti =>
      simp only [lpRowY]
      have hnn : (0 : ℚ) ≤ ((typeW.getD ti.val 0 : Nat) : ℚ) := by positivity
      exact neg_nonpos.mpr (div_nonneg hnn (le_of_lt hLq))
  | inr x =>
      cases x with
      | inl ri =>
          simp only [lpRowY]
          have hnn : (0 : ℚ) ≤ ((rsumW.getD ri.val 0 : Nat) : ℚ) := by positivity
          exact neg_nonpos.mpr (div_nonneg hnn (le_of_lt hLq))
      | inr wri =>
          rcases wri with ⟨wi, ri⟩
          simp only [lpRowY]
          have hnn : (0 : ℚ) ≤ ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) := by positivity
          exact neg_nonpos.mpr (div_nonneg hnn (le_of_lt hLq))

lemma hW_getD6 (hW : List (List (Nat × Nat))) (hlen : hW.length = 6) :
    hW.getD 6 [] = [] := by
  have hnone : hW[6]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  simp [List.getD_eq_getElem?_getD, hnone]

lemma validHGroup_neg (hW : List (List (Nat × Nat))) (hlen : hW.length = 6)
    (hv : validHList hW = true) {r : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    validHGroup (hW.getD (r - 1) []) = true := by
  by_cases h : r - 1 < 6
  · exact validHGroup_of_lt hlen hv h
  · have hr6 : r = 7 := by omega
    subst hr6
    rw [hW_getD6 hW hlen]
    rfl

lemma hPosSum_cast (r j : Nat) (l : List (Nat × Nat)) :
    ((GeneralProfilesQ7Small.hPosSum r j l : Nat) : ℚ) =
      (l.map (fun q => (q.2 : ℚ) *
        (if j ≤ r + q.1 - 1 then (r : ℚ) else 0))).sum := by
  induction l with
  | nil => simp [GeneralProfilesQ7Small.hPosSum]
  | cons q rest ih =>
      rcases q with ⟨w,N⟩
      unfold GeneralProfilesQ7Small.hPosSum
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.cast_add, ih]
      by_cases h : j ≤ r + w - 1
      · simp only [h, if_true]
        push_cast
        ring
      · simp only [h, if_false]
        ring

lemma hNegSum_cast (p1 p2 p3 p4 p5 r j : Nat) (l : List (Nat × Nat)) :
    ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r j l : Nat) : ℚ) =
      (l.map (fun q => (q.2 : ℚ) *
        (if j ≤ r + q.1 - 1 then
          ((GeneralProfilesQ7Small.H1 p1 p2 p3 p4 p5 q.1 : Nat) : ℚ) + (r : ℚ)
         else 0))).sum := by
  induction l with
  | nil => simp [GeneralProfilesQ7Small.hNegSum]
  | cons q rest ih =>
      rcases q with ⟨w,N⟩
      unfold GeneralProfilesQ7Small.hNegSum
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.cast_add, ih]
      by_cases h : j ≤ r + w - 1
      · simp only [h, if_true]
        push_cast
        ring
      · simp only [h, if_false]
        ring

lemma hasXVar_of_x (p : List Nat) (c : Cell) (x : XVar p c) :
    hasXVar p c (xType p c x).r (xLevel p c x) = true := by
  unfold hasXVar xType xLevel
  apply List.any_eq_true.mpr
  refine ⟨typeAt p c x.val.1, List.get_mem _ x.val.1, ?_⟩
  have hx := x.property
  simp [hx.1, hx.2]

lemma hasXBand_of_x (p : List Nat) (c : Cell) (x : XVar p c) (w : Nat)
    (hb : xLevel p c x ≤ min 7 ((xType p c x).r + w - 1)) :
    hasXBand p c (xType p c x).r w = true := by
  unfold hasXBand
  apply List.any_eq_true.mpr
  refine ⟨xLevel p c x, ?_, ?_⟩
  · rw [List.mem_range]
    exact x.val.2.isLt
  · rw [hasXVar_of_x]
    have hlo := typeAt_lo_ge_r p c x.val.1
    have hxlo := x.property.1
    have hrle : (xType p c x).r ≤ xLevel p c x := by
      change (typeAt p c x.val.1).r ≤ x.val.2.val
      change (typeAt p c x.val.1).lo ≤ x.val.2.val at hxlo
      omega
    simp [hrle, hb]

lemma bandActive_of_x_pos (p : List Nat) (c : Cell) (x : XVar p c) (w : Nat)
    (hb : xLevel p c x ≤ min 7 ((xType p c x).r + w - 1)) :
    bandActive p c w (xType p c x).r = true := by
  unfold bandActive
  have hband := hasXBand_of_x p c x w hb
  by_cases h2 : (xType p c x).r = 2
  · rw [h2] at hband
    simpa [bandActive, h2] using hband
  · simpa [bandActive, h2, hband]

lemma bandActive_of_x_neg (p : List Nat) (c : Cell) (x : XVar p c) (w : Nat)
    (hb : xLevel p c x ≤ min 7 ((xType p c x).r + w - 1)) :
    bandActive p c w ((xType p c x).r + 1) = true := by
  unfold bandActive
  have hband := hasXBand_of_x p c x w hb
  have hne : (xType p c x).r + 1 ≠ 2 := by
    have hr2 : 2 ≤ (typeAt p c x.val.1).r := (typeAt_r_bounds_d p c x.val.1).1
    change 2 ≤ (xType p c x).r at hr2
    omega
  simpa [bandActive, hne, hband]

end

end Q7Small
end GeneralProfilesD7

import NumericalSemigroup.TauCetiPath

/-!
# Eliahou 2018, Proposition 4.5, on TauCeti's `aperySet`

Base: Mathlib's `AddSubmonoid ℕ` and TauCeti's `IsNumericalSemigroup`,
`numericalMultiplicity`, `numericalConductor`, and `aperySet`.
This file adds the level partition and starts the formal proof of
`d_q = ∑_{i=0}^q α_i` and `|L| = ∑_{i=0}^{q-1} (q-i) α_i`.
-/

namespace NumericalSemigroup
namespace TauCetiPath

open AddSubmonoid

variable (S : AddSubmonoid ℕ)

/-! ## Arithmetic of `q` and `ρ` -/

lemma divider_add_mod (S : AddSubmonoid ℕ) :
    q S * mult S + (conductor S + mult S - 1) % mult S
      = conductor S + mult S - 1 := by
  unfold q
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

lemma conductor_le_q_mul (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    conductor S ≤ q S * mult S := by
  have hm : 0 < mult S := mult_pos S hS
  have h := divider_add_mod S
  have hr : (conductor S + mult S - 1) % mult S < mult S := Nat.mod_lt _ hm
  set Q := q S * mult S
  omega

lemma conductor_add_rho (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    conductor S + rho S = q S * mult S := by
  unfold rho
  exact Nat.add_sub_cancel' (conductor_le_q_mul S hS)

lemma rho_lt_mult (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    rho S < mult S := by
  have hm : 0 < mult S := mult_pos S hS
  have h := divider_add_mod S
  have hc := conductor_add_rho S hS
  -- hc : c + rho = q*m, h : q*m + r = c + m - 1
  omega

lemma conductor_eq_q_mul_sub_rho (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    conductor S = q S * mult S - rho S :=
  (Nat.sub_eq_of_eq_add (conductor_add_rho S hS).symm).symm

lemma sub_one_mul_add (S : AddSubmonoid ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (i - 1) * mult S + mult S = i * mult S := by
  have h : (i - 1 + 1) * mult S = i * mult S := by rw [Nat.sub_add_cancel hi]
  simpa [Nat.add_mul] using h

lemma q_pos_of_conductor_pos (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hc : 0 < conductor S) : 0 < q S := by
  unfold q
  apply Nat.div_pos
  · have hm : 0 < mult S := mult_pos S hS
    omega
  · exact mult_pos S hS

/-! ## Levels, left part, Apéry levels, profile -/

/-- The integer interval `I_j = [jm-ρ,(j+1)m-ρ)`. -/
noncomputable def levelIco (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ :=
  Finset.Ico (j * mult S - rho S) ((j + 1) * mult S - rho S)

/-- `S_j = S ∩ I_j`. -/
noncomputable def Slevel (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (levelIco S j).filter (fun x => x ∈ S)

/-- `P_j = P ∩ S_j`, where `P` is the set of primitive elements. -/
noncomputable def Plevel (S : AddSubmonoid ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Slevel S j).filter (IsPrimitive S)

/-- `D_q = S_q \ P`. -/
noncomputable def Dq (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Slevel S (q S)).filter (fun x => ¬ IsPrimitive S x)

/-- `α_i`: `|X_i|` for `i < q`, `|X_q \ P|` for `i = q`, `0` otherwise. -/
noncomputable def alpha (S : AddSubmonoid ℕ) (i : ℕ) : ℕ := by
  classical
  exact if i < q S then (Xlevel S i).card
    else if i = q S then ((Xlevel S (q S)).filter (fun x => ¬ IsPrimitive S x)).card
    else 0

/-- `X_q` filtered by primitive elements. -/
noncomputable def XqPrim (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Xlevel S (q S)).filter (fun x => IsPrimitive S x)

/-- `X_q` filtered by non-primitive elements. -/
noncomputable def XqDec (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact (Xlevel S (q S)).filter (fun x => ¬ IsPrimitive S x)

/-- `n = |P ∩ L|`. -/
noncomputable def nLeft (S : AddSubmonoid ℕ) : ℕ := (Pleft S).card

/-- `d_q = |D_q|`. -/
noncomputable def dqT (S : AddSubmonoid ℕ) : ℕ := (Dq S).card

lemma mem_levelIco {j x : ℕ} :
    x ∈ levelIco S j ↔ j * mult S - rho S ≤ x ∧ x < (j + 1) * mult S - rho S := by
  simp [levelIco, Finset.mem_Ico]

lemma mem_Slevel {j x : ℕ} :
    x ∈ Slevel S j ↔ x ∈ S ∧ x ∈ levelIco S j := by
  classical
  simp [Slevel, Finset.mem_filter, and_comm]

lemma mem_Plevel {j x : ℕ} :
    x ∈ Plevel S j ↔ x ∈ Slevel S j ∧ IsPrimitive S x := by
  classical
  simp [Plevel, Finset.mem_filter]

lemma mem_Dq {x : ℕ} :
    x ∈ Dq S ↔ x ∈ Slevel S (q S) ∧ ¬ IsPrimitive S x := by
  classical
  simp [Dq, Finset.mem_filter]

lemma mem_apery_finset (hS : S.IsNumericalSemigroup) {n x : ℕ} :
    x ∈ apery S n ↔ x ∈ S.aperySet n := by
  classical
  unfold apery
  have hfin : (S.aperySet n).Finite := hS.finite_aperySet
  rw [dif_pos hfin]
  simp [Set.Finite.mem_toFinset]

lemma mem_Xlevel' (hS : S.IsNumericalSemigroup) {j x : ℕ} :
    x ∈ Xlevel S j ↔ x ∈ S.aperySet (mult S) ∧ inLevel S j x := by
  classical
  unfold Xlevel
  simp [mem_apery_finset S hS, Finset.mem_filter]

/-- `X_j` is disjoint across levels. -/
lemma Xlevel_disjoint (hS : S.IsNumericalSemigroup) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Xlevel S i) (Xlevel S j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := (mem_Xlevel' S hS).1 hxi
  have hj := (mem_Xlevel' S hS).1 hxj
  unfold inLevel at hi hj
  have hm := mult_pos S hS
  have hr := rho_lt_mult S hS
  -- intervals are disjoint
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : i + 1 ≤ j := by omega
    have hupper : (i + 1) * mult S - rho S ≤ j * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right (mult S) hstep) (rho S)
    omega
  · have hstep : j + 1 ≤ i := by omega
    have hupper : (j + 1) * mult S - rho S ≤ i * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right (mult S) hstep) (rho S)
    omega

/-- Every Apéry element lies below `c+m = (q+1)m-ρ`. -/
lemma apery_lt_conductor_add_mult (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.aperySet (mult S)) : x < conductor S + mult S := by
  have hpos : mult S ≠ 0 := (mult_pos S hS).ne'
  have hmax := hS.isGreatest_aperySet (S := S) (n := mult S) hpos
  have hxle : x ≤ conductor S + mult S - 1 := hmax.2 hx
  have hm := mult_pos S hS
  omega

/-- Every Apéry element belongs to exactly one level `I_0,...,I_q`. -/
lemma exists_mem_Xlevel (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.aperySet (mult S)) :
    ∃ j ≤ q S, x ∈ Xlevel S j := by
  have hm := mult_pos S hS
  have hr := rho_lt_mult S hS
  have hbound : (q S + 1) * mult S - rho S = conductor S + mult S := by
    rw [show (q S + 1) * mult S = q S * mult S + mult S by ring,
        ← conductor_add_rho S hS]
    omega
  have hlt : x < (q S + 1) * mult S - rho S := by
    rw [hbound]
    exact apery_lt_conductor_add_mult S hS hx
  let j := (x + rho S) / mult S
  have hjdiv := Nat.div_add_mod (x + rho S) (mult S)
  have hjrem : (x + rho S) % mult S < mult S := Nat.mod_lt _ hm
  have hjmul : j * mult S ≤ x + rho S := by
    change ((x + rho S) / mult S) * mult S ≤ x + rho S
    exact Nat.div_mul_le_self _ _
  have hxlt : x + rho S < (j + 1) * mult S := by
    have h : j * mult S + (x + rho S) % mult S = x + rho S := by
      change ((x + rho S) / mult S) * mult S + (x + rho S) % mult S = x + rho S
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hstep : (j + 1) * mult S = j * mult S + mult S := by ring
    omega
  have hbase : j * mult S - rho S ≤ x := by omega
  have hupper : x < (j + 1) * mult S - rho S := by omega
  have hjle : j ≤ q S := by
    by_contra hgt
    have hq1 : q S + 1 ≤ j := by omega
    have hle : (q S + 1) * mult S ≤ j * mult S := Nat.mul_le_mul_right _ hq1
    omega
  refine ⟨j, hjle, ?_⟩
  rw [mem_Xlevel' S hS]
  exact ⟨hx, by unfold inLevel; exact ⟨hbase, hupper⟩⟩

/-- The Apéry set is the disjoint union of its level pieces `X_0,...,X_q`. -/
lemma apery_eq_biUnion_Xlevel (hS : S.IsNumericalSemigroup) :
    apery S (mult S) = (Finset.range (q S + 1)).biUnion (fun j => Xlevel S j) := by
  classical
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    have hx' : x ∈ S.aperySet (mult S) := (mem_apery_finset S hS).1 hx
    obtain ⟨j, hjle, hxj⟩ := exists_mem_Xlevel S hS hx'
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), hxj⟩
  · rintro ⟨j, -, hxj⟩
    have hxap := (mem_Xlevel' S hS).1 hxj |>.1
    exact (mem_apery_finset S hS).2 hxap

lemma card_apery_eq_sum_Xlevel (hS : S.IsNumericalSemigroup) :
    (apery S (mult S)).card = ∑ j ∈ Finset.range (q S + 1), (Xlevel S j).card := by
  classical
  rw [apery_eq_biUnion_Xlevel S hS]
  rw [Finset.card_biUnion]
  intro i hi j hj hij
  simpa [Function.onFun] using Xlevel_disjoint S hS hij

/-! ## The left part `L` and the recurrence `|S_i| = |S_{i-1}| + α_i` -/

lemma L_eq_biUnion_Slevel (hS : S.IsNumericalSemigroup) :
    L S = (Finset.range (q S)).biUnion (fun j => Slevel S j) := by
  classical
  ext x
  rw [Finset.mem_biUnion, mem_L_iff]
  constructor
  · rintro ⟨hxS, hxc⟩
    -- choose level j = (x+rho)/m; then j < q
    have hm := mult_pos S hS
    have hr := rho_lt_mult S hS
    let j := (x + rho S) / mult S
    have hdiv : j * mult S + (x + rho S) % mult S = x + rho S := by
      change ((x + rho S) / mult S) * mult S + (x + rho S) % mult S = x + rho S
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hrem : (x + rho S) % mult S < mult S := Nat.mod_lt _ hm
    have hjmul : j * mult S ≤ x + rho S := by
      have := Nat.div_mul_le_self (x + rho S) (mult S); simpa [j, Nat.mul_comm] using this
    have hlt : x + rho S < (j + 1) * mult S := by
      have hstep : (j + 1) * mult S = j * mult S + mult S := by ring
      omega
    have hbase : j * mult S - rho S ≤ x := by omega
    have hupper : x < (j + 1) * mult S - rho S := by omega
    have hc_eq : conductor S = q S * mult S - rho S := conductor_eq_q_mul_sub_rho S hS
    have hjlt : j < q S := by
      by_contra hge
      have hqle : q S ≤ j := by omega
      have hle : q S * mult S ≤ j * mult S := Nat.mul_le_mul_right _ hqle
      have hxrho : x + rho S < q S * mult S := by
        rw [← conductor_add_rho S hS]
        omega
      omega
    refine ⟨j, Finset.mem_range.mpr hjlt, ?_⟩
    rw [mem_Slevel]
    refine ⟨hxS, ?_⟩
    rw [mem_levelIco]
    exact ⟨hbase, hupper⟩
  · rintro ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    have hx := (mem_Slevel S).1 hxj
    refine ⟨hx.1, ?_⟩
    have hlev := (mem_levelIco S).1 hx.2
    have hc_eq : conductor S = q S * mult S - rho S := conductor_eq_q_mul_sub_rho S hS
    have hm := mult_pos S hS
    have hle : (j + 1) * mult S ≤ q S * mult S := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    have : x < q S * mult S - rho S := by
      have hsub : (j + 1) * mult S - rho S ≤ q S * mult S - rho S :=
        Nat.sub_le_sub_right hle (rho S)
      omega
    omega

lemma card_L_eq_sum_Slevel (hS : S.IsNumericalSemigroup) :
    (L S).card = ∑ j ∈ Finset.range (q S), (Slevel S j).card := by
  classical
  rw [L_eq_biUnion_Slevel S hS, Finset.card_biUnion]
  intro i hi j hj hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi' := (mem_Slevel S).1 hxi
  have hj' := (mem_Slevel S).1 hxj
  have hli := (mem_levelIco S).1 hi'.2
  have hlj := (mem_levelIco S).1 hj'.2
  have hm := mult_pos S hS
  have hrr := rho_lt_mult S hS
  have hne : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
  rcases hne with hlt | hgt
  · have hstep : i + 1 ≤ j := by omega
    have hupper : (i + 1) * mult S - rho S ≤ j * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hstep) (rho S)
    omega
  · have hstep : j + 1 ≤ i := by omega
    have hupper : (j + 1) * mult S - rho S ≤ i * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hstep) (rho S)
    omega

/-- The `i`-th level recurrence: `S_i = (m + S_{i-1}) ⊔ X_i` for `1 ≤ i ≤ q-1`. -/
lemma Slevel_eq_image_add_union (hS : S.IsNumericalSemigroup) {i : ℕ}
    (hi1 : 1 ≤ i) (hiq : i < q S) :
    Slevel S i = (Slevel S (i - 1)).image (fun x => x + mult S) ∪ Xlevel S i := by
  classical
  ext x
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    have hxS := (mem_Slevel S).1 hx
    have hxlev := (mem_levelIco S).1 hxS.2
    by_cases hxm : x - mult S ∈ S
    · left
      have hxpos : 0 < x := by
        by_contra hzero
        have hx0 : x = 0 := Nat.eq_zero_of_not_pos hzero
        subst hx0
        have hle : mult S ≤ i * mult S := by
          calc mult S = 1 * mult S := by rw [one_mul]
            _ ≤ i * mult S := Nat.mul_le_mul_right (mult S) hi1
        have hpos : 0 < i * mult S - rho S :=
          Nat.sub_pos_of_lt (lt_of_lt_of_le (rho_lt_mult S hS) hle)
        exact (Nat.not_lt_of_ge hxlev.1) hpos
      have hxge : mult S ≤ x :=
        numericalMultiplicity_le (S := S) hxS.1 hxpos
      refine ⟨x - mult S, ?_, ?_⟩
      · rw [mem_Slevel]
        refine ⟨hxm, ?_⟩
        rw [mem_levelIco]
        have hm := mult_pos S hS
        have hrr := rho_lt_mult S hS
        have hsubmul := sub_one_mul_add S hi1
        have hsubeq : i - 1 + 1 = i := by omega
        have hstep : (i + 1) * mult S = i * mult S + mult S := by ring
        rw [hsubeq]
        constructor
        · omega
        · omega
      · exact Nat.sub_add_cancel hxge
    · right
      rw [mem_Xlevel' S hS]
      refine ⟨?_, ?_⟩
      · -- x is Apéry
        rw [mem_aperySet]
        refine ⟨hxS.1, ?_⟩
        -- TauCeti's apérySet condition: ∀ t∈S, t+m ≠ x
        intro t ht htm
        apply hxm
        have : x - mult S = t := by omega
        rw [this]; exact ht
      · unfold inLevel
        exact hxlev
  · rintro (⟨y, hy, rfl⟩ | hxX)
    · rw [mem_Slevel] at hy ⊢
      rcases hy with ⟨hyS, hylev⟩
      rw [mem_levelIco] at hylev ⊢
      refine ⟨S.add_mem hyS (mult_mem S hS), ?_⟩
      have hm := mult_pos S hS
      have hrr := rho_lt_mult S hS
      have hsub : i - 1 + 1 = i := by omega
      have hsubmul := sub_one_mul_add S hi1
      have hstep : (i + 1) * mult S = i * mult S + mult S := by ring
      rw [hsub] at hylev
      constructor
      · omega
      · omega
    · have hx := (mem_Xlevel' S hS).1 hxX
      rw [mem_Slevel]
      refine ⟨hx.1.1, ?_⟩
      exact (mem_levelIco S).2 hx.2


/-! ## Assembly of Proposition 4.5 (for `q ≥ 2`) -/

lemma levelIco_q_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    levelIco S (q S) = Finset.Ico (conductor S) (conductor S + mult S) := by
  ext x
  rw [mem_levelIco, Finset.mem_Ico]
  have hc : conductor S = q S * mult S - rho S := conductor_eq_q_mul_sub_rho S hS
  have hbound : (q S + 1) * mult S - rho S = conductor S + mult S := by
    rw [show (q S + 1) * mult S = q S * mult S + mult S by ring,
        ← conductor_add_rho S hS]
    omega
  rw [← hc, hbound]

lemma Slevel_q_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Slevel S (q S) = Finset.Ico (conductor S) (conductor S + mult S) := by
  classical
  ext x
  simp only [Slevel, Finset.mem_filter]
  rw [levelIco_q_eq S hS, Finset.mem_Ico]
  constructor
  · rintro ⟨hIco, _⟩; exact hIco
  · intro hIco; exact ⟨hIco, mem_of_numericalConductor_le hS hIco.1⟩

lemma card_Slevel_q (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (Slevel S (q S)).card = mult S := by
  rw [Slevel_q_eq S hS, Nat.card_Ico]
  exact Nat.add_sub_cancel_left (conductor S) (mult S)

lemma Xlevel_zero_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Xlevel S 0 = {0} := by
  classical
  ext x
  rw [Finset.mem_singleton, mem_Xlevel' S hS]
  constructor
  · rintro ⟨hxap, hxlev⟩
    unfold inLevel at hxlev
    have hm := mult_pos S hS
    have hxS : x ∈ S := hxap.1
    have hr := rho_lt_mult S hS
    by_contra hx0
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxge : mult S ≤ x := numericalMultiplicity_le (S := S) hxS hxpos
    omega
  · rintro rfl
    have hm := mult_pos S hS
    refine ⟨?_, ?_⟩
    · rw [mem_aperySet]
      refine ⟨S.zero_mem, ?_⟩
      intro t ht htm
      have hpos : 0 < t := by
        by_contra hz
        have ht0 : t = 0 := Nat.eq_zero_of_not_pos hz
        subst ht0
        omega
      have := numericalMultiplicity_le (S := S) ht hpos
      omega
    · unfold inLevel
      have hr := rho_lt_mult S hS
      omega

lemma alpha_zero (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 1 ≤ q S) : alpha S 0 = 1 := by
  unfold alpha
  rw [if_pos (by omega), Xlevel_zero_eq S hS]
  simp

lemma alpha_of_lt (S : AddSubmonoid ℕ) {i : ℕ} (hi : i < q S) :
    alpha S i = (Xlevel S i).card := by
  unfold alpha
  rw [if_pos hi]

lemma alpha_q_eq (S : AddSubmonoid ℕ) :
    alpha S (q S) = (XqDec S).card := by
  unfold alpha XqDec
  rw [if_neg (Nat.lt_irrefl _), if_pos rfl]

lemma Plevel_q_eq_filter (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ q S) :
    Plevel S (q S) = XqPrim S := by
  classical
  unfold XqPrim
  ext x
  rw [mem_Plevel]
  constructor
  · rintro ⟨hxSl, hxprim⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hxprim⟩
    rw [mem_Xlevel' S hS]
    have hxSl' := (mem_Slevel S).1 hxSl
    have hxlev := (mem_levelIco S).1 hxSl'.2
    have hm := mult_pos S hS
    have hrr := rho_lt_mult S hS
    have hxgt : mult S < x := by
      have hlow : 2 * mult S - rho S ≤ x := by
        have hle : 2 * mult S ≤ q S * mult S := Nat.mul_le_mul_right _ hq
        omega
      omega
    refine ⟨?_, by unfold inLevel; exact hxlev⟩
    rw [mem_aperySet]
    refine ⟨hxSl'.1, ?_⟩
    intro t ht htm
    have htpos : 0 < t := by
      by_contra hz
      have ht0 : t = 0 := Nat.eq_zero_of_not_pos hz
      subst ht0
      omega
    have hxeq : x = mult S + t := by omega
    exact hxprim.2.2 (mult S) t (mult_mem S hS) ht (mult_pos S hS) htpos hxeq
  · intro hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxX, hxprim⟩
    have hxap := (mem_Xlevel' S hS).1 hxX
    refine ⟨?_, hxprim⟩
    rw [mem_Slevel]
    exact ⟨hxap.1.1, (mem_levelIco S).2 hxap.2⟩

lemma card_Xlevel_q_eq_alpha_add_Plevel (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ q S) :
    (Xlevel S (q S)).card = alpha S (q S) + (Plevel S (q S)).card := by
  classical
  rw [alpha_q_eq, Plevel_q_eq_filter S hS hq]
  have h := Finset.card_filter_add_card_filter_not
    (s := Xlevel S (q S)) (p := fun x => IsPrimitive S x)
  have hXqPrim : (Xlevel S (q S)).filter (fun x => IsPrimitive S x) = XqPrim S := rfl
  have hXqDec : (Xlevel S (q S)).filter (fun x => ¬ IsPrimitive S x) = XqDec S := rfl
  rw [hXqPrim, hXqDec] at h
  omega

lemma card_Dq_add_Plevel_q (S : AddSubmonoid ℕ) :
    (Plevel S (q S)).card + (Dq S).card = (Slevel S (q S)).card := by
  classical
  unfold Dq
  have hP : Plevel S (q S) = (Slevel S (q S)).filter (fun x => IsPrimitive S x) := by
    ext x; simp [mem_Plevel, Finset.mem_filter]
  rw [hP]
  have h := Finset.card_filter_add_card_filter_not
    (s := Slevel S (q S)) (p := fun x => IsPrimitive S x)
  omega

/-- Proposition 4.5(4): `d_q = ∑_{i=0}^q α_i` for `q ≥ 2`. -/
theorem proposition_4_5_dq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ q S) :
    dqT S = ∑ i ∈ Finset.range (q S + 1), alpha S i := by
  classical
  have hm : (apery S (mult S)).card = mult S := by
    exact apery_card S hS (mult_mem S hS)
  have hpart := card_apery_eq_sum_Xlevel S hS
  rw [Finset.sum_range_succ] at hpart
  have hsum_lt : (∑ i ∈ Finset.range (q S), (Xlevel S i).card)
      = ∑ i ∈ Finset.range (q S), alpha S i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [alpha_of_lt S (Finset.mem_range.mp hi)]
  rw [hsum_lt] at hpart
  have hXq := card_Xlevel_q_eq_alpha_add_Plevel S hS hq
  have hSq := card_Slevel_q S hS
  have hDq := card_Dq_add_Plevel_q S
  have hPq : (Plevel S (q S)).card + (Dq S).card = mult S := by
    rw [hDq, hSq]
  rw [Finset.sum_range_succ]
  unfold dqT
  -- m = sum alpha_<q + alpha_q + |Plevel_q| and m = |Plevel_q| + dqT
  omega


lemma Slevel_zero_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Slevel S 0 = {0} := by
  classical
  ext x
  rw [Finset.mem_singleton, mem_Slevel, mem_levelIco]
  constructor
  · rintro ⟨hxS, hxlow, hxup⟩
    have hm := mult_pos S hS
    have hr := rho_lt_mult S hS
    by_contra hx0
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxge : mult S ≤ x := numericalMultiplicity_le (S := S) hxS hxpos
    omega
  · rintro rfl
    refine ⟨S.zero_mem, ?_, ?_⟩
    · simp
    · have hr := rho_lt_mult S hS
      omega

/-- Prefix formula: for `i < q`, `|S_i| = ∑_{j=0}^{i} α_j`. -/
lemma card_Slevel_prefix (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    ∀ {i : ℕ}, i < q S →
      (Slevel S i).card = ∑ j ∈ Finset.range (i + 1), alpha S j := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [Slevel_zero_eq S hS, Finset.card_singleton, Finset.sum_range_one]
      have hq : 1 ≤ q S := by omega
      exact (alpha_zero S hS hq).symm
  | succ i ih =>
      intro hi
      have hi' : i < q S := by omega
      have hstep := Slevel_eq_image_add_union S hS (i := i + 1) (by omega) hi
      rw [show i + 1 - 1 = i by omega] at hstep
      have hdisj : Disjoint ((Slevel S i).image (fun x => x + mult S)) (Xlevel S (i + 1)) := by
        rw [Finset.disjoint_left]
        intro x hxim hxX
        rw [Finset.mem_image] at hxim
        rcases hxim with ⟨y, hy, rfl⟩
        have hyS := (mem_Slevel S).1 hy |>.1
        have hxap := (mem_Xlevel' S hS).1 hxX |>.1
        exact hxap.2 y hyS rfl
      have hinj : Function.Injective (fun x : ℕ => x + mult S) :=
        fun a b h => Nat.add_right_cancel h
      rw [hstep, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj, ih hi']
      rw [Finset.sum_range_succ, ← alpha_of_lt S hi]
      simp only [Finset.sum_range_succ]

lemma sum_prefix_identity (f : ℕ → ℕ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n,
        ∑ j ∈ Finset.range (i + 1), f j)
      = ∑ j ∈ Finset.range n, (n - j) * f j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hL : (∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (i + 1), f j)
          = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), f j)
            + ∑ j ∈ Finset.range (n + 1), f j := by
        rw [Finset.sum_range_succ]
      have hR : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * f j)
          = (∑ j ∈ Finset.range n, (n + 1 - j) * f j) + f n := by
        rw [Finset.sum_range_succ]
        have h1 : n + 1 - n = 1 := by omega
        rw [h1, one_mul]
      have hcoef : (∑ j ∈ Finset.range n, (n - j) * f j)
          + (∑ j ∈ Finset.range n, f j)
          = ∑ j ∈ Finset.range n, (n + 1 - j) * f j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < n := Finset.mem_range.mp hj
        have : n + 1 - j = (n - j) + 1 := by omega
        rw [this, Nat.add_mul, one_mul]
      rw [hL, ih, hR, Finset.sum_range_succ]
      rw [← add_assoc, hcoef]

/-- Proposition 4.5(5): `|L| = ∑_{i=0}^{q-1} (q-i) α_i` for `q ≥ 2`. -/
theorem proposition_4_5_L_card (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ q S) :
    (L S).card = ∑ i ∈ Finset.range (q S), (q S - i) * alpha S i := by
  classical
  rw [card_L_eq_sum_Slevel S hS]
  have hprefix : ∀ i ∈ Finset.range (q S),
      (Slevel S i).card = ∑ j ∈ Finset.range (i + 1), alpha S j := by
    intro i hi
    exact card_Slevel_prefix S hS (Finset.mem_range.mp hi)
  calc
    (∑ i ∈ Finset.range (q S), (Slevel S i).card)
        = ∑ i ∈ Finset.range (q S), ∑ j ∈ Finset.range (i + 1), alpha S j := by
          apply Finset.sum_congr rfl; intro i hi; exact hprefix i hi
    _ = ∑ j ∈ Finset.range (q S), (q S - j) * alpha S j :=
          sum_prefix_identity (alpha S) (q S)

end TauCetiPath
end NumericalSemigroup

import NumericalSemigroup.Paper30S4
import NumericalSemigroup.Paper30Recalled

/-!
# Discharging `rec:s4-thm47` in the Paper 30 recalled-input interface

Transfers the combinatorial theorem `Paper30Recalled.d_mul_stdCard_le_ell2Card`
(to exponent vectors indexed by `Fin d`) to the `Finsupp` exponent interface of
`NumericalSemigroup.Paper30.Recalled`, proving `RecS4Thm47`.
-/

open scoped BigOperators

namespace Paper30RecalledBridge

open Paper30Recalled
open NumericalSemigroup.Paper30.Recalled

noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Transport exponent vectors `Fin d → ℕ` to `σ →₀ ℕ` along an equivalence. -/
def toExp {d : ℕ} (ex : σ ≃ Fin d) (u : Fin d → ℕ) : Exp σ :=
  Finsupp.equivFunOnFinite.symm (fun s => u (ex s))

/-- The inverse transport. -/
def toVec {d : ℕ} (ex : σ ≃ Fin d) (f : Exp σ) : Fin d → ℕ :=
  fun i => f (ex.symm i)

variable {d : ℕ} (ex : σ ≃ Fin d)

lemma toExp_add (u v : Fin d → ℕ) :
    toExp ex (u + v) = toExp ex u + toExp ex v := by
  ext s
  simp [toExp, Finsupp.equivFunOnFinite_symm_coe]

lemma toVec_toExp (u : Fin d → ℕ) : toVec ex (toExp ex u) = u := by
  ext i
  simp [toVec, toExp, Finsupp.equivFunOnFinite_symm_coe]

lemma toExp_toVec (f : Exp σ) : toExp ex (toVec ex f) = f := by
  unfold toExp toVec
  have h : (fun s : σ => f (ex.symm (ex s))) = (⇑f : σ → ℕ) := by
    ext s; simp
  rw [h, Finsupp.equivFunOnFinite_symm_coe]

lemma toExp_injective : Function.Injective (toExp ex (σ := σ)) := by
  intro u v h
  have := congrArg (toVec ex) h
  simpa [toVec_toExp] using this

lemma toExp_single (i : Fin d) (x : ℕ) :
    toExp ex (Pi.single i x) = Finsupp.single (ex.symm i) x := by
  unfold toExp
  have h : (fun s : σ => (Pi.single i x : Fin d → ℕ) (ex s)) =
      Pi.single (ex.symm i) x := by
    ext s
    by_cases hs : s = ex.symm i
    · subst hs; simp
    · have h' : ex s ≠ i := fun hh => hs (by rw [← hh, Equiv.symm_apply_apply])
      simp [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne h']
  rw [h, Finsupp.equivFunOnFinite_symm_single]

/-- **`rec:s4-thm47`** in the `Finsupp` exponent interface, proved from
`Paper30Recalled.d_mul_stdCard_le_ell2Card`. -/
theorem recS4Thm47 (K : Type*) [Field K] : RecS4Thm47 K := by
  intro σ _ _ E hup hzd
  classical
  let d := Fintype.card σ
  let ex : σ ≃ Fin d := Fintype.equivFin σ
  let I : Set (Fin d → ℕ) := {u | toExp ex u ∈ E}
  let a : Fin d → ℕ := fun i => Classical.choose (hzd (ex.symm i))
  have hupI : Up I := by
    intro u v huv hu
    let c : Fin d → ℕ := fun i => v i - u i
    have hv : v = u + c := by
      funext i
      have hle : u i ≤ v i := huv i
      simp only [c, Pi.add_apply]
      omega
    have hvc : toExp ex v = toExp ex u + toExp ex c := by rw [hv, toExp_add]
    show toExp ex v ∈ E
    rw [hvc]
    exact hup hu
  have hpI : PureBound I a := by
    intro i
    have hs := Classical.choose_spec (hzd (ex.symm i))
    show toExp ex (Pi.single i (a i)) ∈ E
    rw [toExp_single]
    exact hs.2
  have hmain := d_mul_stdCard_le_ell2Card d I a hupI hpI
  -- identification of `stdCard` with `polyEll`
  have hstd : stdCard I a = polyEll E := by
    let e1 : {u : Fin d → ℕ // u ∉ I} ≃ ↥(stdSet I a) :=
      { toFun := fun x => ⟨x.1, (mem_stdSet_iff hupI hpI).2 x.2⟩
        invFun := fun y => ⟨y.1, (mem_stdSet_iff hupI hpI).1 y.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
    let e2 : {u : Fin d → ℕ // u ∉ I} ≃ {e : Exp σ // e ∉ E} :=
      { toFun := fun x => ⟨toExp ex x.1, fun h => x.2 h⟩
        invFun := fun y => ⟨toVec ex y.1, fun h => y.2 (by
          have h' : toExp ex (toVec ex y.1) ∈ E := h
          rw [toExp_toVec] at h'
          exact h')⟩
        left_inv := fun x => Subtype.ext (toVec_toExp ex x.1)
        right_inv := fun y => Subtype.ext (toExp_toVec ex y.1) }
    have hc1 : Nat.card {u : Fin d → ℕ // u ∉ I} = (stdSet I a).card := by
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hc2 : Nat.card {u : Fin d → ℕ // u ∉ I} = Nat.card {e : Exp σ // e ∉ E} :=
      Nat.card_congr e2
    show (stdSet I a).card = polyEll E
    rw [← hc1, hc2]
    rfl
  -- identification of `ell2Card` with `polyEllII2`
  have hell : ell2Card I a = polyEllII2 E := by
    have hI2 : ∀ u : Fin d → ℕ, u ∈ I2 I ↔ toExp ex u ∈ sumset E := by
      intro u
      constructor
      · rintro ⟨v, w, hv, hw, hsum⟩
        refine ⟨toExp ex v, hv, toExp ex w, hw, ?_⟩
        rw [← toExp_add, hsum]
      · rintro ⟨b1, hb1, b2, hb2, hsum⟩
        refine ⟨toVec ex b1, toVec ex b2, ?_, ?_, ?_⟩
        · show toExp ex (toVec ex b1) ∈ E
          rw [toExp_toVec]; exact hb1
        · show toExp ex (toVec ex b2) ∈ E
          rw [toExp_toVec]; exact hb2
        · apply toExp_injective ex
          rw [toExp_add, toExp_toVec, toExp_toVec, hsum]
    let e3 : ↥(ell2Set I a) ≃ {u : Fin d → ℕ // u ∈ I ∧ u ∉ I2 I} :=
      { toFun := fun x => ⟨x.1, (mem_ell2Set_iff hupI hpI).1 x.2⟩
        invFun := fun y => ⟨y.1, (mem_ell2Set_iff hupI hpI).2 y.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
    let e4 : {u : Fin d → ℕ // u ∈ I ∧ u ∉ I2 I} ≃
        {e : Exp σ // e ∈ E ∧ e ∉ sumset E} :=
      { toFun := fun x => ⟨toExp ex x.1, x.2.1, fun h => x.2.2 ((hI2 x.1).2 h)⟩
        invFun := fun y =>
          ⟨toVec ex y.1,
            (by
              show toExp ex (toVec ex y.1) ∈ E
              rw [toExp_toVec]; exact y.2.1),
            (by
              show toVec ex y.1 ∉ I2 I
              intro h
              have hh := (hI2 (toVec ex y.1)).1 h
              rw [toExp_toVec] at hh
              exact y.2.2 hh)⟩
        left_inv := fun x => Subtype.ext (toVec_toExp ex x.1)
        right_inv := fun y => Subtype.ext (toExp_toVec ex y.1) }
    have hc1 : Nat.card ↥(ell2Set I a) = (ell2Set I a).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hc2 : Nat.card ↥(ell2Set I a) =
        Nat.card {e : Exp σ // e ∈ E ∧ e ∉ sumset E} := by
      rw [Nat.card_congr e3, Nat.card_congr e4]
    show (ell2Set I a).card = polyEllII2 E
    rw [← hc1, hc2]
    rfl
  rw [← hstd, ← hell]
  simpa [d] using hmain


/-! ## Lemma 4.8 in the `Finsupp` interface -/

/-- Equivalence `Option (Fin d) ≃ Fin (d+1)` sending `none` to the last
coordinate and `some i` to `i.castSucc`. -/
def optFinEquiv (d : ℕ) : Option (Fin d) ≃ Fin (d+1) where
  toFun
    | none => Fin.last d
    | some i => i.castSucc
  invFun j := Fin.lastCases none some j
  left_inv x := by
    cases x with
    | none => simp [Fin.lastCases_last]
    | some i => simp [Fin.lastCases_castSucc]
  right_inv j := by
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.lastCases_last]
    · intro i; simp [Fin.lastCases_castSucc]

@[simp] lemma optFinEquiv_none (d : ℕ) : optFinEquiv d none = Fin.last d := rfl

@[simp] lemma optFinEquiv_some (d : ℕ) (i : Fin d) :
    optFinEquiv d (some i) = i.castSucc := rfl

@[simp] lemma optFinEquiv_symm_last (d : ℕ) :
    (optFinEquiv d).symm (Fin.last d) = none := by
  simp [optFinEquiv]

/-- Transport `Vec d` to `Exp (Fin d)` along the identity equivalence. -/
noncomputable def toExpId {d : ℕ} (v : Fin d → ℕ) : Exp (Fin d) :=
  toExp (Equiv.refl (Fin d)) v

lemma toExp_id_opt_snoc_zero (d : ℕ) (v : Fin d → ℕ) :
    toExp (optFinEquiv d) (snocVec v 0) = liftY (toExpId v) := by
  ext s
  cases s with
  | none => simp [toExp, toExpId, liftY, Finsupp.embDomain_apply]
  | some i => simp [toExp, toExpId, liftY, Finsupp.embDomain_apply]

lemma toExp_eLast (d : ℕ) :
    toExp (optFinEquiv d) (eLast d) = Finsupp.single none 1 := by
  unfold eLast
  rw [toExp_single]
  simp [optFinEquiv_symm_last]

/-- **`rec:s4-lem48`** in the `Finsupp` exponent interface, proved from
`Paper30Recalled.stdCard_cutInit_le_cutC2D`. -/
theorem recS4Lem48 (K : Type*) [Field K] : RecS4Lem48 K := by
  intro d E hup hzd
  classical
  let ex : Option (Fin d) ≃ Fin (d+1) := optFinEquiv d
  let I : Set (Vec (d+1)) := {u | toExp ex u ∈ E}
  let a : Vec (d+1) := fun i => Classical.choose (hzd (ex.symm i))
  have hupI : Up I := by
    intro u v huv hu
    let c : Vec (d+1) := fun i => v i - u i
    have hv : v = u + c := by
      funext i
      have hle : u i ≤ v i := huv i
      simp only [c, Pi.add_apply]
      omega
    have hvc : toExp ex v = toExp ex u + toExp ex c := by rw [hv, toExp_add]
    show toExp ex v ∈ E
    rw [hvc]
    exact hup hu
  have hpI : PureBound I a := by
    intro i
    have hs := Classical.choose_spec (hzd (ex.symm i))
    show toExp ex (Pi.single i (a i)) ∈ E
    rw [toExp_single]
    exact hs.2
  have hmain := stdCard_cutInit_le_cutC2D I a hupI hpI
  -- transport facts for the colon and its square
  have hcolon : ∀ w : Vec (d+1), w ∈ cutColon I ↔ toExp ex w ∈ colonExp E none := by
    intro w
    have hiff : w ∈ cutColon I ↔ w + eLast d ∈ I := Iff.rfl
    rw [hiff]
    show (w + eLast d ∈ I) ↔ toExp ex w ∈ colonExp E none
    have h1 : w + eLast d ∈ I ↔ toExp ex (w + eLast d) ∈ E := Iff.rfl
    rw [h1, toExp_add, toExp_eLast]
    rfl
  have hI2colon : ∀ w : Vec (d+1),
      w ∈ I2 (cutColon I) ↔ toExp ex w ∈ sumset (colonExp E none) := by
    intro w
    constructor
    · rintro ⟨p, q, hp, hq, hsum⟩
      refine ⟨toExp ex p, (hcolon p).mp hp, toExp ex q, (hcolon q).mp hq, ?_⟩
      rw [← toExp_add, hsum]
    · rintro ⟨b1, hb1, b2, hb2, hsum⟩
      refine ⟨toVec ex b1, toVec ex b2, ?_, ?_, ?_⟩
      · rw [hcolon, toExp_toVec]; exact hb1
      · rw [hcolon, toExp_toVec]; exact hb2
      · apply toExp_injective ex
        rw [toExp_add, toExp_toVec, toExp_toVec, hsum]
  have hI2I : ∀ w : Vec (d+1), w ∈ I2 I ↔ toExp ex w ∈ sumset E := by
    intro w
    constructor
    · rintro ⟨p, q, hp, hq, hsum⟩
      refine ⟨toExp ex p, hp, toExp ex q, hq, ?_⟩
      rw [← toExp_add, hsum]
    · rintro ⟨b1, hb1, b2, hb2, hsum⟩
      refine ⟨toVec ex b1, toVec ex b2, ?_, ?_, ?_⟩
      · show toExp ex (toVec ex b1) ∈ E
        rw [toExp_toVec]; exact hb1
      · show toExp ex (toVec ex b2) ∈ E
        rw [toExp_toVec]; exact hb2
      · apply toExp_injective ex
        rw [toExp_add, toExp_toVec, toExp_toVec, hsum]
  have hD : ∀ w : Vec (d+1),
      w ∈ cutD I ↔ toExp ex w ∈ colonExp (sumset E) none := by
    intro w
    have h1 : w ∈ cutD I ↔ w + eLast d ∈ I2 I := Iff.rfl
    rw [h1, hI2I, toExp_add, toExp_eLast]
    rfl
  -- LHS identification
  have hL : stdCard (cutInit I) (Fin.init a) =
      polyEll {e' : Exp (Fin d) | liftY e' ∈ E} := by
    let eL : ↥(stdSet (cutInit I) (Fin.init a)) ≃
        {e : Exp (Fin d) // e ∉ {e' : Exp (Fin d) | liftY e' ∈ E}} :=
      { toFun := fun x =>
          ⟨toExpId x.1, by
            have hx := (mem_stdSet_iff (cutInit_up hupI) (cutInit_pure hpI)).mp x.2
            intro h
            apply hx
            change toExp ex (snocVec x.1 0) ∈ E
            rw [toExp_id_opt_snoc_zero]
            exact h⟩
        invFun := fun y =>
          ⟨toVec (Equiv.refl (Fin d)) y.1, by
            rw [mem_stdSet_iff (cutInit_up hupI) (cutInit_pure hpI)]
            change ¬ toExp ex (snocVec (toVec (Equiv.refl (Fin d)) y.1) 0) ∈ E
            rw [toExp_id_opt_snoc_zero]
            have hback : toExpId (toVec (Equiv.refl (Fin d)) y.1) = y.1 := by
              unfold toExpId
              exact toExp_toVec (Equiv.refl (Fin d)) y.1
            rw [hback]
            exact y.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact toVec_toExp (Equiv.refl (Fin d)) x.1
        right_inv := fun y => by
          apply Subtype.ext
          show toExpId (toVec (Equiv.refl (Fin d)) y.1) = y.1
          unfold toExpId
          exact toExp_toVec (Equiv.refl (Fin d)) y.1 }
    have hc1 : Nat.card ↥(stdSet (cutInit I) (Fin.init a)) =
        (stdSet (cutInit I) (Fin.init a)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hc2 : Nat.card ↥(stdSet (cutInit I) (Fin.init a)) =
        Nat.card {e : Exp (Fin d) // e ∉ {e' : Exp (Fin d) | liftY e' ∈ E}} :=
      Nat.card_congr eL
    show (stdSet (cutInit I) (Fin.init a)).card = polyEll _
    rw [← hc1, hc2]
    rfl
  -- RHS identification
  have hR : (cutC2D I a).card =
      polyEllQuot (sumset (colonExp E none)) (colonExp (sumset E) none) := by
    let eR : ↥(cutC2D I a) ≃
        {e : Exp (Option (Fin d)) //
          e ∈ sumset (colonExp E none) ∧ e ∉ colonExp (sumset E) none} :=
      { toFun := fun x =>
          ⟨toExp ex x.1, by
            have hx := (mem_cutC2D_iff hupI hpI).mp x.2
            exact ⟨(hI2colon x.1).mp hx.1, fun h => hx.2 ((hD x.1).mpr h)⟩⟩
        invFun := fun y =>
          ⟨toVec ex y.1, by
            rw [mem_cutC2D_iff hupI hpI]
            constructor
            · rw [hI2colon, toExp_toVec]
              exact y.2.1
            · intro h
              have hh := (hD (toVec ex y.1)).mp h
              rw [toExp_toVec] at hh
              exact y.2.2 hh⟩
        left_inv := fun x => Subtype.ext (toVec_toExp ex x.1)
        right_inv := fun y => Subtype.ext (toExp_toVec ex y.1) }
    have hc1 : Nat.card ↥(cutC2D I a) = (cutC2D I a).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hc2 : Nat.card ↥(cutC2D I a) =
        Nat.card {e : Exp (Option (Fin d)) //
          e ∈ sumset (colonExp E none) ∧ e ∉ colonExp (sumset E) none} :=
      Nat.card_congr eR
    show (cutC2D I a).card = polyEllQuot _ _
    rw [← hc1, hc2]
    rfl
  rw [hL, hR] at hmain
  exact hmain


/-- **`rec:s4-lem45`**: definitional in the recalled-input interface
(`genCount = polyEllII2`, `cCount = polyEll`). -/
theorem recS4Lem45 (K : Type*) [Field K] : RecS4Lem45 K := by
  intro σ _ _ E hup hzd
  exact ⟨rfl, rfl⟩


/-! ## Transport lemmas for the recalled cardinalities -/

lemma stdCard_eq_polyEll_of_bij {d : ℕ} (ex : σ ≃ Fin d) (E : Set (Exp σ))
    (I : Set (Vec d)) (a : Vec d) (hupI : Up I) (hpI : PureBound I a)
    (hiff : ∀ u : Vec d, u ∈ I ↔ toExp ex u ∈ E) :
    stdCard I a = polyEll E := by
  classical
  let e1 : {u : Vec d // u ∉ I} ≃ ↥(stdSet I a) :=
    { toFun := fun x => ⟨x.1, (mem_stdSet_iff hupI hpI).2 x.2⟩
      invFun := fun y => ⟨y.1, (mem_stdSet_iff hupI hpI).1 y.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl }
  let e2 : {u : Vec d // u ∉ I} ≃ {e : Exp σ // e ∉ E} :=
    { toFun := fun x => ⟨toExp ex x.1, fun h => x.2 ((hiff x.1).mpr h)⟩
      invFun := fun y => ⟨toVec ex y.1, fun h => by
        have hh := (hiff (toVec ex y.1)).mp h
        rw [toExp_toVec] at hh
        exact y.2 hh⟩
      left_inv := fun x => Subtype.ext (toVec_toExp ex x.1)
      right_inv := fun y => Subtype.ext (toExp_toVec ex y.1) }
  have hc1 : Nat.card {u : Vec d // u ∉ I} = (stdSet I a).card := by
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hc2 : Nat.card {u : Vec d // u ∉ I} = Nat.card {e : Exp σ // e ∉ E} :=
    Nat.card_congr e2
  show (stdSet I a).card = polyEll E
  rw [← hc1, hc2]
  rfl

lemma ell2Card_eq_polyEllII2_of_bij {d : ℕ} (ex : σ ≃ Fin d) (E : Set (Exp σ))
    (I : Set (Vec d)) (a : Vec d) (hupI : Up I) (hpI : PureBound I a)
    (hiff : ∀ u : Vec d, u ∈ I ↔ toExp ex u ∈ E)
    (hI2iff : ∀ u : Vec d, u ∈ I2 I ↔ toExp ex u ∈ sumset E) :
    ell2Card I a = polyEllII2 E := by
  classical
  let e3 : ↥(ell2Set I a) ≃ {u : Vec d // u ∈ I ∧ u ∉ I2 I} :=
    { toFun := fun x => ⟨x.1, (mem_ell2Set_iff hupI hpI).1 x.2⟩
      invFun := fun y => ⟨y.1, (mem_ell2Set_iff hupI hpI).2 y.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl }
  let e4 : {u : Vec d // u ∈ I ∧ u ∉ I2 I} ≃
      {e : Exp σ // e ∈ E ∧ e ∉ sumset E} :=
    { toFun := fun x =>
        ⟨toExp ex x.1, (hiff x.1).mp x.2.1, fun h => x.2.2 ((hI2iff x.1).mpr h)⟩
      invFun := fun y =>
        ⟨toVec ex y.1,
          (by
            show toVec ex y.1 ∈ I
            exact (hiff _).mpr (by rw [toExp_toVec]; exact y.2.1)),
          (by
            show toVec ex y.1 ∉ I2 I
            intro h
            have hh := (hI2iff (toVec ex y.1)).mp h
            rw [toExp_toVec] at hh
            exact y.2.2 hh)⟩
      left_inv := fun x => Subtype.ext (toVec_toExp ex x.1)
      right_inv := fun y => Subtype.ext (toExp_toVec ex y.1) }
  have hc1 : Nat.card ↥(ell2Set I a) = (ell2Set I a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hc2 : Nat.card ↥(ell2Set I a) =
      Nat.card {e : Exp σ // e ∈ E ∧ e ∉ sumset E} := by
    rw [Nat.card_congr e3, Nat.card_congr e4]
  show (ell2Set I a).card = polyEllII2 E
  rw [← hc1, hc2]
  rfl

/-- **`rec:s4-prop71`** in the `Finsupp` exponent interface, proved from
`Paper30Recalled.prop71_vec`. -/
theorem recS4Prop71 (K : Type*) [Field K] : RecS4Prop71 K := by
  intro σ _ _ E hup hzd hIJ
  classical
  let d := Fintype.card σ
  let ex : σ ≃ Fin d := Fintype.equivFin σ
  let I : Set (Fin d → ℕ) := {u | toExp ex u ∈ E}
  let a : Fin d → ℕ := fun i => pureBound E (ex.symm i)
  have hupI : Up I := by
    intro u v huv hu
    let c : Fin d → ℕ := fun i => v i - u i
    have hv : v = u + c := by
      funext i
      have hle : u i ≤ v i := huv i
      simp only [c, Pi.add_apply]
      omega
    have hvc : toExp ex v = toExp ex u + toExp ex c := by rw [hv, toExp_add]
    show toExp ex v ∈ E
    rw [hvc]
    exact hup hu
  have hpI : PureBound I a := by
    intro i
    show toExp ex (Pi.single i (a i)) ∈ E
    rw [toExp_single]
    exact pureBound_mem hzd (ex.symm i)
  have hiff : ∀ u : Fin d → ℕ, u ∈ I ↔ toExp ex u ∈ E := fun u => Iff.rfl
  have hI2iff : ∀ u : Fin d → ℕ, u ∈ I2 I ↔ toExp ex u ∈ sumset E := by
    intro u
    constructor
    · rintro ⟨v, w, hv, hw, hsum⟩
      refine ⟨toExp ex v, hv, toExp ex w, hw, ?_⟩
      rw [← toExp_add, hsum]
    · rintro ⟨b1, hb1, b2, hb2, hsum⟩
      refine ⟨toVec ex b1, toVec ex b2, ?_, ?_, ?_⟩
      · show toExp ex (toVec ex b1) ∈ E
        rw [toExp_toVec]; exact hb1
      · show toExp ex (toVec ex b2) ∈ E
        rw [toExp_toVec]; exact hb2
      · apply toExp_injective ex
        rw [toExp_add, toExp_toVec, toExp_toVec, hsum]
  have hpure : ∀ e : Exp σ, e ∈ pureIdeal E ↔ toVec ex e ∈ PureSet a := by
    intro e
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨ex s, ?_⟩
      show pureBound E (ex.symm (ex s)) ≤ e (ex.symm (ex s))
      simpa using hs
    · rintro ⟨i, hi⟩
      refine ⟨ex.symm i, ?_⟩
      show pureBound E (ex.symm i) ≤ e (ex.symm i)
      simpa [a, toVec] using hi
  have hIJvec : I2 I = {u | ∃ p ∈ I, ∃ q ∈ PureSet a, p + q = u} := by
    ext u
    rw [hI2iff u]
    constructor
    · intro hu
      rw [hIJ] at hu
      rcases hu with ⟨s1, hs1, s2, hs2, hsum⟩
      refine ⟨toVec ex s1, ?_, toVec ex s2, ?_, ?_⟩
      · show toExp ex (toVec ex s1) ∈ E
        rw [toExp_toVec]; exact hs1
      · exact (hpure s2).mp hs2
      · apply toExp_injective ex
        rw [toExp_add, toExp_toVec, toExp_toVec, hsum]
    · rintro ⟨p, hpI', q, hqP, hsum⟩
      refine ⟨toExp ex p, hpI', toExp ex q, ?_, ?_⟩
      · have hqI : q ∈ I := by
          rcases hqP with ⟨i, hi⟩
          refine hupI (Pi.single i (a i) : Vec d) q ?_ (hpI i)
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [Pi.single_eq_same]
            exact hi
          · simp [Pi.single_eq_of_ne hki]
        exact hqI
      · rw [← hsum, toExp_add]
  have h71 := prop71_vec I a hupI hpI hIJvec
  have hstd := stdCard_eq_polyEll_of_bij ex E I a hupI hpI hiff
  have hell := ell2Card_eq_polyEllII2_of_bij ex E I a hupI hpI hiff hI2iff
  have hprod : ∏ i : Fin d, a i = pureProd E := by
    unfold pureProd
    refine Fintype.prod_equiv ex.symm (fun i => a i) (fun s => pureBound E s) ?_
    intro i
    rfl
  have hd : d = Fintype.card σ := rfl
  rw [hell, hstd, hprod] at h71
  have h71' : polyEllII2 E + polyEll E =
      Fintype.card σ * polyEll E + pureProd E := by
    simpa [d] using h71
  constructor
  · omega
  · -- `polyEll {e | e ∈ pureIdeal E} = pureProd E`
    have hiff' : ∀ u : Fin d → ℕ,
        u ∈ PureSet a ↔ toExp ex u ∈ {e : Exp σ | e ∈ pureIdeal E} := by
      intro u
      change u ∈ PureSet a ↔ toExp ex u ∈ pureIdeal E
      rw [hpure (toExp ex u), toVec_toExp]
    have hstdPure := stdCard_eq_polyEll_of_bij ex
      {e : Exp σ | e ∈ pureIdeal E} (PureSet a) a (pureSet_up a) (pureSet_pure a) hiff'
    have hsc : stdCard (PureSet a) a = ∏ i : Fin d, a i := by
      unfold stdCard
      rw [stdSet_pureSet, box_card]
    rw [← hstdPure, hsc, hprod]

end

end Paper30RecalledBridge

import NumericalSemigroup.Paper30S4Complete
import NumericalSemigroup.Paper30S4Bridge

/-!
# Corrected recalled Proposition 4.10 in the `Finsupp` interface

We add the properness hypothesis `(0 : Exp σ) ∉ E` that is missing from
`Paper30.Recalled.RecS4Prop410`, prove the corrected statement from
`Paper30S4Complete.mul_stdCard_eq_ell2Card_iff_good`, and kernel-check that
the uncorrected predicate is false on the unit ideal.  We also bundle the
corrected predicate with the four recalled inputs already discharged by
`Paper30S4Bridge`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper30
namespace Recalled

/-- Corrected `rec:s4-prop410`: for a proper zero-dimensional monomial ideal
(`0 ∉ E`, which excludes the unit ideal), `d ℓ(R/I) = ℓ(I/I²)` iff `I` is a
complete intersection. -/
def RecS4Prop410Proper (K : Type*) [Field K] : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : Set (Exp σ)),
    IsUpward E → IsZeroDim E → (0 : Exp σ) ∉ E →
      (Fintype.card σ * polyEll E = polyEllII2 E ↔ IsCompleteIntersection E)

/-- The recalled inputs with the corrected (proper) equality criterion. -/
structure RecS4AllProper (K : Type*) [Field K] : Prop where
  lem45 : RecS4Lem45 K
  thm47 : RecS4Thm47 K
  lem48 : RecS4Lem48 K
  prop410 : RecS4Prop410Proper K
  prop71 : RecS4Prop71 K

end Recalled
end Paper30
end NumericalSemigroup

namespace Paper30S4CompleteBridge

open Paper30Recalled
open Paper30S4Complete
open Paper30RecalledBridge
open NumericalSemigroup.Paper30.Recalled

noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma toExp_zero {d : ℕ} (ex : σ ≃ Fin d) :
    toExp ex (0 : Fin d → ℕ) = 0 := by
  ext s
  simp [toExp]

/-- The corrected recalled equality criterion, proved from the exponent-vector
theorem `Paper30S4Complete.mul_stdCard_eq_ell2Card_iff_good`. -/
theorem recS4Prop410Proper (K : Type*) [Field K] : RecS4Prop410Proper K := by
  intro σ _ _ E hup hzd hproper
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
  have hapos : ∀ i, 0 < a i := by
    intro i
    exact (Classical.choose_spec (hzd (ex.symm i))).1
  have hproperI : (0 : Fin d → ℕ) ∉ I := by
    intro h
    apply hproper
    have h' : toExp ex (0 : Fin d → ℕ) ∈ E := h
    rwa [toExp_zero ex] at h'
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
  -- transport of the complete-intersection predicate
  have hCIiff : IsCI I ↔ IsCompleteIntersection E := by
    constructor
    · rintro ⟨b, hbpos, hIeq⟩
      let c : σ → ℕ := fun s => b (ex s)
      refine ⟨c, ?_, ?_⟩
      · intro s
        exact hbpos (ex s)
      · intro e
        let u : Fin d → ℕ := toVec ex e
        have hu : toExp ex u = e := toExp_toVec ex e
        have h1 : e ∈ E ↔ u ∈ I := by
          constructor
          · intro he
            show toExp ex u ∈ E
            rwa [hu]
          · intro huI
            have h' : toExp ex u ∈ E := huI
            rwa [hu] at h'
        have h2 : u ∈ I ↔ ∃ i : Fin d, b i ≤ u i := by
          rw [hIeq]
          rfl
        have h3 : (∃ i : Fin d, b i ≤ u i) ↔ ∃ s : σ, c s ≤ e s := by
          constructor
          · rintro ⟨i, hi⟩
            refine ⟨ex.symm i, ?_⟩
            simpa [c, u, toVec] using hi
          · rintro ⟨s, hs⟩
            refine ⟨ex s, ?_⟩
            simpa [c, u, toVec] using hs
        exact h1.trans (h2.trans h3)
    · rintro ⟨c, hcpos, hE⟩
      let b : Fin d → ℕ := fun i => c (ex.symm i)
      refine ⟨b, ?_, ?_⟩
      · intro i
        exact hcpos (ex.symm i)
      · ext u
        constructor
        · intro huI
          have he : toExp ex u ∈ E := huI
          rw [hE] at he
          rcases he with ⟨s, hs⟩
          refine ⟨ex s, ?_⟩
          simpa [b, toExp] using hs
        · intro huP
          rcases huP with ⟨i, hi⟩
          have he : toExp ex u ∈ E := by
            rw [hE]
            refine ⟨ex.symm i, ?_⟩
            simpa [b, toExp] using hi
          exact he
  have hmain := mul_stdCard_eq_ell2Card_iff_good d I a hupI hpI hapos
  have hGoodIff : Good I ↔ IsCI I := by
    constructor
    · rintro (h0 | hci)
      · exact absurd h0 hproperI
      · exact hci
    · exact Or.inr
  change (d * polyEll E = polyEllII2 E ↔ IsCompleteIntersection E)
  rw [← hstd, ← hell, hmain, hGoodIff, hCIiff]

/-- The original recalled predicate without properness is false: the unit
ideal has both lengths zero but is not generated by positive pure powers. -/
theorem not_recS4Prop410 (K : Type*) [Field K] :
    ¬ NumericalSemigroup.Paper30.Recalled.RecS4Prop410 K := by
  intro h
  classical
  let E : Set (Exp (Fin 1)) := Set.univ
  have hup : IsUpward E := by
    intro a b ha
    trivial
  have hzd : IsZeroDim E := by
    intro i
    exact ⟨1, by norm_num, trivial⟩
  have hpoly : polyEll E = 0 := by
    unfold polyEll
    let e : {e : Exp (Fin 1) // e ∉ E} ≃ Empty :=
      { toFun := fun x => (x.2 (Set.mem_univ x.1)).elim
        invFun := fun x => x.elim
        left_inv := fun x => (x.2 (Set.mem_univ x.1)).elim
        right_inv := fun x => x.elim }
    rw [Nat.card_congr e]
    simp
  have hsum : sumset E = Set.univ := by
    ext e
    constructor
    · intro _; trivial
    · intro _
      refine ⟨e, trivial, 0, trivial, ?_⟩
      simp
  have hpoly2 : polyEllII2 E = 0 := by
    unfold polyEllII2
    have hxsum : ∀ x : {e : Exp (Fin 1) // e ∈ E ∧ e ∉ sumset E},
        x.1 ∈ sumset E := by
      intro x
      exact Eq.mp (congrArg (fun S : Set (Exp (Fin 1)) => x.1 ∈ S) hsum.symm) trivial
    let e : {e : Exp (Fin 1) // e ∈ E ∧ e ∉ sumset E} ≃ Empty :=
      { toFun := fun x => (x.2.2 (hxsum x)).elim
        invFun := fun x => x.elim
        left_inv := fun x => (x.2.2 (hxsum x)).elim
        right_inv := fun x => x.elim }
    rw [Nat.card_congr e]
    simp
  have heq : Fintype.card (Fin 1) * polyEll E = polyEllII2 E := by
    rw [hpoly, hpoly2]
    simp
  have hci : IsCompleteIntersection E := (h E hup hzd).mp heq
  rcases hci with ⟨a, hpos, hiff⟩
  have hzero : (0 : Exp (Fin 1)) ∈ E := trivial
  have hrhs := (hiff 0).mp hzero
  rcases hrhs with ⟨i, hi⟩
  have hposi := hpos i
  simp at hi
  omega

/-- All five recalled inputs, with the corrected properness hypothesis on
Proposition 4.10, are discharged unconditionally. -/
theorem recS4AllProper (K : Type*) [Field K] :
    NumericalSemigroup.Paper30.Recalled.RecS4AllProper K :=
  { lem45 := recS4Lem45 K
    thm47 := recS4Thm47 K
    lem48 := recS4Lem48 K
    prop410 := recS4Prop410Proper K
    prop71 := recS4Prop71 K }

/-- Consequently the original unbundled `RecS4All` (with the uncorrected
`RecS4Prop410`) is also uninhabitable. -/
theorem not_recS4All (K : Type*) [Field K] :
    ¬ NumericalSemigroup.Paper30.Recalled.RecS4All K := fun h =>
  not_recS4Prop410 K h.prop410

end

end Paper30S4CompleteBridge

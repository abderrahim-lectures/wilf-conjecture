import NumericalSemigroup.Paper16M2AperyPoset
import NumericalSemigroup.Paper16M2IncidenceOrderIso

/-!
# Möbius functions of Apéry posets

The difference formula is obtained from the explicit translation order
isomorphism, not assumed as a separate recursion axiom.
-/

namespace NumericalSemigroup.NS

open Finset IncidenceAlgebra

/-- An order isomorphism of closed intervals identifies their endpoint Möbius
values with the Möbius values in the ambient posets. -/
theorem mu_interval_orderIso {𝕜 α β : Type*} [Ring 𝕜]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    {a b : α} (hab : a ≤ b) {c d : β} (hcd : c ≤ d)
    (e : Set.Icc a b ≃o Set.Icc c d)
    (he₀ : e ⟨a, le_rfl, hab⟩ = ⟨c, le_rfl, hcd⟩)
    (he₁ : e ⟨b, hab, le_rfl⟩ = ⟨d, hcd, le_rfl⟩) :
    mu 𝕜 a b = mu 𝕜 c d := by
  classical
  let a₀ : Set.Icc a b := ⟨a, le_rfl, hab⟩
  let a₁ : Set.Icc a b := ⟨b, hab, le_rfl⟩
  let c₀ : Set.Icc c d := ⟨c, le_rfl, hcd⟩
  let c₁ : Set.Icc c d := ⟨d, hcd, le_rfl⟩
  have hconvA : ∀ ⦃u v x : α⦄, u ≤ x → x ≤ v →
      u ∈ Set.Icc a b → v ∈ Set.Icc a b → x ∈ Set.Icc a b := by
    intro u v x hux hxv hu hv
    exact ⟨hu.1.trans hux, hxv.trans hv.2⟩
  have hconvB : ∀ ⦃u v x : β⦄, u ≤ x → x ≤ v →
      u ∈ Set.Icc c d → v ∈ Set.Icc c d → x ∈ Set.Icc c d := by
    intro u v x hux hxv hu hv
    exact ⟨hu.1.trans hux, hxv.trans hv.2⟩
  have hsubA : mu 𝕜 a₀ a₁ = mu 𝕜 a b :=
    mu_subtype_of_ordConvex (fun x : α => x ∈ Set.Icc a b) hconvA a₀ a₁
  have hsubB : mu 𝕜 c₀ c₁ = mu 𝕜 c d :=
    mu_subtype_of_ordConvex (fun x : β => x ∈ Set.Icc c d) hconvB c₀ c₁
  calc
    mu 𝕜 a b = mu 𝕜 a₀ a₁ := hsubA.symm
    _ = mu 𝕜 (e a₀) (e a₁) := (mu_orderIso e a₀ a₁).symm
    _ = mu 𝕜 c₀ c₁ := by rw [he₀, he₁]
    _ = mu 𝕜 c d := hsubB

/-- The semigroup Möbius function, extended by zero outside `S`. -/
noncomputable def muS (S : NS) (d : ℕ) : ℤ := by
  classical
  exact if hd : d ∈ S then mu ℤ (0 : Elem S) ⟨d, hd⟩ else 0

lemma muS_of_mem {S : NS} {d : ℕ} (hd : d ∈ S) :
    muS S d = mu ℤ (0 : Elem S) ⟨d, hd⟩ := by
  simp [muS, hd]

lemma muS_of_not_mem {S : NS} {d : ℕ} (hd : d ∉ S) : muS S d = 0 := by
  simp [muS, hd]

@[simp] lemma muS_zero (S : NS) : muS S 0 = 1 := by
  rw [muS_of_mem S.zero_mem]
  exact mu_self (𝕜 := ℤ) (α := Elem S) _

/-- **Paper 16, Theorem `thm:mobius`, with `y = x+d`.** -/
theorem mu_QPoint_translation (S : NS) {x d : ℕ}
    (hx : x ∈ S.apery) (hx0 : x ≠ 0) (hd : d ∈ S) (hxd : x + d ∈ S.apery) :
    let xQ : QPoint S := ⟨⟨x, ((S.mem_apery).1 hx).1⟩, hx, hx0⟩
    let yQ : QPoint S := ⟨⟨x + d, ((S.mem_apery).1 hxd).1⟩, hxd, by
      intro hzero
      change x + d = 0 at hzero
      have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      omega⟩
    mu ℤ xQ yQ = muS S d := by
  classical
  dsimp only
  rw [muS_of_mem hd]
  let xQ : QPoint S := ⟨⟨x, ((S.mem_apery).1 hx).1⟩, hx, hx0⟩
  let yQ : QPoint S := ⟨⟨x + d, ((S.mem_apery).1 hxd).1⟩, hxd, by
    intro hzero
    change x + d = 0 at hzero
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    omega⟩
  have h0d : (0 : Elem S) ≤ ⟨d, hd⟩ := sLe_zero hd
  have hxy : xQ ≤ yQ := ⟨d, hd, rfl⟩
  let e := translationQIccIso S hx hx0 hd hxd
  have he₀ : e ⟨0, le_rfl, h0d⟩ = ⟨xQ, le_rfl, hxy⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have he₁ : e ⟨⟨d, hd⟩, h0d, le_rfl⟩ = ⟨yQ, hxy, le_rfl⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  exact (mu_interval_orderIso h0d hxy e he₀ he₁).symm

/-- **Paper 16, Theorem `thm:mobius`, in endpoint form.** -/
theorem mu_QPoint (S : NS) (x y : QPoint S) (hxy : x ≤ y) :
    mu ℤ x y = muS S (y.1.1 - x.1.1) := by
  let d := y.1.1 - x.1.1
  have hle : x.1.1 ≤ y.1.1 := sLe_nat_le hxy
  have hsum : x.1.1 + d = y.1.1 := by dsimp [d]; omega
  have hd : d ∈ S := (sLe_iff.mp hxy).2
  have hxd : x.1.1 + d ∈ S.apery := by simpa only [hsum] using y.2.1
  let y' : QPoint S := ⟨⟨x.1.1 + d, ((S.mem_apery).1 hxd).1⟩, hxd, by
    intro hzero
    change x.1.1 + d = 0 at hzero
    have hxpos : 0 < x.1.1 := Nat.pos_of_ne_zero x.2.2
    omega⟩
  have hy' : y' = y := by
    apply Subtype.ext
    apply Subtype.ext
    exact hsum
  have h := mu_QPoint_translation S x.2.1 x.2.2 hd hxd
  change mu ℤ x y' = muS S d at h
  rwa [hy'] at h

end NumericalSemigroup.NS

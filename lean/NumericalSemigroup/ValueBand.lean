import NumericalSemigroup.HilbertBand

/-!
# Bands for value-evaluation quotients

Let `gen : Fin s → ℕ` enumerate degree-one generators of a monomial algebra,
so a degree-`d` monomial `a : MonD s d` has value

  `monValue gen a = ∑ i, a.1 i * gen i`.

For a family of "good" values `Good : ℕ → Finset ℕ`, the evaluation map

  `evalGood gen Good d : V K s d →ₗ[K] (ℕ →₀ K)`

sends the basis monomial `a` to `single (monValue gen a) 1` when its value is
good, and to `0` otherwise.  If good values are closed under subtracting a
generator in the sense

  `ν + gen i ∈ Good (d+1) → ν ∈ Good d`,

then `LinearMap.ker (evalGood gen Good d)` is closed under multiplication by
variables, and the Macaulay band inequality gives

  `d * |Good d| ≤ (s + d - 1) * |Good (d-1)|`.
-/

namespace NumericalSemigroup
namespace ValueBand

open scoped BigOperators
open HilbertBand

noncomputable section

variable {K : Type*} [Field K]

/-- Value of a degree-`d` monomial in the degree-one generators `gen`. -/
def monValue {s : ℕ} (gen : Fin s → ℕ) {d : ℕ} (a : MonD s d) : ℕ :=
  ∑ i, a.1 i * gen i

lemma monValue_addUnit {s d : ℕ} (gen : Fin s → ℕ) (i : Fin s) (a : MonD s d) :
    monValue gen (addUnit i a) = monValue gen a + gen i := by
  classical
  unfold monValue
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have herase : ∑ j ∈ Finset.univ.erase i, (addUnit i a).1 j * gen j =
      ∑ j ∈ Finset.univ.erase i, a.1 j * gen j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [addUnit_val, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, addUnit_val, Function.update_self]
  have hsum := (Finset.sum_erase_add (s := Finset.univ)
    (f := fun j => a.1 j * gen j) (a := i) (Finset.mem_univ i))
  calc
    (∑ j ∈ Finset.univ.erase i, a.1 j * gen j) + (a.1 i + 1) * gen i
        = (∑ j ∈ Finset.univ.erase i, a.1 j * gen j) + a.1 i * gen i + gen i := by
          ring
    _ = (∑ j : Fin s, a.1 j * gen j) + gen i := by rw [hsum]

/-- Evaluation of a degree-`d` element on good values. -/
noncomputable def evalGood {s : ℕ} (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ) (d : ℕ) :
    V K s d →ₗ[K] (ℕ →₀ K) :=
  Finsupp.linearCombination K (fun a : MonD s d =>
    if monValue gen a ∈ Good d then Finsupp.single (monValue gen a) 1 else 0)

@[simp] lemma evalGood_single {s : ℕ} (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ)
    (d : ℕ) (a : MonD s d) (c : K) :
    evalGood (K := K) gen Good d (Finsupp.single a c) =
      if monValue gen a ∈ Good d then Finsupp.single (monValue gen a) c else 0 := by
  simp [evalGood, Finsupp.linearCombination_single, Finsupp.smul_single]

lemma evalGood_apply {s : ℕ} (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ)
    (d : ℕ) (f : V K s d) (ν : ℕ) :
    evalGood (K := K) gen Good d f ν =
      if ν ∈ Good d then
        ∑ a ∈ Finset.univ.filter (fun a : MonD s d => monValue gen a = ν), f a
      else 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [map_add]
      change evalGood (K := K) gen Good d f ν + evalGood (K := K) gen Good d g ν = _
      rw [hf, hg]
      by_cases h : ν ∈ Good d
      · rw [if_pos h, if_pos h, if_pos h, ← Finset.sum_add_distrib]
        rfl
      · simp [h]
  | single a c =>
      rw [evalGood_single]
      by_cases h : monValue gen a ∈ Good d <;> by_cases hνg : ν ∈ Good d
      · simp only [h, hνg, if_true]
        by_cases hν : monValue gen a = ν
        · subst hν
          rw [Finsupp.single_apply, if_pos rfl]
          rw [Finset.sum_eq_single a]
          · simp
          · intro b hb hba
            rw [Finsupp.single_apply]
            exact if_neg hba
          · intro hnot
            exact absurd (by simp) hnot
        · rw [Finsupp.single_apply, if_neg (Ne.symm hν)]
          symm
          apply Finset.sum_eq_zero
          intro b hb
          rw [Finset.mem_filter] at hb
          have hba : b ≠ a := by
            intro hba; subst hba; exact hν hb.2
          rw [Finsupp.single_apply]
          exact if_neg hba
      · simp only [h, hνg, if_true, if_false]
        rw [Finsupp.single_apply]
        exact if_neg (by intro hν; exact hνg (hν ▸ h))
      · simp only [h, hνg, if_false, if_true, Finsupp.coe_zero, Pi.zero_apply]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        rw [Finset.mem_filter] at hb
        have hba : b ≠ a := by
          intro hba; subst hba; exact h (hb.2 ▸ hνg)
        rw [Finsupp.single_apply]
        exact if_neg hba
      · simp [h, hνg]

lemma mulVar_apply_addUnit {s d : ℕ} (i : Fin s) (f : V K s d) (a : MonD s d) :
    mulVar K s d i f (addUnit i a) = f a := by
  have h : mulVar K s d i f = Finsupp.mapDomain (addUnit i) f := rfl
  rw [h]
  exact Finsupp.mapDomain_apply_of_injective (addUnit_injective i) f a

lemma mulVar_apply_of_notMem_range {s d : ℕ} (i : Fin s) (f : V K s d)
    {b : MonD s (d + 1)} (hb : ¬ ∃ a : MonD s d, addUnit i a = b) :
    mulVar K s d i f b = 0 := by
  have h : mulVar K s d i f = Finsupp.mapDomain (addUnit i) f := rfl
  rw [h]
  exact Finsupp.mapDomain_of_notMem_range f b (by simpa [Set.mem_range] using hb)

lemma sum_filter_val_mulVar {s d : ℕ} (gen : Fin s → ℕ) (i : Fin s)
    (f : V K s d) (μ : ℕ) :
    ∑ b ∈ Finset.univ.filter (fun b : MonD s (d + 1) => monValue gen b = μ),
        mulVar K s d i f b
      = ∑ a ∈ Finset.univ.filter (fun a : MonD s d =>
            monValue gen a + gen i = μ), f a := by
  classical
  let FA : Finset (MonD s d) :=
    Finset.univ.filter (fun a : MonD s d => monValue gen a + gen i = μ)
  let FB : Finset (MonD s (d + 1)) :=
    Finset.univ.filter (fun b : MonD s (d + 1) => monValue gen b = μ)
  have hFB' : FB.filter (fun b : MonD s (d + 1) => ∃ a : MonD s d, addUnit i a = b) =
      FA.image (addUnit i) := by
    ext b
    simp only [FB, FA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hb, a, rfl⟩
      exact ⟨a, by rw [monValue_addUnit] at hb; exact hb, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by rw [monValue_addUnit]; exact ha, a, rfl⟩
  have hzero : ∑ b ∈ FB, mulVar K s d i f b =
      ∑ b ∈ FB.filter (fun b : MonD s (d + 1) => ∃ a : MonD s d, addUnit i a = b),
        mulVar K s d i f b := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : ∃ a : MonD s d, addUnit i a = b
    · simp [h]
    · simp [h, mulVar_apply_of_notMem_range i f h]
  change ∑ b ∈ FB, mulVar K s d i f b = ∑ a ∈ FA, f a
  rw [hzero, hFB', Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    exact mulVar_apply_addUnit i f a
  · intro x hx y hy hxy
    exact addUnit_injective i hxy

/-- The value-evaluation kernel is closed under multiplication by variables. -/
lemma evalGood_ker_mulVar {s : ℕ} (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ)
    (hclosed : ∀ d (a : MonD s d) (i : Fin s),
      monValue gen a + gen i ∈ Good (d + 1) → monValue gen a ∈ Good d)
    (d : ℕ) (i : Fin s) {f : V K s d}
    (hf : f ∈ LinearMap.ker (evalGood (K := K) gen Good d)) :
    mulVar K s d i f ∈ LinearMap.ker (evalGood (K := K) gen Good (d + 1)) := by
  classical
  rw [LinearMap.mem_ker] at hf ⊢
  ext μ
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [evalGood_apply]
  by_cases hμ : μ ∈ Good (d + 1)
  · rw [if_pos hμ]
    rw [sum_filter_val_mulVar]
    by_cases hne : (Finset.univ.filter (fun a : MonD s d =>
        monValue gen a + gen i = μ)).Nonempty
    · rcases hne with ⟨a0, ha0⟩
      have ha0' : monValue gen a0 + gen i = μ := (Finset.mem_filter.mp ha0).2
      let ν := monValue gen a0
      have hνgood : ν ∈ Good d := hclosed d a0 i (by rw [ha0']; exact hμ)
      have hsum0 : ∑ a ∈ Finset.univ.filter (fun a : MonD s d => monValue gen a = ν), f a = 0 := by
        have h := Finsupp.ext_iff.mp hf ν
        rw [evalGood_apply, if_pos hνgood] at h
        simpa using h
      rw [← hsum0]
      apply Finset.sum_congr
      · ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> omega
      · intro a ha
        rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  · rw [if_neg hμ]

/-- The range of `evalGood` is the submodule supported on `Good d`. -/
lemma range_evalGood {s : ℕ} (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ)
    (hsurj : ∀ d ν, ν ∈ Good d → ∃ a : MonD s d, monValue gen a = ν) (d : ℕ) :
    LinearMap.range (evalGood (K := K) gen Good d) =
      Finsupp.supported K K ((Good d : Finset ℕ) : Set ℕ) := by
  classical
  apply le_antisymm
  · rintro x ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
        rw [map_add]
        exact Submodule.add_mem _ hf hg
    | single a c =>
        rw [evalGood_single]
        split_ifs with h
        · exact Finsupp.single_mem_supported (M := K) (R := K) c h
        · simp
  · intro x hx
    rw [Finsupp.mem_supported] at hx
    have hxsum : x = ∑ ν ∈ Good d, Finsupp.single ν (x ν) := by
      ext ν
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hν : ν ∈ Good d
      · rw [Finset.sum_eq_single ν]
        · simp
        · intro b hb hne
          exact if_neg (Ne.symm hne)
        · intro hnot
          exact absurd hν hnot
      · have hzero : x ν = 0 := by
          by_contra h
          have hmem : ν ∈ x.support := Finsupp.mem_support_iff.mpr h
          exact hν (hx hmem)
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hnb : b ≠ ν := by
          intro h; subst h; exact hν hb
        exact if_neg (Ne.symm hnb)
    rw [hxsum]
    apply Submodule.sum_mem
    intro ν hν
    obtain ⟨a, ha⟩ := hsurj d ν hν
    have hsingle : Finsupp.single ν (x ν) =
        evalGood (K := K) gen Good d (Finsupp.single a (x ν)) := by
      rw [evalGood_single, if_pos (by rwa [ha])]
      simp [ha]
    rw [hsingle]
    exact ⟨_, rfl⟩

/-- Dimension of the value-evaluation quotient equals the number of good values. -/
lemma finrank_quotient_evalGood {s : ℕ} (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ)
    (hsurj : ∀ d ν, ν ∈ Good d → ∃ a : MonD s d, monValue gen a = ν) (d : ℕ) :
    Module.finrank K (V K s d ⧸ LinearMap.ker (evalGood (K := K) gen Good d)) =
      (Good d).card := by
  classical
  let f := evalGood (K := K) gen Good d
  calc
    Module.finrank K (V K s d ⧸ LinearMap.ker f)
        = Module.finrank K (LinearMap.range f) := by
          rw [LinearEquiv.finrank_eq f.quotKerEquivRange]
    _ = Module.finrank K (Finsupp.supported K K ((Good d : Finset ℕ) : Set ℕ)) := by
          rw [range_evalGood gen Good hsurj d]
    _ = (Good d).card := by
          let s : Set ℕ := ((Good d : Finset ℕ) : Set ℕ)
          let e := Finsupp.supportedEquivFinsupp (R := K) (M := K) s
          rw [LinearEquiv.finrank_eq e]
          rw [Module.finrank_eq_card_basis (Finsupp.basisSingleOne (R := K) (ι := s))]
          simp [s]

/-- **Value-evaluation band inequality**: if the good values are closed under
subtracting a generator and are all attained by degree-`d` monomials, then the
cardinalities of `Good` satisfy the Macaulay band inequality. -/
theorem band_of_good_values (K : Type*) [Field K] {s : ℕ}
    (gen : Fin s → ℕ) (Good : ℕ → Finset ℕ)
    (hsurj : ∀ d ν, ν ∈ Good d → ∃ a : MonD s d, monValue gen a = ν)
    (hclosed : ∀ d (a : MonD s d) (i : Fin s),
      monValue gen a + gen i ∈ Good (d + 1) → monValue gen a ∈ Good d)
    {d : ℕ} (hd : 1 ≤ d) :
    d * (Good d).card ≤ (s + d - 1) * (Good (d - 1)).card := by
  classical
  let I : ∀ j, Submodule K (V K s j) := fun j =>
    LinearMap.ker (evalGood (K := K) gen Good j)
  have hI : ∀ j (i : Fin s) (f : V K s j), f ∈ I j → mulVar K s j i f ∈ I (j + 1) := by
    intro j i f hf
    exact evalGood_ker_mulVar gen Good hclosed j i hf
  have hband := band_of_submodules (K := K) s d I hI hd
  have hq : ∀ j, Module.finrank K (V K s j ⧸ I j) = (Good j).card := by
    intro j
    exact finrank_quotient_evalGood gen Good hsurj j
  simpa [I, hq] using hband

end

end ValueBand
end NumericalSemigroup

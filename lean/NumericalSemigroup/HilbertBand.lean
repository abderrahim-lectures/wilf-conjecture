import Mathlib
import NumericalSemigroup.LocalLYM

set_option maxHeartbeats 1000000

/-!
# Initial monomials and the Macaulay band inequality

For a finite-dimensional subspace `W ≤ (ι →₀ K)` of the free vector space on
monomials in the finite variable type `ι`, the degree of the leading monomial
gives a filtration whose graded dimensions count the leading monomials:

  `finrank K W = |{i | ∃ f ∈ W, lead f = ↑i}|`.

For homogeneous degree pieces of a graded quotient of the polynomial ring in
`s` variables, this yields standard monomials `S_d` (degree-`d` monomials which
are not leading monomials of the degree-`d` part of the ideal), with
`finrank (R/I)_d = |S_d|`.  The initial-monomial ideal is closed under
multiplication by variables, so `divShadow S_d ⊆ S_{d-1}`.  The local LYM
inequality then gives the Macaulay band inequality

  `d * finrank (R/I)_d ≤ (s + d - 1) * finrank (R/I)_{d-1}`.
-/

namespace NumericalSemigroup
namespace HilbertBand

open scoped BigOperators

section LeadSet

variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] [DecidableEq ι]

/-- The leading monomial of a finitely supported function (`⊥` for zero). -/
noncomputable def lead (f : ι →₀ K) : WithBot ι := by
  classical
  exact if hf : f = 0 then ⊥ else
    (f.support.max' (Finsupp.support_nonempty_iff.mpr hf) : WithBot ι)

lemma lead_eq_of_ne_zero {f : ι →₀ K} (hf : f ≠ 0) :
    lead f = (f.support.max' (Finsupp.support_nonempty_iff.mpr hf) : WithBot ι) := by
  simp [lead, hf]

lemma lead_zero : lead (0 : ι →₀ K) = ⊥ := by
  simp [lead]

lemma lead_ne_bot {f : ι →₀ K} (hf : f ≠ 0) : lead f ≠ ⊥ := by
  rw [lead_eq_of_ne_zero hf]
  simp

lemma le_lead {f : ι →₀ K} {i : ι} (hi : i ∈ f.support) : (i : WithBot ι) ≤ lead f := by
  by_cases hf : f = 0
  · subst hf
    simp at hi
  · rw [lead_eq_of_ne_zero hf]
    exact WithBot.coe_le_coe.mpr (Finset.le_max' _ _ hi)

lemma coeff_lead_ne_zero {f : ι →₀ K} (hf : f ≠ 0)
    {i : ι} (h : lead f = (i : WithBot ι)) : f i ≠ 0 := by
  have hmem : i ∈ f.support := by
    rw [lead_eq_of_ne_zero hf] at h
    have hi : i = f.support.max' (Finsupp.support_nonempty_iff.mpr hf) :=
      WithBot.coe_injective h.symm
    rw [hi]
    exact Finset.max'_mem _ _
  rwa [Finsupp.mem_support_iff] at hmem

/-- The set of leading monomials of nonzero elements of a subspace. -/
noncomputable def leadSet (W : Submodule K (ι →₀ K)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ f : W, lead (f : ι →₀ K) = (i : WithBot ι))

lemma mem_leadSet {W : Submodule K (ι →₀ K)} {i : ι} :
    i ∈ leadSet W ↔ ∃ f : W, lead (f : ι →₀ K) = (i : WithBot ι) := by
  classical
  simp [leadSet]

/-- A chosen element of `W` with leading monomial `i`. -/
noncomputable def leadVec (W : Submodule K (ι →₀ K)) (i : ι) (hi : i ∈ leadSet W) : W :=
  Classical.choose (mem_leadSet.mp hi)

lemma leadVec_mem (W : Submodule K (ι →₀ K)) (i : ι) (hi : i ∈ leadSet W) :
    ((leadVec W i hi : W) : ι →₀ K) ∈ W :=
  (leadVec W i hi).2

lemma leadVec_lead (W : Submodule K (ι →₀ K)) (i : ι) (hi : i ∈ leadSet W) :
    lead ((leadVec W i hi : W) : ι →₀ K) = (i : WithBot ι) :=
  Classical.choose_spec (mem_leadSet.mp hi)

lemma leadVec_ne_zero (W : Submodule K (ι →₀ K)) (i : ι) (hi : i ∈ leadSet W) :
    ((leadVec W i hi : W) : ι →₀ K) ≠ 0 := by
  intro h0
  have h := leadVec_lead W i hi
  rw [h0, lead_zero] at h
  exact WithBot.bot_ne_coe h

/-- If `f ≠ 0` and its leading monomial is at most `i`, all monomials in its
support are at most `i`. -/
lemma support_le_of_lead_le {f : ι →₀ K} (hf : f ≠ 0) {i : ι}
    (h : lead f ≤ (i : WithBot ι)) : ∀ j ∈ f.support, j ≤ i := by
  intro j hj
  have hj' := le_lead hj
  exact WithBot.coe_le_coe.mp (hj'.trans h)

/-- Cancelling the leading term of `f` by a multiple of `g` with the same
leading monomial strictly lowers the leading monomial. -/
lemma exists_c_sub_smul_lead_lt {f g : ι →₀ K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlead : lead f = lead g) :
    ∃ c : K, f - c • g = 0 ∨ lead (f - c • g) < lead f := by
  cases hlf : lead f with
  | bot => exact absurd hlf (lead_ne_bot hf)
  | coe e =>
    have hfg : lead g = (e : WithBot ι) := by rw [← hlead]; exact hlf
    have hfe : f e ≠ 0 := coeff_lead_ne_zero hf hlf
    have hge : g e ≠ 0 := coeff_lead_ne_zero hg hfg
    refine ⟨f e / g e, ?_⟩
    by_cases hzero : f - (f e / g e) • g = 0
    · exact Or.inl hzero
    · right
      have hne : (f - (f e / g e) • g).support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr hzero
      have hlt : (f - (f e / g e) • g).support.max' hne < e := by
        apply lt_of_le_of_ne
        · apply Finset.max'_le
          intro j hj
          have hj' : (f - (f e / g e) • g) j ≠ 0 := by
            rwa [Finsupp.mem_support_iff] at hj
          have hjf : f j ≠ 0 ∨ g j ≠ 0 := by
            by_contra h
            push_neg at h
            simp [Finsupp.sub_apply, Finsupp.smul_apply, h.1, h.2] at hj'
          rcases hjf with hfj | hgj
          · have hmem : j ∈ f.support := by rwa [Finsupp.mem_support_iff]
            have hle := le_lead hmem
            rw [hlf] at hle
            exact WithBot.coe_le_coe.mp hle
          · have hmem : j ∈ g.support := by rwa [Finsupp.mem_support_iff]
            have hle := le_lead hmem
            rw [hfg] at hle
            exact WithBot.coe_le_coe.mp hle
        · intro heq
          have hmem : e ∈ (f - (f e / g e) • g).support := by
            have hm := Finset.max'_mem (f - (f e / g e) • g).support hne
            rwa [heq] at hm
          rw [Finsupp.mem_support_iff] at hmem
          apply hmem
          simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hge, sub_self]
      rw [lead_eq_of_ne_zero hzero]
      exact WithBot.coe_lt_coe.mpr hlt

/-- Dimension of a subspace equals the number of its leading monomials. -/
theorem finrank_eq_card_leadSet (W : Submodule K (ι →₀ K)) :
    Module.finrank K W = (leadSet W).card := by
  classical
  let S := leadSet W
  let v : S → W := fun i => leadVec W i.1 i.2
  have hv_lead : ∀ i : S, lead ((v i : W) : ι →₀ K) = (i.1 : WithBot ι) :=
    fun i => leadVec_lead W i.1 i.2
  have hv_ne : ∀ i : S, ((v i : W) : ι →₀ K) ≠ 0 :=
    fun i => leadVec_ne_zero W i.1 i.2
  have hli : LinearIndependent K v := by
    refine (Fintype.linearIndependent_iff (R := K) (v := v)).mpr ?_
    intro g hsum i
    by_contra hgi
    let T : Finset S := Finset.univ.filter (fun j : S => g j ≠ 0)
    have hTne : T.Nonempty := ⟨i, by simp [T, hgi]⟩
    let jmax := T.max' hTne
    have hjmem : jmax ∈ T := Finset.max'_mem _ _
    have hgjmax : g jmax ≠ 0 := (Finset.mem_filter.mp hjmem).2
    have hmaxle : ∀ j : S, g j ≠ 0 → j ≤ jmax := by
      intro j hj
      by_contra hle
      have hmem : j ∈ T := by simp [T, hj]
      have hle' : j ≤ jmax := Finset.le_max' T j hmem
      exact hle hle'
    have hsum' : ((∑ j : S, g j • v j : W) : ι →₀ K) = 0 := by
      rw [hsum]
      rfl
    have hcoeff := Finsupp.ext_iff.mp hsum' jmax.1
    have hcoeff_sum : (∑ j : S, g j * ((v j : W) : ι →₀ K) jmax.1) = 0 := by
      simpa [Finset.sum_apply, Finsupp.smul_apply] using hcoeff
    have hsingle : (∑ j : S, g j * ((v j : W) : ι →₀ K) jmax.1) =
        g jmax * ((v jmax : W) : ι →₀ K) jmax.1 := by
      apply Finset.sum_eq_single jmax
      · intro j hj hne
        by_cases hgt : jmax.1 < j.1
        · have hgj : g j = 0 := by
            by_contra hg
            have hle := hmaxle j hg
            exact not_lt_of_ge (Subtype.mk_le_mk.mp hle) hgt
          simp [hgj]
        · have hlt : j.1 < jmax.1 := by
            have hle : j.1 ≤ jmax.1 := le_of_not_gt hgt
            exact lt_of_le_of_ne hle (fun h => hne (Subtype.ext h))
          have hzero : ((v j : W) : ι →₀ K) jmax.1 = 0 := by
            by_contra hc
            have hmem : jmax.1 ∈ ((v j : W) : ι →₀ K).support := by
              rwa [Finsupp.mem_support_iff]
            have hle := le_lead hmem
            rw [hv_lead j] at hle
            have := WithBot.coe_le_coe.mp hle
            exact not_lt_of_ge this hlt
          simp [hzero]
      · intro hj
        exact absurd (Finset.mem_univ jmax) hj
    have hcoeff_ne : g jmax * ((v jmax : W) : ι →₀ K) jmax.1 ≠ 0 := by
      apply mul_ne_zero hgjmax
      exact coeff_lead_ne_zero (hv_ne jmax) (hv_lead jmax)
    rw [hsingle] at hcoeff_sum
    exact hcoeff_ne hcoeff_sum
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro f _
    have hall : ∀ a : WithBot ι, ∀ g : W, lead (g : ι →₀ K) = a →
        g ∈ Submodule.span K (Set.range v) := by
      intro a
      induction a using WellFoundedLT.induction with
      | _ a ih =>
        intro g hga
        by_cases hg0 : (g : ι →₀ K) = 0
        · have : g = 0 := Subtype.ext hg0
          rw [this]
          exact Submodule.zero_mem _
        · cases a with
          | bot => exact absurd hga (lead_ne_bot hg0)
          | coe i =>
            have hglead : lead (g : ι →₀ K) = (i : WithBot ι) := hga
            have hi : i ∈ S := by
              rw [mem_leadSet]
              exact ⟨g, hglead⟩
            let w := v ⟨i, hi⟩
            have hwlead : lead (w : ι →₀ K) = (i : WithBot ι) := hv_lead ⟨i, hi⟩
            have hwne : (w : ι →₀ K) ≠ 0 := hv_ne ⟨i, hi⟩
            obtain ⟨c, hc⟩ := exists_c_sub_smul_lead_lt hg0 hwne (by rw [hglead, hwlead])
            let r : W := g - c • w
            have hwspan : w ∈ Submodule.span K (Set.range v) :=
              Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
            rcases hc with hr0 | hrlt
            · have hr_eq : r = 0 := Subtype.ext hr0
              have hgeq : g = c • w := by
                have : g - c • w = 0 := by simpa [r] using hr_eq
                exact sub_eq_zero.mp this
              rw [hgeq]
              exact Submodule.smul_mem _ c hwspan
            · have hrlt' : lead (r : ι →₀ K) < (i : WithBot ι) := by
                simpa [r, hglead] using hrlt
              have hrmem : r ∈ Submodule.span K (Set.range v) := by
                apply ih (lead (r : ι →₀ K)) hrlt' r rfl
              have hgeq : g = r + c • w := by
                ext
                simp [r]
              rw [hgeq]
              exact Submodule.add_mem _ hrmem (Submodule.smul_mem _ c hwspan)
    exact hall (lead (f : ι →₀ K)) f rfl
  let b : Module.Basis S K W := Module.Basis.mk hli hspan
  have hb := Module.finrank_eq_card_basis b
  simpa using hb

end LeadSet

section Monomials

variable {K : Type*} [Field K]

/-- Degree-`d` exponent vectors in `s` variables. -/
structure MonD (s d : ℕ) : Type where
  val : Fin s → ℕ
  deg_eq : LocalLYM.deg val = d

@[ext] lemma MonD.ext {s d : ℕ} {a b : MonD s d} (h : a.1 = b.1) : a = b := by
  cases a; cases b; simp_all

/-- Equivalence between `Sym` and degree-`d` exponent vectors. -/
noncomputable def MonD.equivSym (s d : ℕ) : Sym (Fin s) d ≃ MonD s d where
  toFun x :=
    let P := Sym.equivNatSumOfFintype (Fin s) d x
    ⟨P.1, by simpa [LocalLYM.deg] using P.2⟩
  invFun a :=
    (Sym.equivNatSumOfFintype (Fin s) d).symm
      ⟨a.1, by simpa [LocalLYM.deg] using a.2⟩
  left_inv x := by
    change (Sym.equivNatSumOfFintype (Fin s) d).symm
      (Sym.equivNatSumOfFintype (Fin s) d x) = x
    exact (Sym.equivNatSumOfFintype (Fin s) d).symm_apply_apply x
  right_inv a := by
    cases a with
    | mk val h =>
      simp [LocalLYM.deg]

noncomputable instance MonD.fintype (s d : ℕ) : Fintype (MonD s d) :=
  Fintype.ofEquiv (Sym (Fin s) d) (MonD.equivSym s d)

/-- Exponent vector as a finitely supported function. -/
noncomputable def MonD.toFinsupp {s d : ℕ} (a : MonD s d) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a.1

@[simp] lemma MonD.toFinsupp_apply {s d : ℕ} (a : MonD s d) (j : Fin s) :
    MonD.toFinsupp a j = a.1 j := by
  simp [MonD.toFinsupp]

noncomputable instance (priority := high) MonD.linearOrder (s d : ℕ) : LinearOrder (MonD s d) :=
  LinearOrder.lift' (fun a : MonD s d => toLex (MonD.toFinsupp a)) (by
    intro a b h
    apply MonD.ext
    have h' : MonD.toFinsupp a = MonD.toFinsupp b := by
      simpa using congrArg ofLex h
    exact Finsupp.equivFunOnFinite.symm.injective h')

/-- Sum of coordinates after increasing one coordinate. -/
lemma sum_update_succ {s : ℕ} (f : Fin s → ℕ) (i : Fin s) :
    ∑ j, Function.update f i (f i + 1) j = (∑ j, f j) + 1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, Function.update f i (f i + 1) j =
      ∑ j ∈ Finset.univ.erase i, f j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update, Finset.ne_of_mem_erase hj]
  rw [h, Function.update_self, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  omega

/-- Multiply a degree-`d` monomial by the variable `i`. -/
def addUnit {s d : ℕ} (i : Fin s) (a : MonD s d) : MonD s (d + 1) where
  val := Function.update a.1 i (a.1 i + 1)
  deg_eq := by
    have h := a.2
    unfold LocalLYM.deg at h ⊢
    rw [sum_update_succ, h]

@[simp] lemma addUnit_val {s d : ℕ} (i : Fin s) (a : MonD s d) :
    (addUnit i a).1 = Function.update a.1 i (a.1 i + 1) := rfl

lemma toFinsupp_addUnit {s d : ℕ} (i : Fin s) (a : MonD s d) :
    MonD.toFinsupp (addUnit i a) = MonD.toFinsupp a + Finsupp.single i 1 := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [MonD.toFinsupp, addUnit, Function.update]
  · simp [MonD.toFinsupp, addUnit, Function.update, hji]

lemma addUnit_injective {s d : ℕ} (i : Fin s) : Function.Injective (addUnit (s := s) (d := d) i) := by
  intro a b h
  apply MonD.ext
  have h' := congrArg MonD.toFinsupp h
  rw [toFinsupp_addUnit, toFinsupp_addUnit] at h'
  have h'' := add_right_cancel h'
  exact Finsupp.equivFunOnFinite.symm.injective h''

lemma addUnit_le_addUnit {s d : ℕ} (i : Fin s) {a b : MonD s d} (h : a ≤ b) :
    addUnit i a ≤ addUnit i b := by
  have h' : toLex (MonD.toFinsupp a) ≤ toLex (MonD.toFinsupp b) := h
  change toLex (MonD.toFinsupp (addUnit i a)) ≤ toLex (MonD.toFinsupp (addUnit i b))
  rw [toFinsupp_addUnit, toFinsupp_addUnit]
  simpa using add_le_add_left h' (toLex (Finsupp.single i 1))

lemma addUnit_eq_of_decAt {s d : ℕ} {a : MonD s (d + 1)} {i : Fin s} (hi : 0 < a.1 i) :
    addUnit i ⟨LocalLYM.decAt a.1 i, by
      have := LocalLYM.deg_decAt (a := a.1) (i := i) hi
      rw [a.2] at this
      omega⟩ = a := by
  apply MonD.ext
  funext j
  by_cases hji : j = i
  · subst hji
    simp [addUnit, LocalLYM.decAt, Function.update]
    omega
  · simp [addUnit, LocalLYM.decAt, Function.update, hji]

/-- The free vector space on degree-`d` monomials. -/
abbrev V (K : Type*) [Field K] (s d : ℕ) := MonD s d →₀ K

/-- Multiplication by variable `i`, linearized on `V s d`. -/
noncomputable def mulVar (K : Type*) [Field K] (s d : ℕ) (i : Fin s) :
    V K s d →ₗ[K] V K s (d + 1) :=
  Finsupp.lmapDomain K K (addUnit (s := s) (d := d) i)

@[simp] lemma mulVar_single {s d : ℕ} (i : Fin s) (a : MonD s d) (c : K) :
    mulVar K s d i (Finsupp.single a c) = Finsupp.single (addUnit i a) c := by
  simp [mulVar]

lemma mulVar_ne_zero {s d : ℕ} {i : Fin s} {f : V K s d} (hf : f ≠ 0) :
    mulVar K s d i f ≠ 0 := by
  intro h0
  apply hf
  apply Finsupp.mapDomain_injective (addUnit_injective (s := s) (d := d) i)
  simpa [mulVar] using h0

lemma max'_image_addUnit {s d : ℕ} (i : Fin s) {S : Finset (MonD s d)}
    (hS : S.Nonempty) :
    (S.image (addUnit (s := s) (d := d) i)).max'
      (hS.image _) = addUnit i (S.max' hS) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact addUnit_le_addUnit i (Finset.le_max' S y hy)
  · exact Finset.le_max' (S.image (addUnit i)) (addUnit i (S.max' hS))
      (Finset.mem_image.mpr ⟨S.max' hS, Finset.max'_mem S hS, rfl⟩)

lemma mulVar_support {s d : ℕ} (i : Fin s) (f : V K s d) :
    (mulVar K s d i f).support = f.support.image (addUnit i) := by
  have h : mulVar K s d i f = Finsupp.mapDomain (addUnit i) f := rfl
  rw [h]
  exact Finsupp.mapDomain_support_of_injective
    (addUnit_injective (s := s) (d := d) i) f

lemma lead_mulVar_eq {s d : ℕ} {f : V K s d} (hf : f ≠ 0) (i : Fin s)
    {a : MonD s d} (ha : lead f = (a : WithBot (MonD s d))) :
    lead (mulVar K s d i f) = (addUnit i a : WithBot (MonD s (d + 1))) := by
  have hne : (mulVar K s d i f) ≠ 0 := mulVar_ne_zero hf
  have himg : (mulVar K s d i f).support = f.support.image (addUnit i) :=
    mulVar_support i f
  have hne' : (mulVar K s d i f).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr hne
  rw [lead_eq_of_ne_zero hne]
  have hle1 : ((mulVar K s d i f).support.max' hne') ≤ addUnit i a := by
    apply Finset.max'_le
    intro x hx
    rw [himg] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    apply addUnit_le_addUnit
    have hy' : (y : WithBot (MonD s d)) ≤ lead f := le_lead hy
    rw [ha] at hy'
    exact WithBot.coe_le_coe.mp hy'
  have hle2 : addUnit i a ≤ ((mulVar K s d i f).support.max' hne') := by
    apply Finset.le_max'
    rw [himg]
    apply Finset.mem_image.mpr
    refine ⟨a, ?_, rfl⟩
    have hc : f a ≠ 0 := coeff_lead_ne_zero hf ha
    exact Finsupp.mem_support_iff.mpr hc
  exact congrArg (fun x : MonD s (d + 1) => (x : WithBot (MonD s (d + 1))))
    (le_antisymm hle1 hle2)

/-- The standard monomials in degree `d` (complement of the initial monomials
of `I d`). -/
noncomputable def stdSet (s d : ℕ) (I : ∀ d, Submodule K (V K s d)) :
    Finset (MonD s d) :=
  Finset.univ \ leadSet (I d)

lemma card_stdSet_eq_finrank (s d : ℕ) (I : ∀ d, Submodule K (V K s d)) :
    (stdSet s d I).card = Module.finrank K (V K s d ⧸ I d) := by
  classical
  have hdim := Submodule.finrank_quotient_add_finrank (I d)
  have hlead := finrank_eq_card_leadSet (I d)
  have hV : Module.finrank K (V K s d) = Fintype.card (MonD s d) :=
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne (R := K) (ι := MonD s d))
  have hstd : (stdSet s d I).card = Fintype.card (MonD s d) - (leadSet (I d)).card := by
    unfold stdSet
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hle : (leadSet (I d)).card ≤ Fintype.card (MonD s d) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hq : Module.finrank K (V K s d ⧸ I d) =
      Fintype.card (MonD s d) - (leadSet (I d)).card := by
    rw [hV, hlead] at hdim
    omega
  rw [hstd, hq]

/-- Closing the initial monomials under multiplication by variables. -/
theorem divShadow_stdSet_subset (s d : ℕ) (I : ∀ d, Submodule K (V K s d))
    (hI : ∀ d (i : Fin s) (f : V K s d), f ∈ I d → mulVar K s d i f ∈ I (d + 1)) :
    LocalLYM.divShadow ((stdSet s (d + 1) I).image MonD.val) ⊆
      (stdSet s d I).image MonD.val := by
  classical
  intro b hb
  rw [LocalLYM.mem_divShadow] at hb
  obtain ⟨a, ha, i, hi, rfl⟩ := hb
  rw [Finset.mem_image] at ha
  obtain ⟨a0, ha0, rfl⟩ := ha
  have ha0_not : a0 ∉ leadSet (I (d + 1)) := (Finset.mem_sdiff.mp ha0).2
  have hbdeg : LocalLYM.deg (LocalLYM.decAt a0.1 i) = d := by
    have h := LocalLYM.deg_decAt (a := a0.1) (i := i) hi
    have hdeg0 : LocalLYM.deg a0.1 = d + 1 := a0.2
    omega
  let b0 : MonD s d := ⟨LocalLYM.decAt a0.1 i, hbdeg⟩
  refine Finset.mem_image.mpr ⟨b0, ?_, rfl⟩
  change b0 ∈ Finset.univ \ leadSet (I d)
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hb0_lead
  obtain ⟨f, hflead⟩ := mem_leadSet.mp hb0_lead
  have hfne : (f : V K s d) ≠ 0 := by
    intro h0
    rw [h0, lead_zero] at hflead
    exact WithBot.bot_ne_coe hflead
  have hmulmem : mulVar K s d i (f : V K s d) ∈ I (d + 1) := hI d i f f.2
  have hmullead := lead_mulVar_eq hfne i hflead
  have hadd : addUnit i b0 = a0 := addUnit_eq_of_decAt (s := s) (d := d) (a := a0) hi
  apply ha0_not
  rw [mem_leadSet]
  refine ⟨⟨mulVar K s d i (f : V K s d), hmulmem⟩, ?_⟩
  simpa [hadd] using hmullead

/-- **Macaulay band inequality** for a graded quotient presented by homogeneous
subspaces `I d ≤ V d` closed under multiplication by variables, in successor
form. -/
theorem band_of_submodules_succ (s d : ℕ) (I : ∀ j, Submodule K (V K s j))
    (hI : ∀ j (i : Fin s) (f : V K s j), f ∈ I j → mulVar K s j i f ∈ I (j + 1)) :
    (d + 1) * Module.finrank K (V K s (d + 1) ⧸ I (d + 1)) ≤
      (s + d) * Module.finrank K (V K s d ⧸ I d) := by
  classical
  let A : Finset (Fin s → ℕ) := (stdSet s (d + 1) I).image MonD.val
  have hA : ∀ a ∈ A, LocalLYM.deg a = d + 1 := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
    exact a0.2
  have hLL := LocalLYM.local_lym A hA
  have hs : s + (d + 1) - 1 = s + d := by omega
  rw [hs] at hLL
  have hcardA : A.card = (stdSet s (d + 1) I).card := by
    rw [Finset.card_image_of_injective]
    intro x y h
    exact MonD.ext h
  have hsub := divShadow_stdSet_subset (K := K) s d I hI
  have hcard_le : (LocalLYM.divShadow A).card ≤ (stdSet s d I).card := by
    have himg := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at himg
    · exact himg
    · intro x y h
      exact MonD.ext h
  have hq := card_stdSet_eq_finrank (K := K) s (d + 1) I
  have hq1 := card_stdSet_eq_finrank (K := K) s d I
  calc
    (d + 1) * Module.finrank K (V K s (d + 1) ⧸ I (d + 1))
        = (d + 1) * (stdSet s (d + 1) I).card := by rw [hq]
    _ = (d + 1) * A.card := by rw [hcardA]
    _ ≤ (s + d) * (LocalLYM.divShadow A).card := hLL
    _ ≤ (s + d) * (stdSet s d I).card := Nat.mul_le_mul_left _ hcard_le
    _ = (s + d) * Module.finrank K (V K s d ⧸ I d) := by rw [hq1]

/-- **Macaulay band inequality** (paper Lemma `lem:macaulaybands`) for a graded
quotient presented by homogeneous subspaces closed under multiplication by
variables. -/
theorem band_of_submodules (s d : ℕ) (I : ∀ j, Submodule K (V K s j))
    (hI : ∀ j (i : Fin s) (f : V K s j), f ∈ I j → mulVar K s j i f ∈ I (j + 1))
    (hd : 1 ≤ d) :
    d * Module.finrank K (V K s d ⧸ I d) ≤
      (s + d - 1) * Module.finrank K (V K s (d - 1) ⧸ I (d - 1)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := band_of_submodules_succ (K := K) s d' I hI
  have hs : s + (d' + 1) - 1 = s + d' := by omega
  simpa [hs, Nat.add_sub_cancel] using h

end Monomials

end HilbertBand
end NumericalSemigroup
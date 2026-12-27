import NumericalSemigroup.MacaulayReal.QuotientInstantiation
import NumericalSemigroup.Depth4Concentrated
import NumericalSemigroup.Paper28Section2

/-!
# Paper 10: the clean depth-four region

This candidate proves `prop:cleanregion` and `cor:cleandefect` without using
Paper 9's large bridge import.  Residue sets are kept distinct from normalized
layers `x - j*m`: the latter can contain negative integers in the clean region.
-/

namespace NumericalSemigroup
namespace Paper10
namespace CleanRegion

open scoped BigOperators
open Section5

/-- The truncation parameter `τ = m - ρ`. -/
noncomputable def tau (S : NS) : ℕ := S.mult - S.rho

/-- The generator-residue set `Δ = {x - m : x ∈ X_1}`. -/
noncomputable def Delta (S : NS) : Finset ℕ :=
  (S.Xlevel 1).image (fun x => x - S.mult)

/-- Membership in `Δ` is membership of its shifted generator in `X_1`. -/
lemma mem_Delta {S : NS} {d : ℕ} :
    d ∈ Delta S ↔ S.mult + d ∈ S.Xlevel 1 := by
  constructor
  · intro hd
    rw [Delta, Finset.mem_image] at hd
    rcases hd with ⟨x, hx, rfl⟩
    have hge := Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx
    have hxeq : S.mult + (x - S.mult) = x := Nat.add_sub_cancel' hge
    rwa [hxeq]
  · intro hd
    rw [Delta, Finset.mem_image]
    exact ⟨S.mult + d, hd, by omega⟩

/-- Every generator residue is positive. -/
lemma delta_pos {S : NS} {d : ℕ} (hd : d ∈ Delta S) : 1 ≤ d := by
  rw [mem_Delta] at hd
  by_contra h
  have hd0 : d = 0 := by omega
  subst d
  have hmem : S.mult ∈ S.Xlevel 1 := by simpa using hd
  exact not_isApery_mult S (Xlevel_isApery hmem)

/-- Every generator residue is below `τ`. -/
lemma delta_lt_tau {S : NS} {d : ℕ} (hd : d ∈ Delta S) : d < tau S := by
  rw [mem_Delta] at hd
  have hup := Xlevel_lt_upper hd
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  unfold tau
  omega

/-- Minimum of a finite set of naturals, defaulting to zero when empty. -/
noncomputable def minOf (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.min' h else 0

/-- Maximum of a finite set of naturals, defaulting to zero when empty. -/
noncomputable def maxOf (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.max' h else 0

/-- The default minimum is a lower bound on every member. -/
lemma minOf_le {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) : minOf A ≤ d := by
  have hne : A.Nonempty := ⟨d, hd⟩
  simp only [minOf, dif_pos hne]
  exact Finset.min'_le A d hd

/-- The default maximum is an upper bound on every member. -/
lemma le_maxOf {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) : d ≤ maxOf A := by
  have hne : A.Nonempty := ⟨d, hd⟩
  simp only [maxOf, dif_pos hne]
  exact Finset.le_max' A d hd

/-- The least generator residue `α = min Δ`. -/
noncomputable def alphaDelta (S : NS) : ℕ := minOf (Delta S)

/-- The greatest generator residue `β = max Δ`. -/
noncomputable def betaDelta (S : NS) : ℕ := maxOf (Delta S)

/-- A depth-four concentrated semigroup has all left primitives in level one. -/
def ConcentratedQ4 (S : NS) : Prop :=
  S.q = 4 ∧ S.Pleft = firstLevelPrims S

/-- The clean region is `2α ≥ τ` and `3β < m + τ`. -/
def CleanQ4 (S : NS) : Prop :=
  ConcentratedQ4 S ∧ 2 * alphaDelta S ≥ tau S ∧
    3 * betaDelta S < S.mult + tau S

/-- The residue set of all exact `r`-fold sums of `A`. -/
noncomputable def sumMod (m : ℕ) (A : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (sumExact A r).image (fun x => x % m)

/-- The pair-sum residues `2Δ mod m`. -/
noncomputable def twoDeltaMod (S : NS) : Finset ℕ :=
  sumMod S.mult (Delta S) 2

/-- The triple-sum residues `3Δ mod m`. -/
noncomputable def threeDeltaMod (S : NS) : Finset ℕ :=
  sumMod S.mult (Delta S) 3

/-- The clean third-layer residue set. -/
noncomputable def A3 (S : NS) : Finset ℕ :=
  twoDeltaMod S \ (insert 0 (Delta S))

/-- The clean decomposable fourth-layer residue set. -/
noncomputable def A4 (S : NS) : Finset ℕ :=
  threeDeltaMod S \ (insert 0 (Delta S) ∪ A3 S)

/-- The residues modulo `m` of a finite set of semigroup elements. -/
noncomputable def aperyMod (S : NS) (T : Finset ℕ) : Finset ℕ :=
  T.image (fun x => x % S.mult)

/-- Reconstruction of `X_1` from `m` and `Δ`. -/
lemma Xlevel_one_eq_image (S : NS) :
    S.Xlevel 1 = (Delta S).image (fun d => S.mult + d) := by
  classical
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x - S.mult, ?_, ?_⟩
    · exact mem_Delta.mpr (by simpa [Nat.add_sub_cancel' (Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx)] using hx)
    · exact Nat.add_sub_cancel' (Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx)
  · rintro ⟨d, hd, rfl⟩
    exact mem_Delta.mp hd

/-- The cardinality of `X_1` is exactly `K = |Δ|`. -/
lemma card_Xlevel_one (S : NS) : (S.Xlevel 1).card = (Delta S).card := by
  classical
  rw [Xlevel_one_eq_image]
  apply Finset.card_image_of_injective
  intro x y hxy
  dsimp only at hxy
  omega

/-- Exact sums of shifted generators are shifts of exact residue sums. -/
lemma sumExact_Xlevel_one_eq_image (S : NS) (r : ℕ) :
    sumExact (S.Xlevel 1) r =
      (sumExact (Delta S) r).image (fun sigma => r * S.mult + sigma) := by
  classical
  induction r with
  | zero =>
      ext x
      simp [sumExact]
  | succ r ih =>
      ext x
      constructor
      · intro hx
        rw [mem_sumExact_succ] at hx
        rcases hx with ⟨y, hy, a, ha, rfl⟩
        rw [ih, Finset.mem_image] at hy
        rcases hy with ⟨sigma, hsigma, rfl⟩
        rw [Xlevel_one_eq_image, Finset.mem_image] at ha
        rcases ha with ⟨d, hd, rfl⟩
        apply Finset.mem_image.mpr
        refine ⟨sigma + d, ?_, ?_⟩
        · rw [mem_sumExact_succ]
          exact ⟨sigma, hsigma, d, hd, rfl⟩
        · rw [show (r + 1) * S.mult = r * S.mult + S.mult by ring]
          omega
      · intro hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨sigma, hsigma, rfl⟩
        rw [mem_sumExact_succ] at hsigma
        rcases hsigma with ⟨sigma', hsigma', d, hd, rfl⟩
        rw [mem_sumExact_succ]
        refine ⟨r * S.mult + sigma', ?_, S.mult + d, ?_, ?_⟩
        · rw [ih]
          exact Finset.mem_image.mpr ⟨sigma', hsigma', rfl⟩
        · rw [Xlevel_one_eq_image]
          exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
        · rw [show (r + 1) * S.mult = r * S.mult + S.mult by ring]
          omega

/-- An exact sum has the expected upper bound if every generator is at most `b`. -/
lemma sumExact_le_of_forall_le {A : Finset ℕ} {b : ℕ}
    (hA : ∀ a ∈ A, a ≤ b) : ∀ {r x : ℕ}, x ∈ sumExact A r → x ≤ r * b := by
  intro r
  induction r with
  | zero =>
      intro x hx
      rw [mem_sumExact_zero] at hx
      subst x
      simp
  | succ r ih =>
      intro x hx
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      have hy' := ih hy
      have ha' := hA a ha
      rw [Nat.succ_mul]
      omega

/-- Clean pair sums lie in the middle window `[τ, m+τ)`. -/
lemma two_sum_window {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 2) :
    tau S ≤ sigma ∧ sigma < S.mult + tau S := by
  have hlo := sumExact_ge (fun d hd => minOf_le hd) hsigma
  have hhi := sumExact_le_of_forall_le (fun d hd => le_maxOf hd) hsigma
  have h2 := hC.2.1
  have h3 := hC.2.2
  change 2 * alphaDelta S ≤ sigma at hlo
  change sigma ≤ 2 * betaDelta S at hhi
  omega

/-- Clean triple sums lie in the middle window `[τ, m+τ)`. -/
lemma three_sum_window {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 3) :
    tau S ≤ sigma ∧ sigma < S.mult + tau S := by
  have hlo := sumExact_ge (fun d hd => minOf_le hd) hsigma
  have hhi := sumExact_le_of_forall_le (fun d hd => le_maxOf hd) hsigma
  have h2 := hC.2.1
  have h3 := hC.2.2
  change 3 * alphaDelta S ≤ sigma at hlo
  change sigma ≤ 3 * betaDelta S at hhi
  omega

/-- Clean quadruple sums have residue sum at least `τ`. -/
lemma four_sum_lower {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 4) : tau S ≤ sigma := by
  have hlo := sumExact_ge (fun d hd => minOf_le hd) hsigma
  have h2 := hC.2.1
  change 4 * alphaDelta S ≤ sigma at hlo
  omega

/-- A clean pair sum has level three. -/
lemma pair_inLevel_three {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 2) :
    S.inLevel 3 (2 * S.mult + sigma) := by
  have hb := two_sum_window hC hsigma
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel
  unfold tau at hb
  omega

/-- A clean triple sum has level four. -/
lemma triple_inLevel_four {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 3) :
    S.inLevel 4 (3 * S.mult + sigma) := by
  have hb := three_sum_window hC hsigma
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel
  unfold tau at hb
  omega

/-- In the clean region the second Apéry layer is empty. -/
lemma Xlevel_two_empty {S : NS} (hC : CleanQ4 S) : S.Xlevel 2 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxsum := (Xlevel_inclusion hC.1.1 hC.1.2).1 x hx
  rw [sumExact_Xlevel_one_eq_image, Finset.mem_image] at hxsum
  rcases hxsum with ⟨sigma, hsigma, hxeq⟩
  have hb := two_sum_window hC hsigma
  have hup := ((S.mem_Xlevel).mp hx).2.2
  rw [← hxeq] at hup
  unfold tau at hb
  omega

/-- No clean triple generator sum lies in the third Apéry layer. -/
lemma Xlevel_three_inter_sumThree_empty {S : NS} (hC : CleanQ4 S) :
    S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx3 := (Finset.mem_inter.mp hx).1
  have hxsum := (Finset.mem_inter.mp hx).2
  rw [sumExact_Xlevel_one_eq_image, Finset.mem_image] at hxsum
  rcases hxsum with ⟨sigma, hsigma, hxeq⟩
  have hb := three_sum_window hC hsigma
  have hup := ((S.mem_Xlevel).mp hx3).2.2
  rw [← hxeq] at hup
  unfold tau at hb
  omega

/-- No clean quadruple generator sum is a decomposable top Apéry element. -/
lemma X4D_inter_sumFour_empty {S : NS} (hC : CleanQ4 S) :
    X4D S ∩ sumExact (S.Xlevel 1) 4 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx4 := (mem_X4D.mp (Finset.mem_inter.mp hx).1).1
  have hxsum := (Finset.mem_inter.mp hx).2
  rw [sumExact_Xlevel_one_eq_image, Finset.mem_image] at hxsum
  rcases hxsum with ⟨sigma, hsigma, hxeq⟩
  have hb := four_sum_lower hC hsigma
  have hup := ((S.mem_Xlevel).mp hx4).2.2
  rw [← hxeq] at hup
  unfold tau at hb
  omega

/-- The clean vanishing package, including both overlap counts. -/
theorem clean_vanishing {S : NS} (hC : CleanQ4 S) :
    S.alpha 2 = 0 ∧ v S = 0 ∧ z S = 0 ∧ ov3 S = 0 ∧ ov4 S = 0 := by
  have h2 := Xlevel_two_empty hC
  have h3 := Xlevel_three_inter_sumThree_empty hC
  have h4 := X4D_inter_sumFour_empty hC
  have ha2 : S.alpha 2 = 0 := by
    rw [alpha_two_eq_Xlevel_two hC.1.1, h2]
    rfl
  have hv : v S = 0 := by
    unfold v
    rw [h3]
    rfl
  have hz : z S = 0 := by
    unfold z
    rw [h4]
    rfl
  have hov3 : ov3 S = 0 := by
    have hle := Depth4Concentrated.ov3_le_v S
    rw [hv] at hle
    exact Nat.le_zero.mp hle
  have hov4 : ov4 S = 0 := by
    have hle := Depth4Concentrated.ov4_le_z S
    rw [hz] at hle
    exact Nat.le_zero.mp hle
  exact ⟨ha2, hv, hz, hov3, hov4⟩

/-- In the clean region the allocation counts are exactly `α_3 = u` and `α_4 = w`. -/
theorem clean_alpha_three_four {S : NS} (hC : CleanQ4 S) :
    S.alpha 3 = u S ∧ S.alpha 4 = w S := by
  rcases clean_vanishing hC with ⟨ha2, hv, hz, hov3, hov4⟩
  have h3 := alpha_three_eq hC.1.1 hC.1.2
  have h4 := alpha_four_eq hC.1.1 hC.1.2
  rw [hv, hov3] at h3
  rw [hz, hov4] at h4
  exact ⟨by simpa using h3, by simpa using h4⟩

/-- Apéry elements are determined by their residue modulo the multiplicity. -/
lemma eq_of_mem_apery_of_mod_eq {S : NS} {x y : ℕ}
    (hx : x ∈ S.apery) (hy : y ∈ S.apery) (hmod : x % S.mult = y % S.mult) : x = y := by
  have hx' := S.eq_aperyRep_of_mem_apery hx
  have hy' := S.eq_aperyRep_of_mem_apery hy
  have hr : (⟨x % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
      ⟨y % S.mult, Nat.mod_lt _ S.mult_pos⟩ := Fin.ext hmod
  calc
    x = S.aperyRep ⟨x % S.mult, Nat.mod_lt _ S.mult_pos⟩ := hx'
    _ = S.aperyRep ⟨y % S.mult, Nat.mod_lt _ S.mult_pos⟩ := by rw [hr]
    _ = y := hy'.symm

/-- Taking residues is cardinality-preserving on any subset of the Apéry set. -/
lemma card_aperyMod {S : NS} {T : Finset ℕ} (hT : T ⊆ S.apery) :
    (aperyMod S T).card = T.card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact eq_of_mem_apery_of_mod_eq (hT hx) (hT hy) hxy

/-- Apéry status of a level-`j` element is equivalent to avoiding every earlier level residue. -/
lemma isApery_iff_no_earlier_residue {S : NS} {x j : ℕ}
    (hxS : x ∈ S) (hxj : S.inLevel j x) :
    S.IsApery x ↔ ∀ l < j, ∀ y ∈ S.Xlevel l, y % S.mult ≠ x % S.mult := by
  constructor
  · intro hx l hlj y hy hmod
    have hxy : y = x := eq_of_mem_apery_of_mod_eq
      ((S.mem_Xlevel.mp hy).1) ((S.mem_apery).mpr hx) hmod
    have hlEq : l = j := inLevel_unique ((S.mem_Xlevel.mp hy).2) (hxy ▸ hxj)
    omega
  · intro h
    by_contra hxnot
    obtain ⟨a, k, haap, hdecomp⟩ := Paper28Section2.exists_apery_decomp hxS
    have hkpos : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      subst k
      simp only [Nat.zero_mul, Nat.add_zero] at hdecomp
      apply hxnot
      rw [hdecomp]
      exact (S.mem_apery).mp haap
    let l := Paper28Section2.levelOf S a
    have hxl : Paper28Section2.levelOf S x = j :=
      (Paper28Section2.inLevel_iff_levelOf S j x).mp hxj
    have hjl : j = l + k := by
      calc
        j = Paper28Section2.levelOf S x := hxl.symm
        _ = Paper28Section2.levelOf S (a + k * S.mult) := congrArg _ hdecomp
        _ = l + k := by simpa [l] using Paper28Section2.levelOf_add_mul S a k
    have hlj : l < j := by omega
    have haX : a ∈ S.Xlevel l :=
      (S.mem_Xlevel).mpr ⟨haap,
        (Paper28Section2.inLevel_iff_levelOf S l a).mpr rfl⟩
    apply h l hlj a haX
    rw [hdecomp, Nat.add_mul_mod_self_right]

/-- Multiplication by the level does not change the residue of a shifted sum. -/
lemma mul_add_residue (r m sigma : ℕ) : (r * m + sigma) % m = sigma % m :=
  Nat.mul_add_mod' r m sigma

/-- A generator `m+d` has residue `d`, since `d < τ ≤ m`. -/
lemma generator_residue {S : NS} {d : ℕ} (hd : d ∈ Delta S) :
    (S.mult + d) % S.mult = d := by
  have hdlt := delta_lt_tau hd
  have hρ := S.rho_lt_mult
  have hdm : d < S.mult := by unfold tau at hdlt; omega
  rw [show S.mult + d = d + 1 * S.mult by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hdm]

/-- A clean pair sum is Apéry exactly when its residue avoids `{0} ∪ Δ`. -/
lemma pair_isApery_iff {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 2) :
    S.IsApery (2 * S.mult + sigma) ↔ sigma % S.mult ∉ insert 0 (Delta S) := by
  have hxsum : 2 * S.mult + sigma ∈ sumExact (S.Xlevel 1) 2 := by
    rw [sumExact_Xlevel_one_eq_image]
    exact Finset.mem_image.mpr ⟨sigma, hsigma, rfl⟩
  have hxS : 2 * S.mult + sigma ∈ S :=
    sumExact_subset_of_subset (fun a ha => Xlevel_mem_S ha) hxsum
  have hxlev := pair_inLevel_three hC hsigma
  rw [isApery_iff_no_earlier_residue hxS hxlev]
  constructor
  · intro h hr
    rw [Finset.mem_insert] at hr
    rcases hr with hr0 | hrd
    · have hcon := h 0 (by omega) 0 (by
        rw [Paper28Section2.Xlevel_zero_eq_singleton]
        exact Finset.mem_singleton_self 0)
      apply hcon
      simp [mul_add_residue, hr0]
    · have hcon := h 1 (by omega) (S.mult + sigma % S.mult) (by
        apply mem_Delta.mp
        simpa using hrd)
      apply hcon
      rw [generator_residue (by simpa using hrd : sigma % S.mult ∈ Delta S),
        mul_add_residue]
  · intro hr l hl y hy
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hl' with rfl | rfl | rfl
    · rw [Paper28Section2.Xlevel_zero_eq_singleton] at hy
      have hy0 : y = 0 := by simpa using hy
      subst y
      rw [Nat.zero_mod, mul_add_residue]
      intro heq
      apply hr
      apply Finset.mem_insert.mpr
      exact Or.inl heq.symm
    · rw [Xlevel_one_eq_image, Finset.mem_image] at hy
      rcases hy with ⟨d, hd, rfl⟩
      rw [generator_residue hd, mul_add_residue]
      intro heq
      apply hr
      apply Finset.mem_insert.mpr
      right
      rwa [← heq]
    · rw [Xlevel_two_empty hC] at hy
      simp at hy

/-- The third Apéry layer has exactly the clean pair-survivor residues. -/
theorem residue_Xlevel_three {S : NS} (hC : CleanQ4 S) :
    aperyMod S (S.Xlevel 3) = A3 S := by
  classical
  ext r
  constructor
  · intro hr
    rw [aperyMod, Finset.mem_image] at hr
    rcases hr with ⟨x, hx, rfl⟩
    have hxsum := (Xlevel_inclusion hC.1.1 hC.1.2).2.1 x hx
    rcases hxsum with hx2 | hx3
    · rw [sumExact_Xlevel_one_eq_image, Finset.mem_image] at hx2
      rcases hx2 with ⟨sigma, hsigma, rfl⟩
      rw [mul_add_residue, A3, Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rw [twoDeltaMod, sumMod]
        exact Finset.mem_image.mpr ⟨sigma, hsigma, rfl⟩
      · exact (pair_isApery_iff hC hsigma).mp (Xlevel_isApery hx)
    · have hbad : x ∈ S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3 :=
        Finset.mem_inter.mpr ⟨hx, hx3⟩
      rw [Xlevel_three_inter_sumThree_empty hC] at hbad
      simp at hbad
  · intro hr
    rw [A3, Finset.mem_sdiff] at hr
    rcases hr with ⟨hrpair, hrnot⟩
    rw [twoDeltaMod, sumMod, Finset.mem_image] at hrpair
    rcases hrpair with ⟨sigma, hsigma, rfl⟩
    have hxap := (pair_isApery_iff hC hsigma).mpr hrnot
    have hxlev := pair_inLevel_three hC hsigma
    rw [aperyMod, Finset.mem_image]
    exact ⟨2 * S.mult + sigma,
      (S.mem_Xlevel).mpr ⟨(S.mem_apery).mpr hxap, hxlev⟩, mul_add_residue 2 S.mult sigma⟩

/-- A clean triple sum is Apéry exactly when its residue avoids the earlier layers. -/
lemma triple_isApery_iff {S : NS} (hC : CleanQ4 S) {sigma : ℕ}
    (hsigma : sigma ∈ sumExact (Delta S) 3) :
    S.IsApery (3 * S.mult + sigma) ↔
      sigma % S.mult ∉ insert 0 (Delta S) ∪ A3 S := by
  have hxsum : 3 * S.mult + sigma ∈ sumExact (S.Xlevel 1) 3 := by
    rw [sumExact_Xlevel_one_eq_image]
    exact Finset.mem_image.mpr ⟨sigma, hsigma, rfl⟩
  have hxS : 3 * S.mult + sigma ∈ S :=
    sumExact_subset_of_subset (fun a ha => Xlevel_mem_S ha) hxsum
  have hxlev := triple_inLevel_four hC hsigma
  rw [isApery_iff_no_earlier_residue hxS hxlev]
  constructor
  · intro h hr
    rw [Finset.mem_union] at hr
    rcases hr with hrbase | hr3
    · rw [Finset.mem_insert] at hrbase
      rcases hrbase with hr0 | hrd
      · have hcon := h 0 (by omega) 0 (by
          rw [Paper28Section2.Xlevel_zero_eq_singleton]
          exact Finset.mem_singleton_self 0)
        apply hcon
        simp [mul_add_residue, hr0]
      · have hcon := h 1 (by omega) (S.mult + sigma % S.mult) (by
          apply mem_Delta.mp
          simpa using hrd)
        apply hcon
        rw [generator_residue (by simpa using hrd : sigma % S.mult ∈ Delta S),
          mul_add_residue]
    · rw [← residue_Xlevel_three hC, aperyMod, Finset.mem_image] at hr3
      rcases hr3 with ⟨y, hy, hymod⟩
      have hcon := h 3 (by omega) y hy
      apply hcon
      rw [hymod, mul_add_residue]
  · intro hr l hl y hy
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl' with rfl | rfl | rfl | rfl
    · rw [Paper28Section2.Xlevel_zero_eq_singleton] at hy
      have hy0 : y = 0 := by simpa using hy
      subst y
      rw [Nat.zero_mod, mul_add_residue]
      intro heq
      apply hr
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_insert.mpr
      exact Or.inl heq.symm
    · rw [Xlevel_one_eq_image, Finset.mem_image] at hy
      rcases hy with ⟨d, hd, rfl⟩
      rw [generator_residue hd, mul_add_residue]
      intro heq
      apply hr
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_insert.mpr
      right
      rwa [← heq]
    · rw [Xlevel_two_empty hC] at hy
      simp at hy
    · rw [mul_add_residue]
      intro heq
      apply hr
      apply Finset.mem_union.mpr
      right
      have hy3 : y % S.mult ∈ A3 S := by
        rw [← residue_Xlevel_three hC, aperyMod]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      rwa [← heq]

/-- An exact sum of at least two positive generators is never primitive. -/
lemma not_primitive_of_sumThree {S : NS} {x : ℕ}
    (hx : x ∈ sumExact (S.Xlevel 1) 3) : x ∉ S.primitives := by
  intro hp
  have hpos : ∀ a ∈ S.Xlevel 1, 0 < a := fun a ha =>
    Xlevel_pos (by norm_num : 1 ≤ 1) ha
  have hXS : ∀ a ∈ S.Xlevel 1, a ∈ S := fun a ha => Xlevel_mem_S ha
  exact sumExact_not_primitive hpos hXS (by norm_num : 2 ≤ 3) hx
    ((S.mem_primitives).mp hp)

/-- The decomposable fourth Apéry layer has exactly the clean triple-survivor residues. -/
theorem residue_X4D {S : NS} (hC : CleanQ4 S) :
    aperyMod S (X4D S) = A4 S := by
  classical
  ext r
  constructor
  · intro hr
    rw [aperyMod, Finset.mem_image] at hr
    rcases hr with ⟨x, hxD, rfl⟩
    have hx4 := (mem_X4D.mp hxD).1
    have hxnp := (mem_X4D.mp hxD).2
    have hxsum := (Xlevel_inclusion hC.1.1 hC.1.2).2.2 x hx4 hxnp
    rcases hxsum with hx3 | hx4sum
    · rw [sumExact_Xlevel_one_eq_image, Finset.mem_image] at hx3
      rcases hx3 with ⟨sigma, hsigma, rfl⟩
      rw [mul_add_residue, A4, Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rw [threeDeltaMod, sumMod]
        exact Finset.mem_image.mpr ⟨sigma, hsigma, rfl⟩
      · exact (triple_isApery_iff hC hsigma).mp (Xlevel_isApery hx4)
    · have hbad : x ∈ X4D S ∩ sumExact (S.Xlevel 1) 4 :=
        Finset.mem_inter.mpr ⟨hxD, hx4sum⟩
      rw [X4D_inter_sumFour_empty hC] at hbad
      simp at hbad
  · intro hr
    rw [A4, Finset.mem_sdiff] at hr
    rcases hr with ⟨hrtriple, hrnot⟩
    rw [threeDeltaMod, sumMod, Finset.mem_image] at hrtriple
    rcases hrtriple with ⟨sigma, hsigma, rfl⟩
    have hxsum : 3 * S.mult + sigma ∈ sumExact (S.Xlevel 1) 3 := by
      rw [sumExact_Xlevel_one_eq_image]
      exact Finset.mem_image.mpr ⟨sigma, hsigma, rfl⟩
    have hxap := (triple_isApery_iff hC hsigma).mpr hrnot
    have hxlev := triple_inLevel_four hC hsigma
    have hx4 : 3 * S.mult + sigma ∈ S.Xlevel 4 :=
      (S.mem_Xlevel).mpr ⟨(S.mem_apery).mpr hxap, hxlev⟩
    have hxD : 3 * S.mult + sigma ∈ X4D S :=
      mem_X4D.mpr ⟨hx4, not_primitive_of_sumThree hxsum⟩
    rw [aperyMod, Finset.mem_image]
    exact ⟨3 * S.mult + sigma, hxD, mul_add_residue 3 S.mult sigma⟩

/-- The clean residue formula for `α_3`. -/
theorem alpha_three_eq_A3 {S : NS} (hC : CleanQ4 S) : S.alpha 3 = (A3 S).card := by
  have hcard := card_aperyMod (S := S) (T := S.Xlevel 3)
    (fun x hx => (S.mem_Xlevel.mp hx).1)
  rw [residue_Xlevel_three hC] at hcard
  have hq : S.q = 4 := hC.1.1
  have ha : S.alpha 3 = (S.Xlevel 3).card := by
    unfold NS.alpha
    rw [if_pos (by omega : 3 < S.q)]
  rw [ha, hcard]

/-- The clean residue formula for `α_4`. -/
theorem alpha_four_eq_A4 {S : NS} (hC : CleanQ4 S) : S.alpha 4 = (A4 S).card := by
  have hcard := card_aperyMod (S := S) (T := X4D S)
    (fun x hx => (S.mem_Xlevel.mp (mem_X4D.mp hx).1).1)
  rw [residue_X4D hC] at hcard
  have hq : S.q = 4 := hC.1.1
  have ha : S.alpha 4 = (X4D S).card := by
    unfold NS.alpha NS.XqMinusP X4D
    rw [if_neg (by omega : ¬ 4 < S.q), if_pos (by omega : 4 = S.q), hC.1.1]
  rw [ha, hcard]

/-- In degree one the Macaulay raise is `K ↦ C(K+1,2)`. -/
lemma macaulayRaise_one_eq_choose (K : ℕ) :
    Macaulay.macaulayRaise 1 K = Nat.choose (K + 1) 2 := by
  have hrep := Macaulay.isBinomRep_binomRep 1 (by omega) K
  have hr0 : Macaulay.binomRep 1 K 0 = K := by
    have h := hrep.2
    rw [Fin.sum_univ_one] at h
    simpa using h
  rw [Macaulay.macaulayRaise_eq_sum _ hrep, Fin.sum_univ_one]
  simp [hr0]

/-- The sharp Macaulay inequalities for the clean Apéry quotient `(1,K,u,w,0)`. -/
theorem clean_macaulay_bounds {S : NS} (hC : CleanQ4 S) :
    S.alpha 3 ≤ Nat.choose ((Delta S).card + 1) 2 ∧
      S.alpha 4 ≤ Macaulay.macaulayRaise 2 (S.alpha 3) := by
  have hq : S.q = 4 := hC.1.1
  have hconc : S.Pleft = firstLevelPrims S := hC.1.2
  have hH := jApQuotientHilbert_formula hq hconc
  have h0 : 1 ≤ (Q4Bands.goodJAp S 0).card := by
    change 1 ≤ jApQuotientHilbert S 0
    rw [hH.1]
  have hM := Macaulay.integerMacaulay_of_good_values
    (Q4Bands.genX1 S) (Q4Bands.goodJAp S)
    (Q4Bands.goodJAp_hsurj S) (Q4Bands.goodJAp_hclosed S hq hconc) h0
  have h1 := hM.macaulay 1 (by omega)
  have h2 := hM.macaulay 2 (by omega)
  change jApQuotientHilbert S 2 ≤
    Macaulay.macaulayRaise 1 (jApQuotientHilbert S 1) at h1
  change jApQuotientHilbert S 3 ≤
    Macaulay.macaulayRaise 2 (jApQuotientHilbert S 2) at h2
  rw [hH.2.2.1, hH.2.1] at h1
  rw [hH.2.2.2.1, hH.2.2.1] at h2
  have ha2 := (clean_vanishing hC).1
  have hv := (clean_vanishing hC).2.1
  simp only [ha2, hv, Nat.zero_add] at h1 h2
  rw [macaulayRaise_one_eq_choose, card_Xlevel_one] at h1
  have hauw := clean_alpha_three_four hC
  rw [← hauw.1] at h1 h2
  rw [← hauw.2] at h2
  exact ⟨h1, h2⟩

/-- **Proposition `prop:cleanregion`**: clean layer formulas and sharp Macaulay bounds. -/
theorem prop_cleanregion {S : NS} (hC : CleanQ4 S)
    (_hK : 2 ≤ (Delta S).card) :
    S.alpha 2 = 0 ∧
      S.alpha 3 = (A3 S).card ∧
      S.alpha 4 = (A4 S).card ∧
      S.alpha 3 ≤ Nat.choose ((Delta S).card + 1) 2 ∧
      S.alpha 4 ≤ Macaulay.macaulayRaise 2 (S.alpha 3) := by
  have ha2 := (clean_vanishing hC).1
  have ha3 := alpha_three_eq_A3 hC
  have ha4 := alpha_four_eq_A4 hC
  have hb := clean_macaulay_bounds hC
  exact ⟨ha2, ha3, ha4, hb.1, hb.2⟩

/-- The equivalent full-pair-residue reading of the fourth-layer formula. -/
theorem A4_eq_three_sdiff_base_two (S : NS) :
    A4 S = threeDeltaMod S \ (insert 0 (Delta S) ∪ twoDeltaMod S) := by
  unfold A4 A3
  rw [Finset.union_sdiff_self_eq_union]

/-- In a concentrated depth-four semigroup, `|P ∩ L| = K+1`. -/
lemma Pleft_card_eq_K_add_one {S : NS} (hC : CleanQ4 S) :
    S.Pleft.card = (Delta S).card + 1 := by
  have hsub := Q4Bands.pleat_card_sub_one hC.1.2
  have hpos := Depth4Concentrated.Pleft_card_pos S hC.1.2
  rw [card_Xlevel_one] at hsub
  omega

/-- The clean form of the depth-four concentrated `W_0` identity. -/
theorem clean_W0_formula {S : NS} (hC : CleanQ4 S) :
    S.W0 = 3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
      (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
      4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) := by
  have hW := GeneralQ4Reductions.concentrated_W0_sub_rho_NS S hC.1.1 hC.1.2
  have hk := Pleft_card_eq_K_add_one hC
  have ha2 := (clean_vanishing hC).1
  rw [hk, ha2] at hW
  push_cast at hW
  ring_nf at hW ⊢
  linarith

/-- **Corollary `cor:cleandefect`**: the clean defect inequality and exact `W_0` formula. -/
theorem cor_cleandefect {S : NS} (hC : CleanQ4 S)
    (_hK : 2 ≤ (Delta S).card) :
    0 ≤ 3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
        (Nat.choose ((Delta S).card + 1) 3 : ℤ) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) ∧
      S.W0 = 3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) := by
  have hbound := Depth4Concentrated.corollary_allk S hC.1.1 hC.1.2
  have hk := Pleft_card_eq_K_add_one hC
  rw [hk] at hbound
  have hW := clean_W0_formula hC
  push_cast at hbound
  ring_nf at hbound hW ⊢
  constructor
  · linarith
  · exact hW

end CleanRegion
end Paper10
end NumericalSemigroup

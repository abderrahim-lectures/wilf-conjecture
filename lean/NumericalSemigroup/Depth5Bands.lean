import NumericalSemigroup.Section5
import NumericalSemigroup.Depth5Concentrated
import NumericalSemigroup.Depth5Phi

/-!
# Depth-five band quotients and exact-length strata

Monomials are encoded by their exponent value, as in `Section5`.  The finite
set `bandSurvivors S w r` is the monomial basis of degree `r` of the band-`w`
quotient.  This file proves its Hilbert-count formula and the concentrated
arithmetic reduction.  The only external algebraic input is the standard
band-Macaulay inequality, packed in `BandMacaulayFor`.
-/

namespace NumericalSemigroup
namespace Depth5Bands

open scoped BigOperators
open Section5

/-- The three bad conditions for the band-`w` cumulative quotient. -/
def bandBad (S : NS) (A : Finset ℕ) (w r ν : ℕ) : Prop :=
  (1 ≤ r ∧ ν ∈ sumLe A (r - 1)) ∨
  (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
  (1 ≤ r ∧ ν ∈ sumExact A r ∧
    r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν)

/-- Surviving exponent values in degree `r` of the band-`w` quotient. -/
noncomputable def bandSurvivors (S : NS) (w r : ℕ) : Finset ℕ := by
  classical
  exact (sumLe (firstLevelPrims S) r).filter (fun ν => ¬ bandBad S (firstLevelPrims S) w r ν)

lemma mem_bandSurvivors {S : NS} {w r ν : ℕ} :
    ν ∈ bandSurvivors S w r ↔
      ν ∈ sumLe (firstLevelPrims S) r ∧
      ¬ bandBad S (firstLevelPrims S) w r ν := by
  classical
  unfold bandSurvivors
  simp

/-- `X_j` for `j < q`, and decomposable `X_q` for `j = q`. -/
noncomputable def aperyLevel (S : NS) (j : ℕ) : Finset ℕ :=
  if j = S.q then S.XqMinusP else S.Xlevel j

lemma aperyLevel_subset_Xlevel (S : NS) (j : ℕ) :
    aperyLevel S j ⊆ S.Xlevel j := by
  classical
  intro x hx
  by_cases h : j = S.q
  · subst j
    rw [aperyLevel, ite_eq_left rfl] at hx
    exact (Finset.mem_filter.mp hx).1
  · rw [aperyLevel, ite_eq_right h] at hx
    exact hx

lemma mem_aperyLevel_of_lt {S : NS} {j x : ℕ} (hj : j < S.q) :
    x ∈ aperyLevel S j ↔ x ∈ S.Xlevel j := by
  unfold aperyLevel
  rw [ite_eq_right (by omega)]

lemma mem_aperyLevel_q {S : NS} {x : ℕ} :
    x ∈ aperyLevel S S.q ↔ x ∈ S.XqMinusP := by
  unfold aperyLevel
  rw [ite_eq_left rfl]

/-- Exact-length `r` Apéry elements in level `j`, with no shorter representation. -/
noncomputable def stratum (S : NS) (j r : ℕ) : Finset ℕ := by
  classical
  exact (aperyLevel S j).filter (fun x =>
    x ∈ sumExact (S.Xlevel 1) r ∧
    (r = 0 ∨ x ∉ sumLe (firstLevelPrims S) (r - 1)))

/-- The numbers `β_{j,r}` in Section 10 of the paper. -/
noncomputable def beta (S : NS) (j r : ℕ) : ℕ := (stratum S j r).card

lemma mem_stratum {S : NS} {j r x : ℕ} :
    x ∈ stratum S j r ↔ x ∈ aperyLevel S j ∧
      x ∈ sumExact (S.Xlevel 1) r ∧
      (r = 0 ∨ x ∉ sumLe (firstLevelPrims S) (r - 1)) := by
  classical
  unfold stratum
  simp only [Finset.mem_filter]

lemma stratum_disjoint_level {S : NS} {i j r : ℕ} (hij : i ≠ j) :
    Disjoint (stratum S i r) (stratum S j r) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := (S.mem_Xlevel).1 (aperyLevel_subset_Xlevel S i (mem_stratum.mp hxi).1)
  have hj := (S.mem_Xlevel).1 (aperyLevel_subset_Xlevel S j (mem_stratum.mp hxj).1)
  exact hij (inLevel_unique hi.2 hj.2)

lemma stratum_disjoint_length {S : NS} {j r t : ℕ} (hrt : r < t) :
    Disjoint (stratum S j r) (stratum S j t) := by
  rw [Finset.disjoint_left]
  intro x hxr hxt
  rcases mem_stratum.mp hxr with ⟨-, hxexact, -⟩
  rcases mem_stratum.mp hxt with ⟨-, -, ht0 | hshort⟩
  · omega
  · apply hshort
    rw [mem_sumLe]
    exact ⟨r, by omega, sumExact_mono_subset (X1_subset_firstLevelPrims S) hxexact⟩

/-- Sum of a multiset in its symmetric power. -/
def symSum {r : ℕ} (m : Sym ℕ r) : ℕ := (m : Multiset ℕ).sum

/-- Exact sumsets are images of symmetric powers under multiset sum. -/
lemma sumExact_eq_image_symSum (A : Finset ℕ) :
    ∀ r : ℕ, sumExact A r = (A.sym r).image symSum := by
  intro r
  induction r with
  | zero =>
      ext x
      simp [sumExact, symSum]
      rfl
  | succ r ih =>
      ext x
      constructor
      · intro hx
        rw [mem_sumExact_succ] at hx
        rcases hx with ⟨y, hy, a, ha, rfl⟩
        rw [ih, Finset.mem_image] at hy
        rcases hy with ⟨m, hm, rfl⟩
        refine Finset.mem_image.mpr ⟨Sym.cons a m, ?_, ?_⟩
        · rw [Finset.mem_sym_iff]
          intro b hb
          rw [Sym.mem_cons] at hb
          rcases hb with rfl | hb
          · exact ha
          · exact (Finset.mem_sym_iff.mp hm) b hb
        · unfold symSum
          rw [Sym.coe_cons, Multiset.sum_cons]
          exact Nat.add_comm _ _
      · intro hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨m, hm, rfl⟩
        obtain ⟨a, m, rfl⟩ := m.exists_eq_cons_of_succ
        rw [Finset.mem_sym_iff] at hm
        have ha : a ∈ A := hm a (by simp)
        have hm' : m ∈ A.sym r := Finset.mem_sym_iff.mpr (fun b hb => hm b (by simp [hb]))
        rw [mem_sumExact_succ]
        refine ⟨(m : Multiset ℕ).sum, ?_, a, ha, ?_⟩
        · rw [ih]
          exact Finset.mem_image.mpr ⟨m, hm', rfl⟩
        · unfold symSum
          rw [Sym.coe_cons, Multiset.sum_cons]
          exact Nat.add_comm _ _

/-- Exact cardinality of the symmetric power of a finite set. -/
lemma card_sym (A : Finset ℕ) (r : ℕ) :
    (A.sym r).card = (A.card + r - 1).choose r := by
  let e : ↥A ↪ ℕ := Function.Embedding.subtype _
  have hmap : Finset.univ.map e = A := by
    ext x
    simp [e]
  have hs := Finset.sym_map e (Finset.univ : Finset ↥A) (n := r)
  rw [hmap, Finset.sym_univ] at hs
  rw [hs, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- The multiset bound for an exact sumset. -/
lemma card_sumExact_le (A : Finset ℕ) (r : ℕ) :
    (sumExact A r).card ≤ (A.card + r - 1).choose r := by
  rw [sumExact_eq_image_symSum]
  exact (Finset.card_image_le).trans_eq (card_sym A r)

/-- Every band survivor of positive degree is an exact sum of elements of `X_1`
and is Apéry. -/
lemma survivor_exact_X1 {S : NS} {w r x : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ bandSurvivors S w r) :
    x ∈ sumExact (S.Xlevel 1) r ∧ x ∈ S.apery ∧ S.mult ≤ x := by
  have hA := firstLevelPrims_subset_S S
  rcases mem_bandSurvivors.mp hx with ⟨hLe, hnotbad⟩
  rw [mem_sumLe] at hLe
  rcases hLe with ⟨s, hsr, hxs⟩
  have hs : s = r := by
    by_contra hne
    apply hnotbad
    left
    refine ⟨hr, ?_⟩
    rw [mem_sumLe]
    exact ⟨s, by omega, hxs⟩
  subst s
  have hnotb : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hb
    exact hnotbad (Or.inr (Or.inl hb))
  have hm : S.mult ≤ x := by
    have hge := sumExact_ge (firstLevelPrims_ge_mult S) hxs
    have hrm : S.mult ≤ r * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hr
    omega
  have hxS : x ∈ S := sumExact_subset_of_subset hA hxs
  have hxAp : x ∈ S.apery := (S.mem_apery).2
    ⟨hxS, Or.inr (fun hsub => hnotb ⟨hm, hsub⟩)⟩
  have hxX1 := sumExact_erase_mult hA hxs hnotb
  rw [erase_mult_firstLevelPrims] at hxX1
  exact ⟨hxX1, hxAp, hm⟩

/-- A sum of at least two positive elements of `S` is not primitive. -/
lemma not_isPrimitive_of_sumExact {S : NS} {A : Finset ℕ}
    (hApos : ∀ a ∈ A, 0 < a) (hA : ∀ a ∈ A, a ∈ S) {r x : ℕ}
    (hr : 2 ≤ r) (hx : x ∈ sumExact A r) : ¬ S.IsPrimitive x := by
  intro hprim
  rw [show r = (r - 1) + 1 by omega, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a, ha, rfl⟩
  have hyS : y ∈ S := sumExact_subset_of_subset hA hy
  have haS : a ∈ S := hA a ha
  have hypos : 0 < y := by
    have hge : (r - 1) * 1 ≤ y := sumExact_ge (m := 1) (fun b hb => hApos b hb) hy
    omega
  exact hprim.2.2 y a hyS haS hypos (hApos a ha) rfl

/-- The level interval determined by an Apéry element below `c+m`. -/
lemma exists_level_of_apery {S : NS} {x : ℕ} (hx : x ∈ S.apery) :
    ∃ j ≤ S.q, S.inLevel j x := by
  let j := (x + S.rho) / S.mult
  have hm := S.mult_pos
  have hdiv := Nat.div_add_mod (x + S.rho) S.mult
  have hmod := Nat.mod_lt (x + S.rho) hm
  have hdiv' : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
    simpa [j, Nat.mul_comm] using hdiv
  have hlt : x < S.conductor + S.mult := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hx)
  have hjlt : j < S.q + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have hup : S.conductor + S.mult + S.rho = (S.q + 1) * S.mult := by
      have h := S.q_succ_mul_sub_rho
      omega
    omega
  have hmul : (j + 1) * S.mult = j * S.mult + S.mult := by ring
  refine ⟨j, by omega, ?_⟩
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    omega
  · apply Nat.lt_sub_iff_add_lt.mpr
    omega

/-- Forward direction of the band Hilbert-strata formula. -/
lemma survivor_mem_stratum {S : NS} (hq : S.q = 5) {w r x : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) (hx : x ∈ bandSurvivors S w r) :
    ∃ j ∈ Finset.Icc r (min 5 (r + w - 1)), x ∈ stratum S j r := by
  rcases survivor_exact_X1 hr hx with ⟨hxexact, hxAp, hm⟩
  have hnotbad := (mem_bandSurvivors.mp hx).2
  have hxge : r * S.mult ≤ x := sumExact_ge (fun a ha => Xlevel_ge_mult (by norm_num) ha) hxexact
  obtain ⟨j, hj5, hlevel⟩ := exists_level_of_apery hxAp
  have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hxAp, hlevel⟩
  have hrj : r ≤ j := by
    by_contra hlt
    have hstep : j + 1 ≤ r := by omega
    have hmul : (j + 1) * S.mult ≤ r * S.mult := Nat.mul_le_mul_right _ hstep
    have hup := hlevel.2
    omega
  have hexactA : x ∈ sumExact (firstLevelPrims S) r :=
    sumExact_mono_subset (X1_subset_firstLevelPrims S) hxexact
  have hhigh : x < r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) := by
    by_contra! hge
    exact hnotbad (Or.inr (Or.inr ⟨hr, hexactA, hge⟩))
  have hcut : r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) =
      (r + w) * S.mult - S.rho := by
    have hw' : r + w = r + (w - 1) + 1 := by omega
    rw [hw']
    have hrho := S.rho_lt_mult
    ring_nf
    omega
  have hjupper : j ≤ r + w - 1 := by
    by_contra hlt
    have hstep : r + w ≤ j := by omega
    have hmul : (r + w) * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hstep
    rw [hcut] at hhigh
    have hlow := hlevel.1
    omega
  have hxlevel : x ∈ aperyLevel S j := by
    by_cases hj : j = S.q
    · have hj5' : j = 5 := by omega
      subst j
      rw [mem_aperyLevel_q]
      apply Finset.mem_filter.mpr
      refine ⟨hxX, ?_⟩
      intro hp
      have hnp := not_isPrimitive_of_sumExact
        (fun a ha => Xlevel_pos (by norm_num) ha)
        (fun a ha => Xlevel_mem_S ha) (x := x) (r := r) (by
          by_contra hrnot
          have hr1 : r = 1 := by omega
          subst r
          have hx1 : x ∈ S.Xlevel 1 := mem_sumExact_one.mp hxexact
          have hlevel5 : S.inLevel 5 x := by simpa [hq] using hlevel
          have heq : (5 : ℕ) = 1 := inLevel_unique hlevel5 ((S.mem_Xlevel).1 hx1).2
          omega) hxexact
      exact hnp ((S.mem_primitives).1 hp)
    · rw [aperyLevel, ite_eq_right hj]
      exact hxX
  have hshort : x ∉ sumLe (firstLevelPrims S) (r - 1) := by
    intro hs
    exact hnotbad (Or.inl ⟨hr, hs⟩)
  have hj5' : j ≤ 5 := by omega
  refine ⟨j, Finset.mem_Icc.mpr ⟨hrj, le_min hj5' hjupper⟩, ?_⟩
  exact mem_stratum.mpr ⟨hxlevel, hxexact, Or.inr hshort⟩

/-- Reverse direction: every displayed stratum survives its band. -/
lemma mem_bandSurvivors_of_stratum {S : NS} (_hq : S.q = 5) {w r j x : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hj : j ∈ Finset.Icc r (min 5 (r + w - 1)))
    (hx : x ∈ stratum S j r) : x ∈ bandSurvivors S w r := by
  rcases mem_stratum.mp hx with ⟨hxlevel, hxexact, hr0 | hshort⟩
  · exfalso
    omega
  have hxX := aperyLevel_subset_Xlevel S j hxlevel
  have hxAp : S.IsApery x := Xlevel_isApery hxX
  have hlevel := ((S.mem_Xlevel).1 hxX).2
  have hxge : r * S.mult ≤ x := sumExact_ge (fun a ha => Xlevel_ge_mult (by norm_num) ha) hxexact
  have hm : S.mult ≤ x := by
    have hrm : S.mult ≤ r * S.mult := by simpa using Nat.mul_le_mul_right S.mult hr
    omega
  apply mem_bandSurvivors.mpr
  refine ⟨sumExact_subset_sumLe (sumExact_mono_subset (X1_subset_firstLevelPrims S) hxexact), ?_⟩
  intro hbad
  rcases hbad with ⟨-, hs⟩ | ⟨-, hsub⟩ | ⟨-, -, hhigh⟩
  · exact hshort hs
  · rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot hsub
  · have hcut : r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) =
        (r + w) * S.mult - S.rho := by
      have hw' : r + w = r + (w - 1) + 1 := by omega
      rw [hw']
      have hrho := S.rho_lt_mult
      ring_nf
      omega
    rw [hcut] at hhigh
    have hju : j ≤ r + w - 1 := (Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)
    have hstep : j + 1 ≤ r + w := by omega
    have hmul : (j + 1) * S.mult ≤ (r + w) * S.mult := Nat.mul_le_mul_right _ hstep
    have hup := hlevel.2
    omega

/-- Degree zero has only the empty sum. -/
lemma bandSurvivors_zero (S : NS) (w : ℕ) : bandSurvivors S w 0 = {0} := by
  ext x
  rw [mem_bandSurvivors]
  constructor
  · rintro ⟨hx, -⟩
    exact Finset.mem_singleton.mpr (mem_sumLe_zero.mp hx)
  · intro hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst x
    refine ⟨mem_sumLe_zero.mpr rfl, ?_⟩
    intro hbad
    have hm := S.mult_pos
    rcases hbad with ⟨hr, -⟩ | ⟨hm0, -⟩ | ⟨hr, -, -⟩ <;> omega

/-- `bandSurvivors` is the disjoint union of its exact-length level strata. -/
theorem bandSurvivors_eq_biUnion {S : NS} (hq : S.q = 5) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    bandSurvivors S w r =
      (Finset.Icc r (min 5 (r + w - 1))).biUnion (fun j => stratum S j r) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hxj⟩ := survivor_mem_stratum hq hr hw hx
    exact Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact mem_bandSurvivors_of_stratum hq hr hw hj hxj

/-- **Lemma `lem:depth5bands`**, as a cardinality formula. -/
theorem card_bandSurvivors {S : NS} (hq : S.q = 5) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (bandSurvivors S w r).card =
      ∑ j ∈ Finset.Icc r (min 5 (r + w - 1)), beta S j r := by
  rw [bandSurvivors_eq_biUnion hq hr hw]
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact stratum_disjoint_level hij

/-- A non-primitive positive semigroup element needs at least two primitive summands. -/
lemma two_le_length_of_not_primitive {S : NS} {x : ℕ} (hxpos : 0 < x)
    (hnon : x ∉ S.primitives) {l : List ℕ}
    (hprim : ∀ p ∈ l, S.IsPrimitive p) (hsum : l.sum = x) : 2 ≤ l.length := by
  cases l with
  | nil => simp at hsum; omega
  | cons a t =>
      cases t with
      | nil =>
          have hpa : S.IsPrimitive a := hprim a (by simp)
          have hax : a = x := by simpa using hsum
          subst x
          exact False.elim (hnon ((S.mem_primitives).2 hpa))
      | cons b u => simp

/-- Every summand in a primitive decomposition of an Apéry element below `c+m`
lies among the left primitives. -/
lemma primitive_mem_firstLevelPrims {S : NS}
    (hconc : S.Pleft = firstLevelPrims S) {j x : ℕ} (hj : 2 ≤ j)
    (hx : x ∈ S.Xlevel j) (hnon : x ∉ S.primitives)
    {l : List ℕ} (hprim : ∀ p ∈ l, S.IsPrimitive p) (hsum : l.sum = x) :
    ∀ p ∈ l, p ∈ firstLevelPrims S := by
  have hxS : x ∈ S := Xlevel_mem_S hx
  have hxltcm : x < S.conductor + S.mult := Xlevel_lt_conductor_add_mult hx
  have hlen : 2 ≤ l.length := two_le_length_of_not_primitive
    (Xlevel_pos (by omega) hx) hnon hprim hsum
  intro p hp
  have hpS : p ∈ S := (hprim p hp).1
  have hppos : 0 < p := (hprim p hp).2.1
  have herase_nonempty : l.erase p ≠ [] := by
    intro hnil
    have hlen0 : (l.erase p).length = 0 := by simp [hnil]
    have hlen' := length_erase_eq l p hp
    omega
  have hrest_mem : ∀ q ∈ l.erase p, q ∈ S := by
    intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).1
  have hrest_pos : ∀ q ∈ l.erase p, 0 < q := by
    intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).2.1
  have hrest_ge : S.mult ≤ (l.erase p).sum :=
    list_sum_ge_mult hrest_mem hrest_pos herase_nonempty
  have hsum_eq := sum_eq_add_sum_erase l p hp
  have hpx : p + S.mult ≤ x := by
    rw [← hsum, hsum_eq]
    exact Nat.add_le_add_left hrest_ge p
  have hpc : p < S.conductor := by omega
  have hpprim : p ∈ S.primitives := (S.mem_primitives).2 (hprim p hp)
  have hpA : p ∈ S.Pleft := (S.mem_Pleft).2 ⟨hpprim, hpc⟩
  rwa [hconc] at hpA

/-- A non-primitive element of a positive Apéry level is represented as an
exact sum of first-level elements, with between two and `j` summands. -/
lemma exists_exact_X1 {S : NS} (hconc : S.Pleft = firstLevelPrims S)
    {j x : ℕ} (hj : 2 ≤ j) (hx : x ∈ S.Xlevel j) (hnon : x ∉ S.primitives) :
    ∃ r, 2 ≤ r ∧ r ≤ j ∧ x ∈ sumExact (S.Xlevel 1) r := by
  rcases exists_list_primitives S (Xlevel_mem_S hx) with ⟨l, hprim, hsum⟩
  have hmemA : ∀ p ∈ l, p ∈ firstLevelPrims S :=
    primitive_mem_firstLevelPrims hconc hj hx hnon hprim hsum
  have hxAp : S.IsApery x := Xlevel_isApery hx
  have hmemX1 : ∀ p ∈ l, p ∈ S.Xlevel 1 := by
    intro p hp
    have hpA := hmemA p hp
    have hpne : p ≠ S.mult := by
      intro hpm
      have hsum_eq := sum_eq_add_sum_erase l p hp
      have hrestS : (l.erase p).sum ∈ S := by
        apply list_sum_mem_S
        intro q hq
        exact (hprim q (List.mem_of_mem_erase hq)).1
      have hxm : x - S.mult = (l.erase p).sum := by omega
      have hxnot : x - S.mult ∉ S := by
        have hxge : S.mult ≤ x := Xlevel_ge_mult (by omega) hx
        rcases hxAp.2 with hltm | hnot
        · omega
        · exact hnot
      exact hxnot (by rwa [hxm])
    rw [firstLevelPrims, Finset.mem_insert] at hpA
    rcases hpA with hpm | hpX1
    · exact absurd hpm hpne
    · exact hpX1
  have hxmem : x ∈ sumExact (S.Xlevel 1) l.length := by
    rw [← hsum]
    exact list_sum_mem_sumExact hmemX1
  have hlen_ge : 2 ≤ l.length := two_le_length_of_not_primitive
    (Xlevel_pos (by omega) hx) hnon hprim hsum
  have hlen_le : l.length ≤ j := by
    have hge : l.length * S.mult ≤ x :=
      sumExact_ge (fun a ha => Xlevel_ge_mult (by norm_num) ha) hxmem
    have hupper := Xlevel_lt_upper hx
    by_contra hgt
    have hstep : j + 1 ≤ l.length := by omega
    have hmul : (j + 1) * S.mult ≤ l.length * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    omega
  exact ⟨l.length, hlen_ge, hlen_le, hxmem⟩

/-- Primitives in an Apéry level strictly below `I_q` lie in level one. -/
lemma not_primitive_of_aperyLevel_lt_q {S : NS}
    (hconc : S.Pleft = firstLevelPrims S) {j x : ℕ}
    (hj : 2 ≤ j) (hjq : j + 1 ≤ S.q) (hx : x ∈ S.Xlevel j) : x ∉ S.primitives := by
  intro hp
  have hlevel := ((S.mem_Xlevel).1 hx).2
  have hxc : x < S.conductor := by
    rw [S.conductor_eq_q_mul_sub_rho]
    have hmul : (j + 1) * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right _ hjq
    have hu := hlevel.2
    omega
  have hpL := (S.mem_Pleft).2 ⟨hp, hxc⟩
  rw [hconc, firstLevelPrims, Finset.mem_insert] at hpL
  rcases hpL with hxm | hx1
  · subst x
    exact not_isApery_mult S (Xlevel_isApery hx)
  · have heq := inLevel_unique hlevel ((S.mem_Xlevel).1 hx1).2
    omega

/-- Every Apéry-level element in the concentrated setting has a shortest exact
representation, hence belongs to one of the strata. -/
lemma exists_stratum_of_aperyLevel {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) {j x : ℕ}
    (hj2 : 2 ≤ j) (hj5 : j ≤ 5) (hxa : x ∈ aperyLevel S j) :
    ∃ r, 2 ≤ r ∧ r ≤ j ∧ x ∈ stratum S j r := by
  classical
  have hx := aperyLevel_subset_Xlevel S j hxa
  have hnon : x ∉ S.primitives := by
    by_cases hjq : j = S.q
    · subst j
      exact (Finset.mem_filter.mp ((mem_aperyLevel_q).1 hxa)).2
    · exact not_primitive_of_aperyLevel_lt_q hconc hj2 (by omega) hx
  obtain ⟨r, hr2, hrj, hxr⟩ := exists_exact_X1 hconc hj2 hx hnon
  let P : ℕ → Prop := fun t => x ∈ sumExact (S.Xlevel 1) t
  have hP : ∃ t, P t := ⟨r, hxr⟩
  let t := Nat.find hP
  have htmem : x ∈ sumExact (S.Xlevel 1) t := Nat.find_spec hP
  have htj : t ≤ j := (Nat.find_min' (H := hP) hxr).trans hrj
  have ht0 : 0 < t := by
    by_contra hzero
    have ht : t = 0 := by omega
    rw [ht] at htmem
    have hx0 : x = 0 := mem_sumExact_zero.mp htmem
    have hxpos := Xlevel_pos (by omega) hx
    omega
  have ht1 : t ≠ 1 := by
    intro ht
    rw [ht] at htmem
    have hx1 : x ∈ S.Xlevel 1 := mem_sumExact_one.mp htmem
    have heq : j = 1 := inLevel_unique ((S.mem_Xlevel).1 hx).2 ((S.mem_Xlevel).1 hx1).2
    omega
  have ht2 : 2 ≤ t := by omega
  have hshort : x ∉ sumLe (firstLevelPrims S) (t - 1) := by
    intro hs
    rw [mem_sumLe] at hs
    rcases hs with ⟨u, hu, hxu⟩
    have hut : u < t := by omega
    have hnotb : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hb
      have hxAp := Xlevel_isApery hx
      rcases hxAp.2 with hlt | hnot
      · have hm := Xlevel_ge_mult (by omega) hx
        omega
      · exact hnot hb.2
    have hxu' := sumExact_erase_mult (firstLevelPrims_subset_S S) hxu hnotb
    rw [erase_mult_firstLevelPrims] at hxu'
    exact Nat.find_min hP hut (show P u from hxu')
  exact ⟨t, ht2, htj, mem_stratum.mpr ⟨hxa, htmem, Or.inr hshort⟩⟩

/-- A two-fold first-level sum cannot lie in level four or higher. -/
lemma not_mem_level_four_of_sumExact_two {S : NS} {j x : ℕ}
    (hj : 4 ≤ j) (hlevel : S.inLevel j x)
    (hx : x ∈ sumExact (S.Xlevel 1) 2) : False := by
  have hX1lt : ∀ a ∈ S.Xlevel 1, a < 2 * S.mult - S.rho := by
    intro a ha
    simpa using Xlevel_lt_upper ha
  have hBpos : 0 < 2 * S.mult - S.rho := by
    have := S.rho_lt_mult
    have := S.mult_pos
    omega
  have hxlt := sumExact_lt_mul hBpos hX1lt (by norm_num : 1 ≤ 2) hx
  have hmul : 4 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hj
  have hrho := S.rho_lt_mult
  have hlow := hlevel.1
  omega

/-- The only possible shortest lengths in levels two through five are the
eight displayed in the paper; in particular `β_{4,2}=0`. -/
lemma beta_four_two_eq_zero {S : NS} : beta S 4 2 = 0 := by
  rw [beta, Finset.card_eq_zero]
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  rcases mem_stratum.mp hx with ⟨hxa, hx2, -⟩
  have hlevel := ((S.mem_Xlevel).1 (aperyLevel_subset_Xlevel S 4 hxa)).2
  exact not_mem_level_four_of_sumExact_two (by norm_num) hlevel hx2

/-- The eight nonzero depth-five stratum counts. -/
noncomputable def a (S : NS) : ℕ := beta S 2 2
noncomputable def b (S : NS) : ℕ := beta S 3 2
noncomputable def c (S : NS) : ℕ := beta S 3 3
noncomputable def d (S : NS) : ℕ := beta S 4 3
noncomputable def e (S : NS) : ℕ := beta S 5 3
noncomputable def f (S : NS) : ℕ := beta S 4 4
noncomputable def g (S : NS) : ℕ := beta S 5 4
noncomputable def h (S : NS) : ℕ := beta S 5 5

lemma Xlevel_two_eq_stratum {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) : S.Xlevel 2 = stratum S 2 2 := by
  ext x
  constructor
  · intro hx
    have hxa : x ∈ aperyLevel S 2 := (mem_aperyLevel_of_lt (by omega)).2 hx
    obtain ⟨r, hr2, hrj, hxr⟩ := exists_stratum_of_aperyLevel hq hconc (by norm_num) (by norm_num) hxa
    have hr : r = 2 := by omega
    rwa [hr] at hxr
  · intro hx
    exact aperyLevel_subset_Xlevel S 2 (mem_stratum.mp hx).1

lemma Xlevel_three_eq_strata {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.Xlevel 3 = stratum S 3 2 ∪ stratum S 3 3 := by
  ext x
  constructor
  · intro hx
    have hxa : x ∈ aperyLevel S 3 := (mem_aperyLevel_of_lt (by omega)).2 hx
    obtain ⟨r, hr2, hrj, hxr⟩ := exists_stratum_of_aperyLevel hq hconc (by norm_num) (by norm_num) hxa
    rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
    · exact Finset.mem_union_left _ hxr
    · exact Finset.mem_union_right _ hxr
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact aperyLevel_subset_Xlevel S 3 (mem_stratum.mp hx).1
    · exact aperyLevel_subset_Xlevel S 3 (mem_stratum.mp hx).1

lemma Xlevel_four_eq_strata {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.Xlevel 4 = stratum S 4 3 ∪ stratum S 4 4 := by
  ext x
  constructor
  · intro hx
    have hxa : x ∈ aperyLevel S 4 := (mem_aperyLevel_of_lt (by omega)).2 hx
    obtain ⟨r, hr2, hrj, hxr⟩ := exists_stratum_of_aperyLevel hq hconc (by norm_num) (by norm_num) hxa
    rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl
    · rcases mem_stratum.mp hxr with ⟨-, hx2, -⟩
      exact False.elim (not_mem_level_four_of_sumExact_two (by norm_num)
        ((S.mem_Xlevel).1 hx).2 hx2)
    · exact Finset.mem_union_left _ hxr
    · exact Finset.mem_union_right _ hxr
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact aperyLevel_subset_Xlevel S 4 (mem_stratum.mp hx).1
    · exact aperyLevel_subset_Xlevel S 4 (mem_stratum.mp hx).1

lemma XqMinusP_eq_strata {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.XqMinusP = stratum S 5 3 ∪ (stratum S 5 4 ∪ stratum S 5 5) := by
  ext x
  constructor
  · intro hx
    have hxa : x ∈ aperyLevel S 5 := by
      rw [show (5 : ℕ) = S.q by omega, mem_aperyLevel_q]
      exact hx
    obtain ⟨r, hr2, hrj, hxr⟩ := exists_stratum_of_aperyLevel hq hconc (by norm_num) (by norm_num) hxa
    rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl
    · rcases mem_stratum.mp hxr with ⟨-, hx2, -⟩
      have hxX := aperyLevel_subset_Xlevel S 5 (mem_stratum.mp hxr).1
      exact False.elim (not_mem_level_four_of_sumExact_two (by norm_num)
        ((S.mem_Xlevel).1 hxX).2 hx2)
    · exact Finset.mem_union_left _ hxr
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxr)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxr)
  · intro hx
    have hxa : x ∈ aperyLevel S 5 := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_stratum.mp hx).1
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact (mem_stratum.mp hx).1
        · exact (mem_stratum.mp hx).1
    rw [show (5 : ℕ) = S.q by omega, mem_aperyLevel_q] at hxa
    exact hxa

lemma strata_two_card {S : NS} :
    (stratum S 2 2 ∪ stratum S 3 2).card = a S + b S := by
  rw [Finset.card_union_of_disjoint (stratum_disjoint_level (by norm_num : (2 : ℕ) ≠ 3))]
  rfl

lemma Xlevel_three_card {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    (S.Xlevel 3).card = b S + c S := by
  rw [Xlevel_three_eq_strata hq hconc,
    Finset.card_union_of_disjoint (stratum_disjoint_length (by norm_num : 2 < 3))]
  rfl

lemma Xlevel_four_card {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    (S.Xlevel 4).card = d S + f S := by
  rw [Xlevel_four_eq_strata hq hconc,
    Finset.card_union_of_disjoint (stratum_disjoint_length (by norm_num : 3 < 4))]
  rfl

lemma XqMinusP_card {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.XqMinusP.card = e S + g S + h S := by
  rw [XqMinusP_eq_strata hq hconc]
  have hdisj : Disjoint (stratum S 5 3) (stratum S 5 4 ∪ stratum S 5 5) := by
    rw [Finset.disjoint_left]
    intro x hx3 hxu
    rcases Finset.mem_union.mp hxu with hx4 | hx5
    · exact Finset.disjoint_left.mp (stratum_disjoint_length (by norm_num : 3 < 4)) hx3 hx4
    · exact Finset.disjoint_left.mp (stratum_disjoint_length (by norm_num : 3 < 5)) hx3 hx5
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint (stratum_disjoint_length (by norm_num : 4 < 5))]
  simp only [e, g, h, beta]
  omega

/-- The exact Apéry-level counts in terms of the eight strata. -/
theorem alpha_beta_identities {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.alpha 2 = a S ∧ S.alpha 3 = b S + c S ∧
    S.alpha 4 = d S + f S ∧ S.alpha 5 = e S + g S + h S := by
  have ha2 : S.alpha 2 = a S := by
    unfold NS.alpha
    rw [ite_eq_left (by omega), Xlevel_two_eq_stratum hq hconc]
    rfl
  have ha3 : S.alpha 3 = b S + c S := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
    exact Xlevel_three_card hq hconc
  have ha4 : S.alpha 4 = d S + f S := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
    exact Xlevel_four_card hq hconc
  have ha5 : S.alpha 5 = e S + g S + h S := by
    unfold NS.alpha
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact XqMinusP_card hq hconc
  exact ⟨ha2, ha3, ha4, ha5⟩

lemma Pleft_card_eq {S : NS} (hconc : S.Pleft = firstLevelPrims S) :
    S.Pleft.card = (S.Xlevel 1).card + 1 := by
  rw [hconc, firstLevelPrims, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]

lemma strata_three_card {S : NS} :
    (stratum S 3 3 ∪ (stratum S 4 3 ∪ stratum S 5 3)).card = c S + d S + e S := by
  have hdisj : Disjoint (stratum S 3 3) (stratum S 4 3 ∪ stratum S 5 3) := by
    rw [Finset.disjoint_left]
    intro x hx3 hxu
    rcases Finset.mem_union.mp hxu with hx4 | hx5
    · exact Finset.disjoint_left.mp (stratum_disjoint_level (by norm_num : (3 : ℕ) ≠ 4)) hx3 hx4
    · exact Finset.disjoint_left.mp (stratum_disjoint_level (by norm_num : (3 : ℕ) ≠ 5)) hx3 hx5
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint (stratum_disjoint_level (by norm_num : (4 : ℕ) ≠ 5))]
  simp only [c, d, e, beta]
  omega

/-- The two multiset-sum bounds `eq:depth5sums`. -/
theorem depth5_sumset_bounds {S : NS} (hconc : S.Pleft = firstLevelPrims S) :
    a S + b S ≤ S.Pleft.card.choose 2 ∧
    c S + d S + e S ≤ (S.Pleft.card + 1).choose 3 := by
  have hcard := Pleft_card_eq hconc
  constructor
  · rw [← strata_two_card]
    have hsub : stratum S 2 2 ∪ stratum S 3 2 ⊆ sumExact (S.Xlevel 1) 2 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_stratum.mp hx).2.1
      · exact (mem_stratum.mp hx).2.1
    have hb := (Finset.card_le_card hsub).trans (card_sumExact_le (S.Xlevel 1) 2)
    have heq : (S.Xlevel 1).card + 2 - 1 = S.Pleft.card := by omega
    rwa [heq] at hb
  · rw [← strata_three_card]
    have hsub : stratum S 3 3 ∪ (stratum S 4 3 ∪ stratum S 5 3) ⊆
        sumExact (S.Xlevel 1) 3 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_stratum.mp hx).2.1
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact (mem_stratum.mp hx).2.1
        · exact (mem_stratum.mp hx).2.1
    have hb := (Finset.card_le_card hsub).trans (card_sumExact_le (S.Xlevel 1) 3)
    have heq : (S.Xlevel 1).card + 3 - 1 = S.Pleft.card + 1 := by omega
    rwa [heq] at hb

/-- Every band has degree-one survivors exactly `X_1`. -/
lemma bandSurvivors_one {S : NS} {w : ℕ} (hw : 1 ≤ w) :
    bandSurvivors S w 1 = S.Xlevel 1 := by
  ext x
  constructor
  · intro hx
    have hr : 1 ≤ (1 : ℕ) := by norm_num
    rcases survivor_exact_X1 hr hx with ⟨hx1, -, -⟩
    exact mem_sumExact_one.mp hx1
  · intro hx
    have hxA : x ∈ firstLevelPrims S := X1_subset_firstLevelPrims S hx
    have hxexactA : x ∈ sumExact (firstLevelPrims S) 1 := mem_sumExact_one.mpr hxA
    apply mem_bandSurvivors.mpr
    refine ⟨sumExact_subset_sumLe hxexactA, ?_⟩
    intro hbad
    rcases hbad with ⟨-, hprev⟩ | ⟨-, hsub⟩ | ⟨-, -, hhigh⟩
    · have hx0 : x = 0 := mem_sumLe_zero.mp hprev
      have hxpos := Xlevel_pos (by norm_num) hx
      omega
    · have hxAp := Xlevel_isApery hx
      have hm := Xlevel_ge_mult (by norm_num) hx
      rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    · have hup := Xlevel_lt_upper hx
      have hmul : 2 * S.mult ≤ (w + 1) * S.mult :=
        Nat.mul_le_mul_right _ (by omega)
      have hcut : 1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) =
          (w + 1) * S.mult - S.rho := by
        have hw' : w + 1 = 1 + (w - 1) + 1 := by omega
        rw [hw']
        have hrho := S.rho_lt_mult
        ring_nf
        omega
      rw [hcut] at hhigh
      omega

lemma card_bandSurvivors_of_gt_five {S : NS} (hq : S.q = 5) {w r : ℕ}
    (hw : 1 ≤ w) (hr : 5 < r) : (bandSurvivors S w r).card = 0 := by
  rw [bandSurvivors_eq_biUnion hq (by omega) hw]
  have hempty : Finset.Icc r (min 5 (r + w - 1)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj5 := hj'.2.trans (min_le_left _ _)
    omega
  rw [hempty]
  simp

lemma card_band_one_two {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 1 2).card = a S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num [a]

lemma card_band_two_two {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 2 2).card = a S + b S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num
  rw [show Finset.Icc 2 3 = {2, 3} by decide]
  simp [a, b]

lemma card_band_one_three {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 1 3).card = c S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num [c]

lemma card_band_one_four {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 1 4).card = f S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num [f]

lemma card_band_one_five {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 1 5).card = h S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num [h]

lemma card_band_two_three {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 2 3).card = c S + d S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num
  rw [show Finset.Icc 3 4 = {3, 4} by decide]
  simp [c, d]

lemma card_band_two_four {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 2 4).card = f S + g S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num
  rw [show Finset.Icc 4 5 = {4, 5} by decide]
  simp [f, g]

lemma card_band_two_five {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 2 5).card = h S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num [h]

lemma card_band_three_two {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 3 2).card = a S + b S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
  simp [a, b, beta_four_two_eq_zero]

lemma card_band_three_three {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 3 3).card = c S + d S + e S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num
  rw [show Finset.Icc 3 5 = {3, 4, 5} by decide]
  simp [c, d, e]
  omega

lemma card_band_three_four {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 3 4).card = f S + g S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num
  rw [show Finset.Icc 4 5 = {4, 5} by decide]
  simp [f, g]

lemma card_band_three_five {S : NS} (hq : S.q = 5) :
    (bandSurvivors S 3 5).card = h S := by
  rw [card_bandSurvivors hq (by norm_num) (by norm_num)]
  norm_num [h]

/-- The three explicit Hilbert functions of Lemma `lem:depth5bands`. -/
theorem hilbert_band_tables {S : NS} (hq : S.q = 5) :
    ((bandSurvivors S 1 0).card = 1 ∧
      (bandSurvivors S 1 1).card = (S.Xlevel 1).card ∧
      (bandSurvivors S 1 2).card = a S ∧
      (bandSurvivors S 1 3).card = c S ∧
      (bandSurvivors S 1 4).card = f S ∧ (bandSurvivors S 1 5).card = h S) ∧
    ((bandSurvivors S 2 0).card = 1 ∧
      (bandSurvivors S 2 1).card = (S.Xlevel 1).card ∧
      (bandSurvivors S 2 2).card = a S + b S ∧
      (bandSurvivors S 2 3).card = c S + d S ∧
      (bandSurvivors S 2 4).card = f S + g S ∧ (bandSurvivors S 2 5).card = h S) ∧
    ((bandSurvivors S 3 0).card = 1 ∧
      (bandSurvivors S 3 1).card = (S.Xlevel 1).card ∧
      (bandSurvivors S 3 2).card = a S + b S ∧
      (bandSurvivors S 3 3).card = c S + d S + e S ∧
      (bandSurvivors S 3 4).card = f S + g S ∧ (bandSurvivors S 3 5).card = h S) := by
  have h01 : (bandSurvivors S 1 0).card = 1 := by rw [bandSurvivors_zero]; simp
  have h02 : (bandSurvivors S 2 0).card = 1 := by rw [bandSurvivors_zero]; simp
  have h03 : (bandSurvivors S 3 0).card = 1 := by rw [bandSurvivors_zero]; simp
  have h11 : (bandSurvivors S 1 1).card = (S.Xlevel 1).card := by rw [bandSurvivors_one (by norm_num)]
  have h12 : (bandSurvivors S 2 1).card = (S.Xlevel 1).card := by rw [bandSurvivors_one (by norm_num)]
  have h13 : (bandSurvivors S 3 1).card = (S.Xlevel 1).card := by rw [bandSurvivors_one (by norm_num)]
  exact ⟨⟨h01, h11, card_band_one_two hq, card_band_one_three hq,
      card_band_one_four hq, card_band_one_five hq⟩,
    ⟨h02, h12, card_band_two_two hq, card_band_two_three hq,
      card_band_two_four hq, card_band_two_five hq⟩,
    ⟨h03, h13, card_band_three_two hq, card_band_three_three hq,
      card_band_three_four hq, card_band_three_five hq⟩⟩

/-- The standard band-Macaulay input for the three explicit quotient bases.
This is Lemma `lem:macaulaybands` specialized to the monomial basis counts. -/
structure BandMacaulayFor (S : NS) : Prop where
  bound : ∀ {w r : ℕ}, 1 ≤ w → 2 ≤ r →
    r * (bandSurvivors S w r).card ≤
      ((S.Xlevel 1).card + r - 1) * (bandSurvivors S w (r - 1)).card

/-- The five inequalities `eq:depth5mac1` and `eq:depth5mac2`. -/
theorem depth5_macaulay_inequalities {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) (hM : BandMacaulayFor S) :
    3 * c S ≤ (S.Pleft.card + 1) * a S ∧
    4 * f S ≤ (S.Pleft.card + 2) * c S ∧
    5 * h S ≤ (S.Pleft.card + 3) * f S ∧
    4 * (f S + g S) ≤ (S.Pleft.card + 2) * (c S + d S) ∧
    3 * (c S + d S + e S) ≤ (S.Pleft.card + 1) * (a S + b S) := by
  have hn := Pleft_card_eq hconc
  have h13 := hM.bound (w := 1) (r := 3) (by norm_num) (by norm_num)
  norm_num at h13
  rw [card_band_one_three hq, card_band_one_two hq] at h13
  have hcoeff3 : (S.Xlevel 1).card + 2 = S.Pleft.card + 1 := by omega
  rw [hcoeff3] at h13
  have h14 := hM.bound (w := 1) (r := 4) (by norm_num) (by norm_num)
  norm_num at h14
  rw [card_band_one_four hq, card_band_one_three hq] at h14
  have hcoeff4 : (S.Xlevel 1).card + 3 = S.Pleft.card + 2 := by omega
  rw [hcoeff4] at h14
  have h15 := hM.bound (w := 1) (r := 5) (by norm_num) (by norm_num)
  norm_num at h15
  rw [card_band_one_five hq, card_band_one_four hq] at h15
  have hcoeff5 : (S.Xlevel 1).card + 4 = S.Pleft.card + 3 := by omega
  rw [hcoeff5] at h15
  have h24 := hM.bound (w := 2) (r := 4) (by norm_num) (by norm_num)
  norm_num at h24
  rw [card_band_two_four hq, card_band_two_three hq] at h24
  rw [hcoeff4] at h24
  have h33 := hM.bound (w := 3) (r := 3) (by norm_num) (by norm_num)
  norm_num at h33
  rw [card_band_three_three hq, card_band_three_two hq] at h33
  rw [hcoeff3] at h33
  exact ⟨h13, h14, h15, h24, h33⟩

lemma cast_choose_three (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1).choose 3 : ℕ) : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
  have hdesc : (n + 1).descFactorial 3 = (n - 1) * n * (n + 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one]
    have h0 : n + 1 - 0 = n + 1 := by omega
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 1 - 2 = n - 1 := by omega
    rw [h0, h1, h2]
    ring
  have hfact := (Nat.descFactorial_eq_factorial_mul_choose (n + 1) 3).symm
  have hq := congrArg (fun N : ℕ => (N : ℚ)) hfact
  norm_num [hdesc, Nat.factorial] at hq
  rw [Nat.cast_sub hn] at hq
  push_cast at hq
  linarith

/-- The rational arithmetic stage of Theorem `thm:depth5concentrated`. -/
theorem phi5_le_Fform_of_inequalities (n A B C D E F G H : ℕ) (hn : 1 ≤ n)
    (h13 : 3 * C ≤ (n + 1) * A)
    (h14 : 4 * F ≤ (n + 2) * C)
    (h15 : 5 * H ≤ (n + 3) * F)
    (h24 : 4 * (F + G) ≤ (n + 2) * (C + D))
    (h33 : 3 * (C + D + E) ≤ (n + 1) * (A + B))
    (hcap2 : A + B ≤ n.choose 2)
    (hcap3 : C + D + E ≤ (n + 1).choose 3) :
    Depth5Phi.Phi (n : ℚ) ≤
      Depth5Phi.Fform (n : ℚ) (A : ℚ) (B : ℚ) (C : ℚ) (D : ℚ)
        (E : ℚ) (F : ℚ) (G : ℚ) (H : ℚ) := by
  by_cases hn2 : 2 ≤ n
  · have hcap2Q : (A : ℚ) + (B : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      have hcast : ((A + B : ℕ) : ℚ) ≤ (n.choose 2 : ℚ) := by exact_mod_cast hcap2
      push_cast at hcast
      rwa [Nat.cast_choose_two] at hcast
    have hcap3Q : (C : ℚ) + (D : ℚ) + (E : ℚ) ≤
        ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
      have hcast : ((C + D + E : ℕ) : ℚ) ≤ ((n + 1).choose 3 : ℚ) := by exact_mod_cast hcap3
      push_cast at hcast
      rwa [cast_choose_three n (by omega)] at hcast
    have hM13Q : 3 * (C : ℚ) ≤ ((n : ℚ) + 1) * (A : ℚ) := by exact_mod_cast h13
    have hM33Q : 3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) ≤
        ((n : ℚ) + 1) * ((A : ℚ) + (B : ℚ)) := by exact_mod_cast h33
    have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
    have hQ := Depth5Phi.integer_cases_nonneg n (A : ℚ) (B : ℚ) (C : ℚ) (D : ℚ)
      (E : ℚ) hn2Z (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) hcap2Q hcap3Q hM13Q hM33Q
    push_cast at hQ
    have hT15 : 0 ≤ ((n : ℚ) + 3) * (F : ℚ) - 5 * (H : ℚ) := by
      have hQ15 : 5 * (H : ℚ) ≤ ((n : ℚ) + 3) * (F : ℚ) := by exact_mod_cast h15
      linarith
    have hT24 : 0 ≤ ((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) -
        4 * ((F : ℚ) + (G : ℚ)) := by
      have hQ24 : 4 * ((F : ℚ) + (G : ℚ)) ≤
          ((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) := by exact_mod_cast h24
      linarith
    have hT14 : 0 ≤ ((n : ℚ) + 2) * (C : ℚ) - 4 * (F : ℚ) := by
      have hQ14 : 4 * (F : ℚ) ≤ ((n : ℚ) + 2) * (C : ℚ) := by exact_mod_cast h14
      linarith
    rw [Depth5Phi.reduction_identity, ← Depth5Phi.target_identity]
    nlinarith
  · have hn1 : n = 1 := by omega
    subst n
    norm_num at hcap2 hcap3
    have hA : A = 0 := by omega
    have hB : B = 0 := by omega
    have hC : C = 0 := by omega
    have hD : D = 0 := by omega
    have hE : E = 0 := by omega
    have hF : F = 0 := by omega
    have hG : G = 0 := by omega
    have hH : H = 0 := by omega
    subst A
    subst B
    subst C
    subst D
    subst E
    subst F
    subst G
    subst H
    norm_num [Depth5Phi.Phi, Depth5Phi.Fform]

/-- **Theorem `thm:depth5concentrated`**, with only condensed Macaulay and the
exact Proposition 4.5 expansion left as explicit interfaces. -/
theorem depth5concentrated_of_bandMacaulay {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) (hM : BandMacaulayFor S)
    (hF : (S.W0 : ℚ) - (S.rho : ℚ) =
      4 * (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) +
        (3 * (S.Pleft.card : ℚ) - 5) * (S.alpha 2 : ℚ) +
        (2 * (S.Pleft.card : ℚ) - 5) * (S.alpha 3 : ℚ) +
        ((S.Pleft.card : ℚ) - 5) * (S.alpha 4 : ℚ) - 5 * (S.alpha 5 : ℚ)) :
    Depth5Phi.Phi (S.Pleft.card : ℚ) ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  obtain ⟨h13, h14, h15, h24, h33⟩ := depth5_macaulay_inequalities hq hconc hM
  obtain ⟨hcap2, hcap3⟩ := depth5_sumset_bounds hconc
  obtain ⟨ha2, ha3, ha4, ha5⟩ := alpha_beta_identities hq hconc
  have hF' : (S.W0 : ℚ) - (S.rho : ℚ) =
      Depth5Phi.Fform (S.Pleft.card : ℚ) (a S : ℚ) (b S : ℚ) (c S : ℚ)
        (d S : ℚ) (e S : ℚ) (f S : ℚ) (g S : ℚ) (h S : ℚ) := by
    rw [ha2, ha3, ha4, ha5] at hF
    unfold Depth5Phi.Fform
    push_cast at hF ⊢
    convert hF using 1
  rw [hF']
  exact phi5_le_Fform_of_inequalities S.Pleft.card (a S) (b S) (c S) (d S)
    (e S) (f S) (g S) (h S) (by have := Pleft_card_eq hconc; omega)
    h13 h14 h15 h24 h33 hcap2 hcap3

lemma cast_choose_four (n : ℕ) :
    (n.choose 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  by_cases hn : 3 ≤ n
  · have hdesc : n.descFactorial 4 = (n - 3) * (n - 2) * (n - 1) * n := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one]
      have h0 : n - 0 = n := by omega
      rw [h0]
      ring
    have hfact := (Nat.descFactorial_eq_factorial_mul_choose n 4).symm
    have hq := congrArg (fun N : ℕ => (N : ℚ)) hfact
    norm_num [hdesc, Nat.factorial] at hq
    rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)] at hq
    push_cast at hq
    linarith
  · have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl | rfl <;> norm_num [Nat.choose]

/-- The polynomial and binomial forms of `Φ₅` agree. -/
lemma phi_eq_Phi (n : ℕ) : Depth5P4.phi n = Depth5Phi.Phi (n : ℚ) := by
  rw [Depth5P4.phi, Depth5Phi.Phi, cast_choose_four]
  ring

/-- Paper-form concentrated depth-five theorem on the project's actual `NS`
definitions, modulo the two precisely isolated external interfaces. -/
theorem depth5concentrated {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) (hM : BandMacaulayFor S)
    (hF : (S.W0 : ℚ) - (S.rho : ℚ) =
      4 * (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) +
        (3 * (S.Pleft.card : ℚ) - 5) * (S.alpha 2 : ℚ) +
        (2 * (S.Pleft.card : ℚ) - 5) * (S.alpha 3 : ℚ) +
        ((S.Pleft.card : ℚ) - 5) * (S.alpha 4 : ℚ) - 5 * (S.alpha 5 : ℚ)) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  rw [phi_eq_Phi]
  exact depth5concentrated_of_bandMacaulay hq hconc hM hF

/-- High generators for the band-`w` quotient. -/
def JHiBandGen (S : NS) (A : Finset ℕ) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.2 ∈ sumExact A p.1 ∧
    p.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ p.2

/-- Generators of `I^(w) = J_Ap + J_hi^(w) + (U)`. -/
def IGenBand (S : NS) (A : Finset ℕ) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  JApGen S A p ∨ JHiBandGen S A w p ∨ UGen A p

theorem mem_band_ideal_iff {S : NS} {A : Finset ℕ} {w : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hApos : ∀ a ∈ A, S.mult ≤ a) {j ν : ℕ} (hmon : Mon A (j, ν)) :
    monIdeal A (IGenBand S A w) (j, ν) ↔
      (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) ∨
      (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
      (1 ≤ j ∧ ν ∈ sumExact A j ∧ j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν) := by
  constructor
  · -- forward: a product of a generator and a monomial
    rintro ⟨g, h, hg, hh, hsum⟩
    unfold IGenBand at hg
    rcases hg with hgJAp | (hgJHi | hgU)
    · -- J_Ap generator
      right; left
      simp only [JApGen] at hgJAp
      rcases hgJAp with ⟨-, hmle, hsub⟩
      have hhS : h.2 ∈ S := sumLe_subset_of_subset hA hh
      have hsum2 : ν = g.2 + h.2 := by
        have := congrArg Prod.snd hsum
        simpa using this.symm
      refine ⟨?_, ?_⟩
      · -- m ≤ ν
        omega
      · have : ν - S.mult = (g.2 - S.mult) + h.2 := by omega
        rw [this]
        exact S.add_mem hsub hhS
    · -- J_hi generator
      rcases hgJHi with ⟨hj1, hexact, hcut⟩
      by_cases hhprev : h.2 ∈ sumLe A (h.1 - 1)
      · by_cases hh0 : h.1 = 0
        · -- the cofactor is the monomial 1: the generator itself is J_hi
          right; right
          have h2zero : h.2 = 0 := by
            have := hhprev
            rw [hh0] at this
            exact mem_sumLe_zero.mp this
          have hprod0 : h = (0, 0) := by
            ext <;> simp [hh0, h2zero]
          have hg_eq : g = (j, ν) := by
            rw [← hsum, hprod0]
            ext <;> simp
          have hj1' : 1 ≤ j := by
            simpa [hg_eq] using hj1
          have hexact' : ν ∈ sumExact A j := by
            simpa [hg_eq] using hexact
          have hcut' : j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν := by
            simpa [hg_eq] using hcut
          exact ⟨hj1', hexact', hcut'⟩
        · -- the cofactor uses at most j-1 summands
          left
          have hhpos : 1 ≤ h.1 := by omega
          have hdeg : h.1 + 1 ≤ j := by
            have := congrArg Prod.fst hsum
            simp only [Prod.fst_add] at this
            omega
          refine ⟨by omega, ?_⟩
          have hsplit : j - 1 = g.1 + (h.1 - 1) := by
            have := congrArg Prod.fst hsum
            simp only [Prod.fst_add] at this
            omega
          rw [hsplit]
          have hgLe : g.2 ∈ sumLe A g.1 := by
            rw [mem_sumLe]
            exact ⟨g.1, le_rfl, hexact⟩
          have hprod : g.2 + h.2 ∈ sumLe A (g.1 + (h.1 - 1)) := by
            rw [mem_sumLe] at hgLe hhprev ⊢
            rcases hgLe with ⟨r, hr, hgr⟩
            rcases hhprev with ⟨s, hs, hhs⟩
            refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
            exact sumExact_add_mem hgr hhs
          have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          rwa [hνeq]
      · -- the cofactor uses exactly h.1 summands
        right; right
        have hmemLe := hh
        unfold Mon at hmemLe
        rw [mem_sumLe] at hmemLe
        rcases hmemLe with ⟨s, hsle, hhs⟩
        have hs_eq : s = h.1 := by
          by_contra hne
          have hslt : s < h.1 := lt_of_le_of_ne hsle hne
          apply hhprev
          rw [mem_sumLe]
          refine ⟨s, ?_, hhs⟩
          omega
        subst hs_eq
        refine ⟨?_, ?_, ?_⟩
        · have := congrArg Prod.fst hsum
          simp only [Prod.fst_add] at this
          omega
        · have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          have hdeg : g.1 + h.1 = j := by
            have := congrArg Prod.fst hsum
            simpa using this
          rw [hνeq]
          simpa [hdeg] using sumExact_add_mem hexact hhs
        · have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          have hdeg := congrArg Prod.fst hsum
          simp only [Prod.fst_add] at hdeg
          have hcut' : g.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ g.2 := by
            simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcut
          have hcut2 : j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ g.2 + h.2 := by
            have hmul : j * S.mult = g.1 * S.mult + h.1 * S.mult := by
              rw [← Nat.add_mul, hdeg]
            rw [hmul]
            have : g.1 * S.mult + h.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho)
                ≤ g.2 + h.2 := by
              calc
                g.1 * S.mult + h.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho)
                    = (g.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho)) + h.1 * S.mult := by omega
                _ ≤ g.2 + h.1 * S.mult := Nat.add_le_add_right hcut' _
                _ ≤ g.2 + h.2 := by
                  have : h.1 * S.mult ≤ h.2 := by
                    exact sumExact_ge hApos hhs
                  exact Nat.add_le_add_left this g.2
            exact this
          simpa [hνeq] using hcut2
    · -- U generator
      left
      rcases hgU with ⟨hg1, hgprev⟩
      have hdeg := congrArg Prod.fst hsum
      simp only [Prod.fst_add] at hdeg
      refine ⟨by omega, ?_⟩
      have hsplit : j - 1 = (g.1 - 1) + h.1 := by omega
      rw [hsplit]
      unfold Mon at hh
      rw [mem_sumLe] at hgprev hh ⊢
      rcases hgprev with ⟨r, hr, hgr⟩
      rcases hh with ⟨s, hs, hhs⟩
      refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
      have hνeq : ν = g.2 + h.2 := by
        have := congrArg Prod.snd hsum
        simpa using this.symm
      rw [hνeq]
      exact sumExact_add_mem hgr hhs
  · -- backward: conditions (a), (b), (c) produce a generator decomposition
    intro hcond
    rcases hcond with ⟨hj1, hprev⟩ | (⟨hmle, hsub⟩ | ⟨hj1, hexact, hcut⟩)
    · -- (a) U * t^ν u^{j-1}
      refine ⟨(1, 0), (j - 1, ν), ?_, ?_, ?_⟩
      · right; right
        refine ⟨by norm_num, ?_⟩
        rw [mem_sumLe]
        exact ⟨0, Nat.zero_le 0, mem_sumExact_zero.mpr rfl⟩
      · simpa [Mon, mem_sumLe] using hprev
      · apply Prod.ext
        · dsimp
          omega
        · simp
    · -- (b) the monomial itself is a J_Ap generator
      refine ⟨(j, ν), (0, 0), ?_, Mon_zero A, ?_⟩
      · left
        exact ⟨hmon, hmle, hsub⟩
      · ext <;> simp
    · -- (c) the monomial itself is a J_hi generator
      refine ⟨(j, ν), (0, 0), ?_, Mon_zero A, ?_⟩
      · right; left
        exact ⟨hj1, hexact, hcut⟩
      · ext <;> simp



/-- The survivor basis is exactly the complement of the band monomial ideal. -/
lemma mem_bandSurvivors_iff_not_mem_bandIdeal {S : NS} {w r x : ℕ} :
    x ∈ bandSurvivors S w r ↔
      Mon (firstLevelPrims S) (r, x) ∧
      ¬ monIdeal (firstLevelPrims S) (IGenBand S (firstLevelPrims S) w) (r, x) := by
  have hmon : Mon (firstLevelPrims S) (r, x) ↔
      x ∈ sumLe (firstLevelPrims S) r := Iff.rfl
  rw [mem_bandSurvivors, ← hmon]
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨hm, ?_⟩
    intro hi
    apply hb
    exact (mem_band_ideal_iff (firstLevelPrims_subset_S S)
      (firstLevelPrims_ge_mult S) hm).mp hi
  · rintro ⟨hm, hb⟩
    refine ⟨hm, ?_⟩
    intro hbad
    apply hb
    apply (mem_band_ideal_iff (firstLevelPrims_subset_S S)
      (firstLevelPrims_ge_mult S) hm).mpr
    exact hbad

#print axioms Depth5Bands.mem_band_ideal_iff
#print axioms Depth5Bands.mem_bandSurvivors_iff_not_mem_bandIdeal

#print axioms Depth5Bands.card_bandSurvivors
#print axioms Depth5Bands.alpha_beta_identities
#print axioms Depth5Bands.depth5_sumset_bounds
#print axioms Depth5Bands.depth5_macaulay_inequalities
#print axioms Depth5Bands.depth5concentrated

end Depth5Bands
end NumericalSemigroup

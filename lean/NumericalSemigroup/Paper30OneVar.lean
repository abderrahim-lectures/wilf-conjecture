import Mathlib
import NumericalSemigroup.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Paper 30, one-variable canonical ideal and semigroup inequalities

This module formalizes the analytic (non-census) content of
`papers/wilf-monomial-apery.tex` Section 5 (`prop:d1-census`) and the
elementary parts of the completion-inequality discussion.

Main results:
* `oneVarIdeal K S = Ideal.span {X ^ S.mult}` for the numerical semigroup `S`
  and the one-variable canonical monomial ideal
  `I_S = <x^s : s in S \ {0}>`;
* `finrank K (K[x] / I_S) = m` and `finrank K (I_S / I_S^2) = m`;
* the source monomial condition `e = m` and `c = m` holds exactly for the
  ordinary semigroup `T_{m,1} = {0} union [m, infinity)`;
* the true semigroup statement replacing the paper's `n(S)=ell(S)` claim:
  `n(S) = |P cap L| < |L| = ell(S)` always, and `n(S) = 0` iff `ell(S)=1`
  iff `S` is ordinary;
* `W(S) = 0` for ordinary semigroups, and the completion inequality is
  equivalent to `0 <= W(S)` (i.e. to Wilf's inequality) with the trivial
  implication `c <= n*ell -> 0 <= W`.
-/

open Polynomial

namespace NumericalSemigroup

namespace Paper30OneVar

/-- `ell = |L|`. -/
noncomputable def ell (S : NS) : ℕ := S.L.card

/-- `n = |P cap L|`. -/
noncomputable def n (S : NS) : ℕ := S.Pleft.card

/-- The ordinary numerical semigroup `T_{m,1} = {0} union [m, infinity)`,
as a predicate on an existing `NS` (with its own multiplicity). -/
def IsOrdinary (S : NS) : Prop :=
  ∀ x : ℕ, x ∈ S ↔ x = 0 ∨ S.mult ≤ x

/-- The source monomial condition of Lemma 4.5 at `d = 1`, i.e. both
canonical equalities `e(S) = ell(I_S/I_S^2)` and
`c(S) = ell(k[x]/I_S)`.  Since both right-hand sides equal `m`, this says
`e = m` and `c = m`. -/
def SourceMonomialCondition (S : NS) : Prop :=
  S.embeddingDim = S.mult ∧ S.conductor = S.mult

/-- The "completion inequality" checked in the Paper 30 census:
when `n * ell < c`,
`ell * W0 >= (ell - q) * (n * ell - c)`. -/
def CompletionInequality (S : NS) : Prop :=
  S.Pleft.card * S.L.card < S.conductor →
    (S.L.card : ℤ) * S.W0 ≥
      ((S.L.card : ℤ) - (S.q : ℤ)) *
        (((S.Pleft.card * S.L.card : ℕ) : ℤ) - (S.conductor : ℤ))

end Paper30OneVar

open Paper30OneVar

/-! ## Elementary numerical-semigroup facts -/

namespace NS

lemma one_not_mem (S : NS) : (1 : ℕ) ∉ S := by
  intro h1
  rcases S.exists_gap with ⟨g, hg⟩
  have hall : ∀ x : ℕ, x ∈ S := by
    intro x
    induction x with
    | zero => exact S.zero_mem
    | succ k ih =>
        have h : k + 1 ∈ S := S.add_mem ih h1
        simpa [Nat.succ_eq_add_one] using h
  exact hg (hall g)

lemma two_le_mult (S : NS) : 2 ≤ S.mult := by
  have hpos := S.mult_pos
  by_contra h
  have hm1 : S.mult = 1 := by omega
  exact S.one_not_mem (hm1 ▸ S.mult_mem)

lemma zero_mem_L (S : NS) : (0 : ℕ) ∈ S.L :=
  (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩

lemma Pleft_subset_L (S : NS) : S.Pleft ⊆ S.L := by
  intro x hx
  rcases (S.mem_Pleft).1 hx with ⟨hprim, hltc⟩
  exact (S.mem_L).2 ⟨((S.mem_primitives).1 hprim).1, hltc⟩

lemma zero_not_mem_Pleft (S : NS) : (0 : ℕ) ∉ S.Pleft := by
  intro h
  have hprim : S.IsPrimitive 0 := (S.mem_primitives).1 ((S.mem_Pleft).1 h).1
  exact (Nat.lt_irrefl 0) hprim.2.1

lemma Pleft_ssubset_L (S : NS) : S.Pleft ⊂ S.L := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨S.Pleft_subset_L, ?_⟩
  intro heq
  have h0 : (0 : ℕ) ∈ S.Pleft := by
    rw [heq]
    exact S.zero_mem_L
  exact S.zero_not_mem_Pleft h0

lemma card_Pleft_lt_card_L (S : NS) : S.Pleft.card < S.L.card :=
  Finset.card_lt_card S.Pleft_ssubset_L

/-- Any element of a list of naturals is at most the sum of the list. -/
lemma le_list_sum_of_mem {l : List ℕ} {p : ℕ} (hp : p ∈ l) : p ≤ l.sum := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
      rw [List.mem_cons] at hp
      rcases hp with rfl | hpt
      · simp
      · have h := ih hpt
        rw [List.sum_cons]
        omega

/-- Every positive element of `S` is a sum of primitive elements. -/
lemma exists_list_primitives (S : NS) {x : ℕ} (hx : x ∈ S) :
    ∃ l : List ℕ, (∀ p ∈ l, S.IsPrimitive p) ∧ l.sum = x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨[], by simp, by simp⟩
      · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
        by_cases hp : S.IsPrimitive x
        · exact ⟨[x], by simp [hp], by simp⟩
        · have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
            by_contra h
            apply hp
            refine ⟨hx, hpos, ?_⟩
            intro y z hy hz hypos hzpos hxy
            exact h ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          rcases hdec with ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          have hyx : y < x := by omega
          have hzx : z < x := by omega
          rcases ih y hyx hy with ⟨ly, hly, hsumy⟩
          rcases ih z hzx hz with ⟨lz, hlz, hsumz⟩
          refine ⟨ly ++ lz, ?_, ?_⟩
          · intro p hp'
            rw [List.mem_append] at hp'
            rcases hp' with hp' | hp'
            · exact hly p hp'
            · exact hlz p hp'
          · simp [List.sum_append, hsumy, hsumz, hxy]

/-- The paper's stated condition `n(S) = ell(S)` is false for every proper
numerical semigroup: `n(S) < ell(S)` always because `0 in L \ P`. -/
theorem n_lt_ell (S : NS) : S.Pleft.card < S.L.card :=
  S.card_Pleft_lt_card_L

theorem n_ne_ell (S : NS) : S.Pleft.card ≠ S.L.card :=
  Nat.ne_of_lt S.n_lt_ell

lemma card_Pleft_eq_zero_iff_card_L_eq_one (S : NS) :
    S.Pleft.card = 0 ↔ S.L.card = 1 := by
  constructor
  · intro hcard
    have hempty : S.Pleft = ∅ := Finset.card_eq_zero.mp hcard
    have hL : S.L = {0} := by
      apply Finset.Subset.antisymm
      · intro x hx
        rw [Finset.mem_singleton]
        by_contra hx0
        have hxS : x ∈ S := ((S.mem_L).1 hx).1
        have hxlt : x < S.conductor := ((S.mem_L).1 hx).2
        rcases S.exists_list_primitives hxS with ⟨l, hprim, hsum⟩
        have hne : l ≠ [] := by
          intro hl
          subst hl
          simp at hsum
          omega
        rcases List.exists_mem_of_ne_nil l hne with ⟨p, hp⟩
        have hp_le : p ≤ x := by
          rw [← hsum]
          exact le_list_sum_of_mem hp
        have hpprim : S.IsPrimitive p := hprim p hp
        have hpPleft : p ∈ S.Pleft :=
          (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpprim, Nat.lt_of_le_of_lt hp_le hxlt⟩
        rw [hempty] at hpPleft
        simp at hpPleft
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact S.zero_mem_L
    rw [hL]
    simp
  · intro hcard
    have hlt := S.card_Pleft_lt_card_L
    omega

lemma conductor_eq_mult_of_isOrdinary (S : NS) (hord : IsOrdinary S) :
    S.conductor = S.mult := by
  have hc_le_m : S.conductor ≤ S.mult := by
    unfold NS.conductor
    have hfrob_lt : S.frob < S.mult := by
      by_contra hge
      have hfrobS : S.frob ∈ S := (hord S.frob).2 (Or.inr (Nat.le_of_not_gt hge))
      exact S.frob_not_mem hfrobS
    omega
  have hm_le_c : S.mult ≤ S.conductor :=
    S.mult_le S.conductor_mem S.conductor_pos
  exact le_antisymm hc_le_m hm_le_c

lemma conductor_eq_mult_iff_isOrdinary (S : NS) :
    S.conductor = S.mult ↔ IsOrdinary S := by
  constructor
  · rintro hcm x
    constructor
    · intro hxS
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (S.mult_le hxS (Nat.pos_of_ne_zero hx0))
    · intro hx
      rcases hx with rfl | hmle
      · exact S.zero_mem
      · apply S.mem_of_conductor_le
        rw [hcm]
        exact hmle
  · intro hord
    exact S.conductor_eq_mult_of_isOrdinary hord

lemma card_L_eq_one_iff_isOrdinary (S : NS) :
    S.L.card = 1 ↔ IsOrdinary S := by
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have h0 : (0 : ℕ) ∈ S.L := S.zero_mem_L
    have ha0 : a = 0 := by
      rw [ha] at h0
      have h0' : (0 : ℕ) = a := by simpa using h0
      omega
    have hL : S.L = {0} := by
      rw [ha, ha0]
    have hc_le_m : S.conductor ≤ S.mult := by
      by_contra hnot
      have hm_lt_c : S.mult < S.conductor := Nat.lt_of_not_ge hnot
      have hmL : S.mult ∈ S.L := (S.mem_L).2 ⟨S.mult_mem, hm_lt_c⟩
      rw [hL] at hmL
      have hm0 : S.mult = 0 := by simpa using hmL
      exact S.mult_pos.ne' hm0
    have hm_le_c : S.mult ≤ S.conductor :=
      S.mult_le S.conductor_mem S.conductor_pos
    have hcm : S.conductor = S.mult := le_antisymm hc_le_m hm_le_c
    exact (S.conductor_eq_mult_iff_isOrdinary).1 hcm
  · intro hord
    have hL : S.L = {0} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hx
        have hxS : x ∈ S := ((S.mem_L).1 hx).1
        have hxlt : x < S.conductor := ((S.mem_L).1 hx).2
        have hcm : S.conductor = S.mult := S.conductor_eq_mult_of_isOrdinary hord
        rw [hcm] at hxlt
        by_contra hx0
        rcases (hord x).1 hxS with h | hmle
        · exact hx0 h
        · omega
      · intro hx
        subst hx
        exact S.zero_mem_L
    rw [hL]
    simp

lemma card_Pleft_eq_zero_iff_isOrdinary (S : NS) :
    S.Pleft.card = 0 ↔ IsOrdinary S :=
  (S.card_Pleft_eq_zero_iff_card_L_eq_one).trans S.card_L_eq_one_iff_isOrdinary

/-- For an ordinary semigroup the primitive elements are exactly
`{m, m+1, ..., 2m-1}`, hence `e = m`. -/
lemma primitives_eq_Ico_of_isOrdinary (S : NS) (hord : IsOrdinary S) :
    S.primitives = Finset.Ico S.mult (2 * S.mult) := by
  have hcm : S.conductor = S.mult := S.conductor_eq_mult_of_isOrdinary hord
  ext x
  rw [S.mem_primitives, Finset.mem_Ico]
  constructor
  · intro hp
    have hxS := hp.1
    have hxpos := hp.2.1
    have hxlt := S.primitive_lt_conductor_add_mult hp
    rw [hcm] at hxlt
    have hmle : S.mult ≤ x := S.mult_le hxS hxpos
    exact ⟨hmle, by omega⟩
  · rintro ⟨hmle, hxlt⟩
    have hxS : x ∈ S := (hord x).2 (Or.inr hmle)
    refine ⟨hxS, by omega, ?_⟩
    intro y z hy hz hypos hzpos hxy
    have hym : S.mult ≤ y := S.mult_le hy hypos
    have hzm : S.mult ≤ z := S.mult_le hz hzpos
    omega

lemma embeddingDim_eq_mult_of_isOrdinary (S : NS) (hord : IsOrdinary S) :
    S.embeddingDim = S.mult := by
  unfold NS.embeddingDim
  rw [S.primitives_eq_Ico_of_isOrdinary hord, Nat.card_Ico]
  omega

lemma sourceMonomialCondition_iff_isOrdinary (S : NS) :
    SourceMonomialCondition S ↔ IsOrdinary S := by
  constructor
  · rintro ⟨-, hc⟩
    exact (S.conductor_eq_mult_iff_isOrdinary).1 hc
  · intro hord
    exact ⟨S.embeddingDim_eq_mult_of_isOrdinary hord,
      S.conductor_eq_mult_of_isOrdinary hord⟩

/-- The genus of an ordinary semigroup is `m - 1`. -/
lemma gapsFinset_eq_Ico_of_isOrdinary (S : NS) (hord : IsOrdinary S) :
    S.gapsFinset = Finset.Ico 1 S.mult := by
  ext x
  rw [S.mem_gapsFinset, Finset.mem_Ico]
  constructor
  · intro hx
    constructor
    · by_contra h0
      have hx0 : x = 0 := by omega
      exact hx ((hord x).2 (Or.inl hx0))
    · by_contra hge
      exact hx ((hord x).2 (Or.inr (Nat.le_of_not_gt hge)))
  · rintro ⟨h1, hlt⟩
    intro hxS
    rcases (hord x).1 hxS with h | hmle
    · omega
    · omega

lemma genus_eq_mult_sub_one_of_isOrdinary (S : NS) (hord : IsOrdinary S) :
    S.genus = S.mult - 1 := by
  unfold NS.genus
  rw [S.gapsFinset_eq_Ico_of_isOrdinary hord, Nat.card_Ico]

/-- `W(S) = e|L| - c = 0` for every ordinary semigroup. -/
lemma W_eq_zero_of_isOrdinary (S : NS) (hord : IsOrdinary S) : S.W = 0 := by
  have he : S.embeddingDim = S.mult := S.embeddingDim_eq_mult_of_isOrdinary hord
  have hell : S.L.card = 1 := (S.card_L_eq_one_iff_isOrdinary).2 hord
  have hc : S.conductor = S.mult := S.conductor_eq_mult_of_isOrdinary hord
  unfold NS.W
  rw [he, hell, hc]
  push_cast
  ring

/-- If the easy inequality `c <= n|L|` holds, then `W(S) >= 0`. -/
lemma W_nonneg_of_le_n_ell (S : NS)
    (h : S.conductor ≤ S.Pleft.card * S.L.card) : 0 ≤ S.W := by
  have he : S.embeddingDim = S.Pleft.card + S.p S.q :=
    S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) =
      (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by exact_mod_cast he
  have h1 : (S.conductor : ℤ) ≤ (S.Pleft.card : ℤ) * (S.L.card : ℤ) := by
    exact_mod_cast h
  have hp : 0 ≤ (S.p S.q : ℤ) * (S.L.card : ℤ) := by positivity
  unfold NS.W
  rw [heZ]
  nlinarith

/-- The exact algebraic identity underlying the completion inequality:
`q * W = ell * W0 - (ell - q) * (n * ell - c)`. -/
lemma q_mul_W_eq (S : NS) :
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          (((S.Pleft.card * S.L.card : ℕ) : ℤ) - (S.conductor : ℤ)) := by
  have heZ : (S.embeddingDim : ℤ) =
      (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast S.embeddingDim_eq_Pleft_add_pq
  have hmZ : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
    exact_mod_cast S.p_q_add_dq
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  unfold NS.W NS.W0
  push_cast
  rw [heZ]
  have hdZ : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by linarith [hmZ]
  have hrZ : (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.conductor : ℤ) := by
    linarith [hcZ]
  rw [hdZ, hrZ]
  ring

/-- The completion inequality of the census is equivalent to `W(S) >= 0`
(hence, in particular, to Wilf's inequality). -/
theorem completionInequality_iff_W_nonneg (S : NS) :
    CompletionInequality S ↔ 0 ≤ S.W := by
  by_cases hlt : S.Pleft.card * S.L.card < S.conductor
  · have hqpos : (0 : ℤ) < (S.q : ℤ) := by
      exact_mod_cast S.q_pos
    have hid := S.q_mul_W_eq
    constructor
    · intro hcomp
      have hcomp' : ((S.L.card : ℤ) - (S.q : ℤ)) *
          (((S.Pleft.card * S.L.card : ℕ) : ℤ) - (S.conductor : ℤ)) ≤
          (S.L.card : ℤ) * S.W0 := hcomp hlt
      have hqW : 0 ≤ (S.q : ℤ) * S.W := by
        rw [hid]
        linarith
      nlinarith
    · intro hW _
      have hqW : 0 ≤ (S.q : ℤ) * S.W := by positivity
      rw [hid] at hqW
      linarith
  · have hge : S.conductor ≤ S.Pleft.card * S.L.card := Nat.le_of_not_gt hlt
    have hW := S.W_nonneg_of_le_n_ell hge
    constructor
    · intro _
      exact hW
    · rintro _ h
      exact absurd h hlt

lemma conductor_ge_mult (S : NS) : S.mult ≤ S.conductor :=
  S.mult_le S.conductor_mem S.conductor_pos

lemma q_eq_one_iff_isOrdinary (S : NS) : S.q = 1 ↔ IsOrdinary S := by
  constructor
  · intro hq
    have hc_le : S.conductor ≤ S.mult := by
      have h := S.conductor_le_q_mul
      rw [hq, one_mul] at h
      exact h
    have hm_le : S.mult ≤ S.conductor := S.conductor_ge_mult
    exact (S.conductor_eq_mult_iff_isOrdinary).1 (le_antisymm hc_le hm_le)
  · intro hord
    have hcm : S.conductor = S.mult := S.conductor_eq_mult_of_isOrdinary hord
    unfold NS.q
    rw [hcm]
    have hm : 2 ≤ S.mult := S.two_le_mult
    apply Nat.div_eq_of_lt_le
    · omega
    · omega

lemma rho_eq_zero_of_isOrdinary (S : NS) (hord : IsOrdinary S) : S.rho = 0 := by
  unfold NS.rho
  rw [S.q_eq_one_iff_isOrdinary.mpr hord, S.conductor_eq_mult_of_isOrdinary hord, one_mul,
    Nat.sub_self]

lemma dq_eq_zero_of_isOrdinary (S : NS) (hord : IsOrdinary S) : S.dq = 0 := by
  unfold NS.dq
  apply Finset.card_eq_zero.mpr
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  rcases (S.mem_Dq).1 hx with ⟨hxS, hxlev, hxnp⟩
  have hq : S.q = 1 := S.q_eq_one_iff_isOrdinary.mpr hord
  have hrho : S.rho = 0 := S.rho_eq_zero_of_isOrdinary hord
  unfold NS.inLevel at hxlev
  rw [hq, hrho] at hxlev
  have hxprim : x ∈ S.primitives := by
    rw [S.primitives_eq_Ico_of_isOrdinary hord, Finset.mem_Ico]
    constructor <;> omega
  exact hxnp hxprim

lemma p_q_eq_mult_of_isOrdinary (S : NS) (hord : IsOrdinary S) :
    S.p S.q = S.mult := by
  have hsum := S.p_q_add_dq
  have hdq : S.dq = 0 := S.dq_eq_zero_of_isOrdinary hord
  omega

lemma W0_eq_zero_of_isOrdinary (S : NS) (hord : IsOrdinary S) : S.W0 = 0 := by
  unfold NS.W0
  have hq : S.q = 1 := S.q_eq_one_iff_isOrdinary.mpr hord
  have hrho : S.rho = 0 := S.rho_eq_zero_of_isOrdinary hord
  have hdq : S.dq = 0 := S.dq_eq_zero_of_isOrdinary hord
  have hn : S.Pleft.card = 0 := (S.card_Pleft_eq_zero_iff_isOrdinary).mpr hord
  have hell : S.L.card = 1 := (S.card_L_eq_one_iff_isOrdinary).mpr hord
  rw [hn, hell, hq, hdq, hrho]
  simp

/-- The embedding dimension is at most the multiplicity: distinct primitive
elements have distinct residues modulo `m`. -/
lemma embeddingDim_le_mult (S : NS) : S.embeddingDim ≤ S.mult := by
  classical
  let f : S.primitives → Fin S.mult := fun p =>
    ⟨p.1 % S.mult, Nat.mod_lt _ S.mult_pos⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have hmod : p.1 % S.mult = q.1 % S.mult := by
      have := congrArg Fin.val hpq
      simpa [f] using this
    by_contra hne
    have hpS : p.1 ∈ S := ((S.mem_primitives).1 p.2).1
    have hqS : q.1 ∈ S := ((S.mem_primitives).1 q.2).1
    have hpprim : S.IsPrimitive p.1 := (S.mem_primitives).1 p.2
    have hqprim : S.IsPrimitive q.1 := (S.mem_primitives).1 q.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : p.1 ≤ q.1 := Nat.le_of_lt hlt
      have hmodEq : p.1 ≡ q.1 [MOD S.mult] := by
        unfold Nat.ModEq
        exact hmod
      have hdvd : S.mult ∣ q.1 - p.1 := (Nat.modEq_iff_dvd' hle).1 hmodEq
      rcases hdvd with ⟨k, hk⟩
      have hdS : q.1 - p.1 ∈ S := by
        rw [hk, Nat.mul_comm]
        exact S.mul_mult_mem k
      have hdpos : 0 < q.1 - p.1 := Nat.sub_pos_of_lt hlt
      have hqeq : q.1 = p.1 + (q.1 - p.1) := by omega
      exact hqprim.2.2 p.1 (q.1 - p.1) hpS hdS hpprim.2.1 hdpos hqeq
    · have hle : q.1 ≤ p.1 := Nat.le_of_lt hgt
      have hmodEq : q.1 ≡ p.1 [MOD S.mult] := by
        unfold Nat.ModEq
        exact hmod.symm
      have hdvd : S.mult ∣ p.1 - q.1 := (Nat.modEq_iff_dvd' hle).1 hmodEq
      rcases hdvd with ⟨k, hk⟩
      have hdS : p.1 - q.1 ∈ S := by
        rw [hk, Nat.mul_comm]
        exact S.mul_mult_mem k
      have hdpos : 0 < p.1 - q.1 := Nat.sub_pos_of_lt hgt
      have hpeq : p.1 = q.1 + (p.1 - q.1) := by omega
      exact hpprim.2.2 q.1 (p.1 - q.1) hqS hdS hqprim.2.1 hdpos hpeq
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [NS.embeddingDim, Fintype.card_coe] using hcard

/-- The carrier of the ordinary semigroup `T_{m,1}`. -/
def ordinaryCarrier (m : ℕ) : Set ℕ := {n : ℕ | n = 0 ∨ m ≤ n}

lemma ordinaryCarrier_add {m : ℕ} {a b : ℕ}
    (ha : a ∈ ordinaryCarrier m) (hb : b ∈ ordinaryCarrier m) :
    a + b ∈ ordinaryCarrier m := by
  rcases ha with rfl | ham
  · simpa using hb
  · exact Or.inr (le_trans ham (Nat.le_add_right a b))

lemma ordinaryCarrier_finite_compl (m : ℕ) :
    {n : ℕ | n ∉ ordinaryCarrier m}.Finite := by
  have hsub : {n : ℕ | n ∉ ordinaryCarrier m} ⊆ (Finset.Ico 1 m : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_Ico]
    constructor
    · by_contra h0
      exact hn (Or.inl (by omega))
    · by_contra hge
      exact hn (Or.inr (Nat.le_of_not_gt hge))
  exact (Finset.finite_toSet (Finset.Ico 1 m)).subset hsub

lemma ordinaryCarrier_one_not_mem {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℕ) ∉ ordinaryCarrier m := by
  intro h
  rcases h with h0 | hmle
  · omega
  · omega

/-- The ordinary numerical semigroup `T_{m,1}` for `m >= 2`. -/
noncomputable def ordinaryNS (m : ℕ) (hm : 2 ≤ m) : NS where
  carrier := ordinaryCarrier m
  zero_mem := Or.inl rfl
  add_mem := fun ha hb => ordinaryCarrier_add ha hb
  finite_compl := ordinaryCarrier_finite_compl m
  exists_gap := ⟨1, ordinaryCarrier_one_not_mem hm⟩

lemma ordinaryNS_carrier (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).carrier = ordinaryCarrier m := rfl

lemma ordinaryNS_mult (m : ℕ) (hm : 2 ≤ m) : (ordinaryNS m hm).mult = m := by
  apply le_antisymm
  · exact (ordinaryNS m hm).mult_le (show m ∈ (ordinaryNS m hm) from Or.inr le_rfl) (by omega)
  · have hmem : (ordinaryNS m hm).mult ∈ (ordinaryNS m hm) :=
      (ordinaryNS m hm).mult_mem
    change (ordinaryNS m hm).mult ∈ ordinaryCarrier m at hmem
    rcases hmem with h0 | hge
    · have hpos := (ordinaryNS m hm).mult_pos
      omega
    · exact hge

lemma ordinaryNS_isOrdinary (m : ℕ) (hm : 2 ≤ m) : IsOrdinary (ordinaryNS m hm) := by
  intro x
  rw [ordinaryNS_mult]
  constructor
  · intro hx
    exact hx
  · intro hx
    exact hx

lemma isOrdinary_carrier_eq_ordinaryCarrier (S : NS) (hord : IsOrdinary S) :
    S.carrier = ordinaryCarrier S.mult := by
  ext x
  exact hord x

/-- The 13 ordinary semigroups of genus at most 13, indexed by
`i in Fin 13` with multiplicity `i + 2`. -/
noncomputable def ordinaryFamily (i : Fin 13) : NS :=
  ordinaryNS (i.1 + 2) (by omega)

lemma ordinaryFamily_mult (i : Fin 13) : (ordinaryFamily i).mult = i.1 + 2 := by
  unfold ordinaryFamily
  exact ordinaryNS_mult _ _

lemma ordinaryFamily_injective : Function.Injective ordinaryFamily := by
  intro i j hij
  have h1 := congrArg NS.mult hij
  rw [ordinaryFamily_mult, ordinaryFamily_mult] at h1
  apply Fin.ext
  omega

lemma ordinaryFamily_genus (i : Fin 13) : (ordinaryFamily i).genus ≤ 13 := by
  have hord : IsOrdinary (ordinaryFamily i) := by
    unfold ordinaryFamily
    exact ordinaryNS_isOrdinary _ _
  rw [(ordinaryFamily i).genus_eq_mult_sub_one_of_isOrdinary hord, ordinaryFamily_mult]
  have := i.2
  omega

/-- Analytically (without enumerating the 2413 semigroups), the ordinary
semigroups of genus at most 13 are exactly the 13 semigroups `T_{m,1}` with
`2 <= m <= 14`. -/
theorem ordinary_of_genus_le_thirteen (S : NS) (hord : IsOrdinary S) (hg : S.genus ≤ 13) :
    ∃ i : Fin 13, S.carrier = (ordinaryFamily i).carrier := by
  have hm2 : 2 ≤ S.mult := S.two_le_mult
  have hgen : S.genus = S.mult - 1 := S.genus_eq_mult_sub_one_of_isOrdinary hord
  have hle : S.mult ≤ 14 := by omega
  let i : Fin 13 := ⟨S.mult - 2, by omega⟩
  refine ⟨i, ?_⟩
  have h1 : S.carrier = ordinaryCarrier S.mult := S.isOrdinary_carrier_eq_ordinaryCarrier hord
  have h2 : (ordinaryFamily i).carrier = ordinaryCarrier S.mult := by
    unfold ordinaryFamily
    show ordinaryCarrier (i.1 + 2) = ordinaryCarrier S.mult
    have hidx : i.1 + 2 = S.mult := by
      simp [i]
      omega
    rw [hidx]
  exact h1.trans h2.symm


lemma two_le_card_L_of_not_isOrdinary (S : NS) (h : ¬ IsOrdinary S) :
    2 ≤ S.L.card := by
  have h1 : S.L.card ≠ 1 := fun hc => h ((S.card_L_eq_one_iff_isOrdinary).1 hc)
  have hpos : 0 < S.L.card := Finset.card_pos.mpr ⟨0, S.zero_mem_L⟩
  omega

lemma two_le_card_L_of_two_le_q (S : NS) (hq : 2 ≤ S.q) : 2 ≤ S.L.card := by
  apply S.two_le_card_L_of_not_isOrdinary
  intro hord
  have hq1 : S.q = 1 := (S.q_eq_one_iff_isOrdinary).2 hord
  omega

lemma card_L_eq_one_iff_q_eq_one (S : NS) : S.L.card = 1 ↔ S.q = 1 :=
  (S.card_L_eq_one_iff_isOrdinary).trans (S.q_eq_one_iff_isOrdinary).symm

lemma p_q_le_mult (S : NS) : S.p S.q ≤ S.mult := by
  have h := S.p_q_add_dq
  omega

lemma dq_le_mult (S : NS) : S.dq ≤ S.mult := by
  have h := S.p_q_add_dq
  omega


noncomputable def gapsBelowConductor (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range S.conductor).filter (fun n => n ∉ S)

lemma gapsFinset_eq_range_filter_not_mem (S : NS) :
    S.gapsFinset = S.gapsBelowConductor := by
  classical
  unfold gapsBelowConductor
  ext n
  rw [S.mem_gapsFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hn
    refine ⟨?_, hn⟩
    by_contra hge
    exact hn (S.mem_of_conductor_le (Nat.le_of_not_gt hge))
  · rintro ⟨_, hn⟩
    exact hn

lemma card_L_le_conductor (S : NS) : S.L.card ≤ S.conductor := by
  have hsub : S.L ⊆ Finset.range S.conductor := by
    intro n hn
    exact Finset.mem_range.mpr ((S.mem_L).1 hn).2
  calc
    S.L.card ≤ (Finset.range S.conductor).card := Finset.card_le_card hsub
    _ = S.conductor := Finset.card_range _

lemma genus_eq_conductor_sub_card_L (S : NS) :
    S.genus = S.conductor - S.L.card := by
  classical
  unfold NS.genus
  rw [S.gapsFinset_eq_range_filter_not_mem]
  unfold gapsBelowConductor
  have hL : S.L = (Finset.range S.conductor).filter (fun n => n ∈ S) := by
    ext n
    simp [S.mem_L, Finset.mem_filter, Finset.mem_range, and_comm]
  have hcardL : S.L.card =
      ((Finset.range S.conductor).filter (fun n => n ∈ S)).card := by rw [hL]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range S.conductor) (p := fun n => n ∈ S)
  rw [Finset.card_range] at hpart
  omega

lemma conductor_eq_genus_add_card_L (S : NS) :
    S.conductor = S.genus + S.L.card := by
  have hg := S.genus_eq_conductor_sub_card_L
  have hle := S.card_L_le_conductor
  omega

/-- Wilf's integer `W = e ell - c = (e - 1) ell - genus`. -/
lemma W_eq_ell_mul_sub_one_sub_genus (S : NS) :
    S.W = ((S.embeddingDim : ℤ) - 1) * (S.L.card : ℤ) - (S.genus : ℤ) := by
  have hcZ : (S.conductor : ℤ) =
      (S.genus : ℤ) + (S.L.card : ℤ) := by
    exact_mod_cast S.conductor_eq_genus_add_card_L
  unfold NS.W
  rw [hcZ]
  ring

/-- `W0 - q p_q = n ell - c`, the integer identity behind the completion
inequality. -/
lemma W0_sub_q_pq_eq (S : NS) :
    S.W0 - (S.q : ℤ) * (S.p S.q : ℤ) =
      (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) := by
  have hmZ : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
    exact_mod_cast S.p_q_add_dq
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  unfold NS.W0
  have hdZ : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by linarith
  have hrZ : (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.conductor : ℤ) := by
    linarith
  rw [hdZ, hrZ]
  ring


lemma isPrimitive_mult (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hym : S.mult ≤ y := S.mult_le hy hypos
  have hzm : S.mult ≤ z := S.mult_le hz hzpos
  omega

lemma mult_mem_Pleft_iff_not_isOrdinary (S : NS) :
    S.mult ∈ S.Pleft ↔ ¬ IsOrdinary S := by
  constructor
  · intro hmP hord
    have hltc := ((S.mem_Pleft).1 hmP).2
    have hcm := S.conductor_eq_mult_of_isOrdinary hord
    omega
  · intro hnot
    refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 S.isPrimitive_mult, ?_⟩
    have hle := S.conductor_ge_mult
    have hne : S.conductor ≠ S.mult := by
      intro h
      exact hnot ((S.conductor_eq_mult_iff_isOrdinary).1 h)
    omega

lemma two_le_q_iff_two_le_card_L (S : NS) :
    2 ≤ S.q ↔ 2 ≤ S.L.card := by
  constructor
  · exact S.two_le_card_L_of_two_le_q
  · intro h
    by_contra hq
    have hq1 : S.q = 1 := by have := S.q_pos; omega
    have hord : IsOrdinary S := (S.q_eq_one_iff_isOrdinary).1 hq1
    have hL1 : S.L.card = 1 := (S.card_L_eq_one_iff_isOrdinary).2 hord
    omega


end NS

namespace Paper30OneVar

/-! ## The one-variable canonical monomial ideal `I_S` -/

/-- `I_S = < x^s : s in S, s > 0 >` in `K[x]`. -/
noncomputable def oneVarIdeal (K : Type*) [Field K] (S : NS) : Ideal (Polynomial K) :=
  Ideal.span {p : Polynomial K | ∃ s : ℕ, s ∈ S ∧ 0 < s ∧ p = Polynomial.X ^ s}

lemma oneVarIdeal_eq_span_X_pow (K : Type*) [Field K] (S : NS) :
    oneVarIdeal K S = Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult} := by
  apply le_antisymm
  · rw [oneVarIdeal, Ideal.span_le]
    rintro p ⟨s, hsS, hspos, rfl⟩
    change (Polynomial.X : Polynomial K) ^ s ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult}
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.X ^ (s - S.mult), ?_⟩
    rw [← pow_add]
    congr 1
    have := S.mult_le hsS hspos
    omega
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    exact ⟨S.mult, S.mult_mem, S.mult_pos, rfl⟩

lemma oneVarIdeal_sq (K : Type*) [Field K] (S : NS) :
    oneVarIdeal K S ^ 2 =
      Ideal.span {(Polynomial.X : Polynomial K) ^ (2 * S.mult)} := by
  rw [pow_two, oneVarIdeal_eq_span_X_pow, Ideal.span_singleton_mul_span_singleton]
  congr 1
  rw [Nat.two_mul, pow_add]

/-! ## Exact vector-space dimensions of `K[x]/I_S` and `I_S/I_S^2` -/

/-- `_ %ₘ X^m` as a linear map into the degree-`< m` polynomials. -/
noncomputable def modLT (K : Type*) [Field K] (m : ℕ) :
    Polynomial K →ₗ[K] Polynomial.degreeLT K m where
  toFun p := ⟨p %ₘ (X ^ m), by
    rw [Polynomial.mem_degreeLT]
    have hdeg : (X ^ m : Polynomial K).degree = (m : WithBot ℕ) := by simp
    have hlt := Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow m)
    rwa [hdeg] at hlt⟩
  map_add' p q := by
    ext
    simp [Polynomial.add_modByMonic]
  map_smul' a p := by
    ext
    simp [Polynomial.smul_modByMonic]

lemma modLT_ker (K : Type*) [Field K] (m : ℕ) :
    LinearMap.ker (modLT K m) =
      (Ideal.span {(X ^ m : Polynomial K)}).restrictScalars K := by
  rw [← Polynomial.ker_modByMonicHom (Polynomial.monic_X_pow m)]
  ext p
  constructor
  · intro hp
    have hp' : modLT K m p = 0 := hp
    have : p %ₘ (X ^ m) = 0 := by
      have := congrArg Subtype.val hp'
      simpa [modLT] using this
    exact this
  · intro hp
    have hp' : p %ₘ (X ^ m) = 0 := hp
    apply Subtype.ext
    simp [modLT, hp']

lemma modLT_surjective (K : Type*) [Field K] (m : ℕ) :
    Function.Surjective (modLT K m) := by
  intro f
  refine ⟨f.1, ?_⟩
  apply Subtype.ext
  have hdeg : (f : Polynomial K).degree < (X ^ m : Polynomial K).degree := by
    have hf := f.2
    rw [Polynomial.mem_degreeLT] at hf
    have hdeg : (X ^ m : Polynomial K).degree = (m : WithBot ℕ) := by simp
    rwa [hdeg]
  simp [modLT, Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow m) |>.mpr hdeg]

lemma finrank_quotient_X_pow (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (Polynomial K ⧸ Ideal.span {(X ^ m : Polynomial K)}) = m := by
  have hsurj := modLT_surjective K m
  let e := (modLT K m).quotKerEquivOfSurjective hsurj
  have hker := modLT_ker K m
  have hfin : Module.finrank K (Polynomial K ⧸ LinearMap.ker (modLT K m)) = m := by
    rw [LinearEquiv.finrank_eq e]
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K m)]
    simp
  have heq : Module.finrank K
      (Polynomial K ⧸ (Ideal.span {(X ^ m : Polynomial K)}).restrictScalars K) = m := by
    rw [← hker]
    exact hfin
  calc
    Module.finrank K (Polynomial K ⧸ Ideal.span {(X ^ m : Polynomial K)})
        = Module.finrank K
            (Polynomial K ⧸ (Ideal.span {(X ^ m : Polynomial K)}).restrictScalars K) := by
          exact (LinearEquiv.finrank_eq
            (Submodule.Quotient.restrictScalarsEquiv K
              (Ideal.span {(X ^ m : Polynomial K)}))).symm
    _ = m := heq

lemma X_pow_ne_zero (K : Type*) [Field K] (m : ℕ) :
    (X ^ m : Polynomial K) ≠ 0 :=
  (Polynomial.monic_X_pow m).ne_zero

/-- Multiplication by `X^m` as a `K`-linear map `K[x] -> (X^m)`. -/
noncomputable def mulXmHom (K : Type*) [Field K] (m : ℕ) :
    Polynomial K →ₗ[Polynomial K] (Ideal.span {(X ^ m : Polynomial K)}) where
  toFun p := ⟨p * X ^ m, Ideal.mul_mem_left _ p (Ideal.mem_span_singleton_self _)⟩
  map_add' p q := by
    apply Subtype.ext
    simp [add_mul]
  map_smul' a p := by
    apply Subtype.ext
    simp [mul_assoc]

lemma mulXmHom_bijective (K : Type*) [Field K] (m : ℕ) :
    Function.Bijective (mulXmHom K m) := by
  constructor
  · intro p q hpq
    have hval : p * X ^ m = q * X ^ m := congrArg Subtype.val hpq
    exact mul_right_cancel₀ (X_pow_ne_zero K m) hval
  · intro y
    have hy : (y : Polynomial K) ∈ Ideal.span {(X ^ m : Polynomial K)} := y.2
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply Subtype.ext
    simp [mulXmHom, mul_comm, hp]

lemma ideal_sq_eq (K : Type*) [Field K] (m : ℕ) :
    (Ideal.span {(X ^ m : Polynomial K)}) ^ 2 =
      Ideal.span {(X ^ (2 * m) : Polynomial K)} := by
  rw [pow_two, Ideal.span_singleton_mul_span_singleton]
  congr 1
  rw [Nat.two_mul, pow_add]

/-- The projection `K[x] -> I/I^2`, `p |-> class of p * X^m`. -/
noncomputable def phi (K : Type*) [Field K] (m : ℕ) :
    Polynomial K →ₗ[K] (Ideal.span {(X ^ m : Polynomial K)}).Cotangent :=
  LinearMap.restrictScalars K
    ((Ideal.toCotangent (Ideal.span {(X ^ m : Polynomial K)})).comp (mulXmHom K m))

lemma phi_apply (K : Type*) [Field K] (m : ℕ) (p : Polynomial K) :
    phi K m p =
      Ideal.toCotangent (Ideal.span {(X ^ m : Polynomial K)})
        ⟨p * X ^ m, Ideal.mul_mem_left _ p (Ideal.mem_span_singleton_self _)⟩ := rfl

lemma phi_ker (K : Type*) [Field K] (m : ℕ) :
    LinearMap.ker (phi K m) =
      (Ideal.span {(X ^ m : Polynomial K)}).restrictScalars K := by
  ext p
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
  constructor
  · intro hp
    have hzero : Ideal.toCotangent (Ideal.span {(X ^ m : Polynomial K)})
        ⟨p * X ^ m, Ideal.mul_mem_left _ p (Ideal.mem_span_singleton_self _)⟩ = 0 := hp
    have hmem : (p * X ^ m) ∈ (Ideal.span {(X ^ m : Polynomial K)}) ^ 2 := by
      rw [Ideal.toCotangent_eq_zero] at hzero
      exact hzero
    rw [ideal_sq_eq, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    have hq' : p * X ^ m = (X ^ m * q) * X ^ m := by
      calc
        p * X ^ m = X ^ (2 * m) * q := hq
        _ = (X ^ m * X ^ m) * q := by rw [Nat.two_mul, pow_add]
        _ = (X ^ m * q) * X ^ m := by ring
    exact mul_right_cancel₀ (X_pow_ne_zero K m) hq'
  · intro hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, hq⟩
    change phi K m p = 0
    rw [phi_apply]
    rw [Ideal.toCotangent_eq_zero]
    rw [ideal_sq_eq, Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    change p * X ^ m = X ^ (2 * m) * q
    rw [hq, Nat.two_mul, pow_add]
    ring

lemma phi_surjective (K : Type*) [Field K] (m : ℕ) :
    Function.Surjective (phi K m) := by
  intro y
  obtain ⟨x, hx⟩ := Ideal.toCotangent_surjective (Ideal.span {(X ^ m : Polynomial K)}) y
  have hxmem : (x : Polynomial K) ∈ Ideal.span {(X ^ m : Polynomial K)} := x.2
  rw [Ideal.mem_span_singleton] at hxmem
  rcases hxmem with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  rw [← hx]
  apply congrArg (Ideal.toCotangent (Ideal.span {(X ^ m : Polynomial K)}))
  apply Subtype.ext
  simp [mulXmHom, mul_comm, hp]

lemma finrank_cotangent_X_pow (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (Ideal.span {(X ^ m : Polynomial K)}).Cotangent = m := by
  have hsurj := phi_surjective K m
  let e := (phi K m).quotKerEquivOfSurjective hsurj
  have h1 : Module.finrank K (Ideal.span {(X ^ m : Polynomial K)}).Cotangent =
      Module.finrank K (Polynomial K ⧸ LinearMap.ker (phi K m)) :=
    (LinearEquiv.finrank_eq e).symm
  rw [h1, phi_ker]
  have h2 : Module.finrank K
        (Polynomial K ⧸ (Ideal.span {(X ^ m : Polynomial K)}).restrictScalars K)
      = Module.finrank K (Polynomial K ⧸ Ideal.span {(X ^ m : Polynomial K)}) :=
    LinearEquiv.finrank_eq
      (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {(X ^ m : Polynomial K)}))
  rw [h2, finrank_quotient_X_pow]

/-- `ell(k[x]/I_S) = m`. -/
theorem finrank_quotient_oneVarIdeal (K : Type*) [Field K] (S : NS) :
    Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.mult := by
  rw [oneVarIdeal_eq_span_X_pow]
  exact finrank_quotient_X_pow K S.mult

/-- `ell(I_S/I_S^2) = m`. -/
theorem finrank_cotangent_oneVarIdeal (K : Type*) [Field K] (S : NS) :
    Module.finrank K (oneVarIdeal K S).Cotangent = S.mult := by
  rw [oneVarIdeal_eq_span_X_pow]
  exact finrank_cotangent_X_pow K S.mult

/-- The algebraic core of `prop:d1-census`. -/
theorem d1_algebraic_core (K : Type*) [Field K] (S : NS) :
    oneVarIdeal K S = Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult} ∧
    Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.mult ∧
    Module.finrank K (oneVarIdeal K S).Cotangent = S.mult :=
  ⟨oneVarIdeal_eq_span_X_pow K S, finrank_quotient_oneVarIdeal K S,
    finrank_cotangent_oneVarIdeal K S⟩

/-- `ell(k[x]/I_S) = c(S)` iff `c(S) = m`, iff `S` is ordinary. -/
theorem quotient_length_eq_conductor_iff (K : Type*) [Field K] (S : NS) :
    Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.conductor ↔ IsOrdinary S := by
  rw [finrank_quotient_oneVarIdeal]
  constructor
  · intro h
    exact (S.conductor_eq_mult_iff_isOrdinary).1 h.symm
  · intro h
    exact ((S.conductor_eq_mult_iff_isOrdinary).2 h).symm

/-- `ell(I_S/I_S^2) = e(S)` iff `e(S) = m`.  (This is the MED condition; it
holds for 398 of the 2413 semigroups of genus at most 13.) -/
theorem cotangent_length_eq_embeddingDim_iff (K : Type*) [Field K] (S : NS) :
    Module.finrank K (oneVarIdeal K S).Cotangent = S.embeddingDim ↔
      S.embeddingDim = S.mult := by
  rw [finrank_cotangent_oneVarIdeal, eq_comm]

/-- Both source equalities of Lemma 4.5 at `d = 1` hold iff `S` is ordinary. -/
theorem source_length_equalities_iff (K : Type*) [Field K] (S : NS) :
    (Module.finrank K (oneVarIdeal K S).Cotangent = S.embeddingDim ∧
      Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.conductor) ↔
      SourceMonomialCondition S := by
  constructor
  · rintro ⟨he, hc⟩
    rw [cotangent_length_eq_embeddingDim_iff] at he
    rw [quotient_length_eq_conductor_iff] at hc
    exact ⟨he, (S.conductor_eq_mult_iff_isOrdinary).2 hc⟩
  · intro h
    rw [cotangent_length_eq_embeddingDim_iff, quotient_length_eq_conductor_iff]
    exact ⟨h.1, (S.conductor_eq_mult_iff_isOrdinary).1 h.2⟩

theorem source_length_equalities_iff_isOrdinary (K : Type*) [Field K] (S : NS) :
    (Module.finrank K (oneVarIdeal K S).Cotangent = S.embeddingDim ∧
      Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.conductor) ↔
      IsOrdinary S :=
  (source_length_equalities_iff K S).trans (S.sourceMonomialCondition_iff_isOrdinary)



/-- Explicit linear equivalence between `K[x]/I_S` and polynomials of
degree `< m`. -/
noncomputable def quotientEquivDegreeLT (K : Type*) [Field K] (S : NS) :
    (Polynomial K ⧸ oneVarIdeal K S) ≃ₗ[K] Polynomial.degreeLT K S.mult := by
  rw [oneVarIdeal_eq_span_X_pow]
  let e2 := (modLT K S.mult).quotKerEquivOfSurjective (modLT_surjective K S.mult)
  let e2' : (Polynomial K ⧸
        (Ideal.span {(X ^ S.mult : Polynomial K)}).restrictScalars K) ≃ₗ[K]
      Polynomial.degreeLT K S.mult := (modLT_ker K S.mult) ▸ e2
  exact (Submodule.Quotient.restrictScalarsEquiv K
    (Ideal.span {(X ^ S.mult : Polynomial K)})).symm.trans e2'

noncomputable def quotientBasis (K : Type*) [Field K] (S : NS) :
    Module.Basis (Fin S.mult) K (Polynomial K ⧸ oneVarIdeal K S) :=
  (Polynomial.degreeLT.basis K S.mult).map (quotientEquivDegreeLT K S).symm

lemma finite_quotient_oneVarIdeal (K : Type*) [Field K] (S : NS) :
    Module.Finite K (Polynomial K ⧸ oneVarIdeal K S) :=
  Module.Finite.equiv (quotientEquivDegreeLT K S).symm

/-- The exponent set of the canonical monomial ideal `I_S=(x^m)` is
`{n : m <= n}`. -/
theorem X_pow_mem_oneVarIdeal_iff (K : Type*) [Field K] (S : NS) (n : ℕ) :
    (Polynomial.X ^ n : Polynomial K) ∈ oneVarIdeal K S ↔ S.mult ≤ n := by
  rw [oneVarIdeal_eq_span_X_pow, Ideal.mem_span_singleton]
  constructor
  · intro h
    rw [Polynomial.X_pow_dvd_iff] at h
    by_contra hlt
    have hcoeff := h n (Nat.lt_of_not_ge hlt)
    rw [Polynomial.coeff_X_pow] at hcoeff
    simp at hcoeff
  · intro h
    refine ⟨Polynomial.X ^ (n - S.mult), ?_⟩
    rw [← pow_add]
    congr 1
    omega

/-- If `S` is not ordinary, there is a gap at or above the multiplicity. -/
lemma exists_gap_ge_mult_of_not_isOrdinary (S : NS) (h : ¬ IsOrdinary S) :
    ∃ n, S.mult ≤ n ∧ n ∉ S := by
  by_contra hnone
  have hall : ∀ x, S.mult ≤ x → x ∈ S := by
    intro x hx
    by_contra hxS
    exact hnone ⟨x, hx, hxS⟩
  apply h
  intro x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (S.mult_le hx (Nat.pos_of_ne_zero hx0))
  · intro hx
    rcases hx with rfl | hmle
    · exact S.zero_mem
    · exact hall x hmle

/-- For a non-ordinary semigroup the canonical ideal exponent set `[m,inf)`
strictly contains `S \ {0}`. -/
theorem canonical_ideal_exponent_set_strict (K : Type*) [Field K] (S : NS)
    (h : ¬ IsOrdinary S) :
    ∃ n, S.mult ≤ n ∧ n ∉ S ∧
      (Polynomial.X ^ n : Polynomial K) ∈ oneVarIdeal K S := by
  rcases exists_gap_ge_mult_of_not_isOrdinary S h with ⟨n, hmle, hgn⟩
  exact ⟨n, hmle, hgn, (X_pow_mem_oneVarIdeal_iff K S n).2 hmle⟩


/-- Both source inequalities at `d = 1`,
`e(S) <= ell(I_S/I_S^2)` and `c(S) <= ell(k[x]/I_S)`, hold simultaneously
exactly for the ordinary semigroups (`e <= m` is automatic and `m <= c` is
automatic, so the second inequality forces `c = m`). -/
theorem both_d1_source_inequalities_iff (K : Type*) [Field K] (S : NS) :
    (S.embeddingDim ≤ Module.finrank K (oneVarIdeal K S).Cotangent ∧
      S.conductor ≤ Module.finrank K (Polynomial K ⧸ oneVarIdeal K S)) ↔
      IsOrdinary S := by
  rw [finrank_cotangent_oneVarIdeal, finrank_quotient_oneVarIdeal]
  have he : S.embeddingDim ≤ S.mult := S.embeddingDim_le_mult
  have hc : S.mult ≤ S.conductor := S.conductor_ge_mult
  constructor
  · rintro ⟨_, hcs⟩
    exact (S.conductor_eq_mult_iff_isOrdinary).1 (le_antisymm hcs hc)
  · intro hord
    exact ⟨he, le_of_eq (S.conductor_eq_mult_of_isOrdinary hord)⟩


/-- Explicit linear equivalence `I_S/I_S^2 ≃ K[x]_{<m}`. -/
noncomputable def cotangentEquivDegreeLT (K : Type*) [Field K] (S : NS) :
    (oneVarIdeal K S).Cotangent ≃ₗ[K] Polynomial.degreeLT K S.mult := by
  rw [oneVarIdeal_eq_span_X_pow]
  let e := (phi K S.mult).quotKerEquivOfSurjective (phi_surjective K S.mult)
  let e' : (Polynomial K ⧸
        (Ideal.span {(X ^ S.mult : Polynomial K)}).restrictScalars K) ≃ₗ[K]
      (Ideal.span {(X ^ S.mult : Polynomial K)}).Cotangent :=
    (phi_ker K S.mult) ▸ e
  let e2 := (modLT K S.mult).quotKerEquivOfSurjective (modLT_surjective K S.mult)
  let e2' : (Polynomial K ⧸
        (Ideal.span {(X ^ S.mult : Polynomial K)}).restrictScalars K) ≃ₗ[K]
      Polynomial.degreeLT K S.mult := (modLT_ker K S.mult) ▸ e2
  exact e'.symm.trans e2'

noncomputable def cotangentBasis (K : Type*) [Field K] (S : NS) :
    Module.Basis (Fin S.mult) K (oneVarIdeal K S).Cotangent :=
  (Polynomial.degreeLT.basis K S.mult).map (cotangentEquivDegreeLT K S).symm

lemma finite_cotangent_oneVarIdeal (K : Type*) [Field K] (S : NS) :
    Module.Finite K (oneVarIdeal K S).Cotangent :=
  Module.Finite.equiv (cotangentEquivDegreeLT K S).symm

/-- The `d = 1` specialization of the recalled Theorem 4.7 is the identity
`1 * m <= m`. -/
theorem rec_s4_thm47_d1 (K : Type*) [Field K] (S : NS) :
    (1 : ℕ) * Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) ≤
      Module.finrank K (oneVarIdeal K S).Cotangent := by
  rw [finrank_quotient_oneVarIdeal, finrank_cotangent_oneVarIdeal]
  simp

/-- The `d = 1` specialization of the recalled Proposition 4.10: the
equality `1 * ell(R/I_S) = ell(I_S/I_S^2)` holds and `I_S` is a complete
intersection (indeed the principal pure-power ideal `(x^m)`). -/
theorem rec_s4_prop410_d1 (K : Type*) [Field K] (S : NS) :
    (1 : ℕ) * Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) =
      Module.finrank K (oneVarIdeal K S).Cotangent ∧
    oneVarIdeal K S = Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult} := by
  refine ⟨?_, oneVarIdeal_eq_span_X_pow K S⟩
  rw [finrank_quotient_oneVarIdeal, finrank_cotangent_oneVarIdeal]
  simp

/-- The `d = 1` specialization of the recalled Proposition 7.1:
`I_S^2 = I_S * (x^m)` and the box identity holds. -/
theorem rec_s4_prop71_d1 (K : Type*) [Field K] (S : NS) :
    oneVarIdeal K S ^ 2 =
        oneVarIdeal K S * Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult} ∧
    (Module.finrank K (oneVarIdeal K S).Cotangent : ℤ) -
        (1 : ℤ) * (Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) : ℤ) =
      (Module.finrank K
          (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult}) : ℤ) -
        (Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) : ℤ) := by
  constructor
  · rw [oneVarIdeal_eq_span_X_pow]
    exact pow_two _
  · rw [finrank_cotangent_oneVarIdeal, finrank_quotient_oneVarIdeal]
    have hq : Module.finrank K
        (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult}) =
        S.mult := finrank_quotient_X_pow K S.mult
    rw [hq]
    ring

/-- Summary package for the analytic one-variable/`d=1` contribution. -/
theorem d1_analytic_package (K : Type*) [Field K] (S : NS) :
    oneVarIdeal K S = Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult} ∧
    Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.mult ∧
    Module.finrank K (oneVarIdeal K S).Cotangent = S.mult ∧
    (S.L.card = 1 ↔ IsOrdinary S) ∧
    (S.Pleft.card = 0 ↔ IsOrdinary S) ∧
    (S.conductor = S.mult ↔ IsOrdinary S) ∧
    (Module.finrank K (oneVarIdeal K S).Cotangent = S.embeddingDim ∧
      Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.conductor ↔
        IsOrdinary S) ∧
    S.Pleft.card < S.L.card ∧
    (IsOrdinary S → S.W = 0) ∧
    (CompletionInequality S ↔ 0 ≤ S.W) := by
  refine ⟨oneVarIdeal_eq_span_X_pow K S, finrank_quotient_oneVarIdeal K S,
    finrank_cotangent_oneVarIdeal K S, ?_, ?_, ?_, ?_, S.n_lt_ell, ?_, ?_⟩
  · exact S.card_L_eq_one_iff_isOrdinary
  · exact S.card_Pleft_eq_zero_iff_isOrdinary
  · exact S.conductor_eq_mult_iff_isOrdinary
  · exact source_length_equalities_iff_isOrdinary K S
  · exact S.W_eq_zero_of_isOrdinary
  · exact S.completionInequality_iff_W_nonneg


end Paper30OneVar

end NumericalSemigroup
